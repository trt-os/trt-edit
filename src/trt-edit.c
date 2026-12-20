// trt-edit: a plain text editor. Needs trtos_wm (run alone it exits 1). It draws its own window with libtrtos_gfx instead of using
// the toolkit, which has no text input or scrolling.
// Top: buttons NEW, OPEN, SAVE, ^ and V (move a page up or down), then the file's path, a text field: click it and type. OPEN reads
// the file at that path, SAVE writes the text to it (creating the file). Below that the text, then a status line with the line and
// column, the size and whether there are unsaved changes. Click in the text to put the cursor there; the arrow keys move it; Enter,
// Tab, Backspace and Delete do what they say (Enter keeps the line's indentation). The text is bytes, up to 64 KiB; UTF-8 is kept
// whole, but only ASCII can be drawn (anything else shows as ?). Long lines scroll sideways; a tab shows as up to 4 columns. A WM key
// event carries no modifier keys, so there are no Ctrl shortcuts, and there is no Home, End, undo or selection. NEW, OPEN and closing
// the window throw away unsaved changes only when asked a second time.
#include "trtos_gfx.h"
#include "trtos_wm.h"

#define CAP 65536                 // largest text, in bytes
#define PATH_MAX 128
#define MAX_COLS 160
#define BAR_BG TRTOS_GFX_RGB(48, 48, 58)
#define TEXT_BG TRTOS_GFX_RGB(24, 28, 40)
#define FIELD_BG TRTOS_GFX_RGB(14, 16, 24)
#define FG TRTOS_GFX_RGB(255, 255, 255)
#define DIM TRTOS_GFX_RGB(130, 140, 165)
#define CARET TRTOS_GFX_RGB(240, 200, 60)
#define BTN TRTOS_GFX_RGB(70, 110, 190)
#define BTN_HOT TRTOS_GFX_RGB(100, 140, 220)
#define BTN_DOWN TRTOS_GFX_RGB(40, 70, 140)

static char buf[CAP], tmp[CAP];   // the text; a second buffer to read a file into before the text is touched
static int len, cur;              // text length; cursor (a byte index at the start of a character)
static int top_line, left_col;    // first line and first column shown
static int want_col;              // the column Up and Down aim for
static int dirty;                 // changed since opened or saved
static char path[PATH_MAX];
static int in_path;               // typing goes to the path field, not the text
static int armed;                 // an action that asked for a second click: A_*
static char msg[96];              // the status line says this until the next key; empty: line, column, size
static int win_focused = 1;

enum { A_NONE, A_NEW, A_OPEN, A_CLOSE };
enum { B_NEW, B_OPEN, B_SAVE, B_PGUP, B_PGDN, B_COUNT };
static const char *const label[B_COUNT] = {"NEW", "OPEN", "SAVE", "^", "V"};
static int hot = -1, down = -1;   // button under the pointer; button pressed

// geometry, from layout(): s is the text scale in pixels per font pixel
static int W, H, wm_unit, s, cell, lh, rows, cols, text_y0;
static int bx[B_COUNT], bw[B_COUNT], field_x, field_w;
static uint32_t px[TRTOS_WM_MAX_PX];
static struct trtos_gfx_surface surf;
static uint32_t sent[4096], now[4096];   // hash of each row: as the WM has it, as just drawn
static int force = 1, need = 1;          // send everything; redraw

// ---- the text ----
static int cont(int i) { return (buf[i] & 0xC0) == 0x80; }                          // a UTF-8 continuation byte
static int line_start(int i) { while (i > 0 && buf[i - 1] != '\n') i--; return i; }
static int line_end(int i) { while (i < len && buf[i] != '\n') i++; return i; }
static int next_char(int i) { if (i < len) i++; while (i < len && cont(i)) i++; return i; }
static int prev_char(int i) { if (i > 0) i--; while (i > 0 && cont(i)) i--; return i; }
static int adv(int col, int c) { return c == '\t' ? col + 4 - col % 4 : col + 1; }
static int vcol(int ls, int idx) { int c = 0; for (int i = ls; i < idx; i++) if (!cont(i)) c = adv(c, (unsigned char)buf[i]); return c; }
static int index_at(int ls, int col) {                                              // the character of a line that covers a column
    int i = ls, c = 0, e = line_end(ls);
    while (i < e) {
        int n = adv(c, (unsigned char)buf[i]);
        if (col < n) break;
        c = n;
        i = next_char(i);
    }
    return i;
}
static int nth_line(int n) {                                                        // start of line n, or of the last line
    int i = 0;
    while (n-- > 0) { int e = line_end(i); if (e >= len) break; i = e + 1; }
    return i;
}
static int line_no(int idx) { int n = 0; for (int i = 0; i < idx; i++) if (buf[i] == '\n') n++; return n; }

static void say(const char *t) { int i = 0; for (; t[i] && i < (int)sizeof msg - 1; i++) msg[i] = t[i]; msg[i] = 0; }
static void add(char *dst, int cap, const char *t) { int n = 0; while (dst[n]) n++; for (int i = 0; t[i] && n < cap - 1; i++) dst[n++] = t[i]; dst[n] = 0; }
static void add_u(char *dst, int cap, uint32_t v) {
    char t[12], o[12];
    int n = 0;
    do { t[n++] = '0' + v % 10; v /= 10; } while (v);
    for (int i = 0; i < n; i++) o[i] = t[n - 1 - i];
    o[n] = 0;
    add(dst, cap, o);
}
static void say_err(const char *what, int e) {
    const char *why = "I/O error";
    switch (-e) {
    case TRTOS_EPERM: why = "not permitted"; break;
    case TRTOS_ENOENT: why = "folder not found"; break;
    case TRTOS_EACCES: why = "access denied"; break;
    case TRTOS_EISDIR: why = "is a folder"; break;
    case TRTOS_ENOTDIR: why = "not a folder"; break;
    case TRTOS_ENOSPC: why = "no space or too big"; break;
    case TRTOS_ENAMETOOLONG: why = "name too long"; break;
    }
    say(what);
    add(msg, sizeof msg, ": ");
    add(msg, sizeof msg, why);
}

static void scroll_to_cursor(void) {
    int cl = line_no(cur), cc = vcol(line_start(cur), cur);
    if (cl < top_line) top_line = cl;
    if (cl >= top_line + rows) top_line = cl - rows + 1;
    if (cc < left_col) left_col = cc;
    if (cc >= left_col + cols - 1) left_col = cc - cols + 2;
    if (left_col < 0) left_col = 0;
}
static void moved(int keep_want) {                                                  // after the cursor or the text changed
    if (!keep_want) want_col = vcol(line_start(cur), cur);
    scroll_to_cursor();
    need = 1;
}
static void insert(const char *t, int n) {
    if (len + n > CAP) { say("The file is full (64 KiB)"); return; }
    __builtin_memmove(buf + cur + n, buf + cur, len - cur);
    __builtin_memcpy(buf + cur, t, n);
    len += n;
    cur += n;
    dirty = 1;
}
static void erase(int a, int b) {                                                   // delete bytes a..b-1
    __builtin_memmove(buf + a, buf + b, len - b);
    len -= b - a;
    dirty = 1;
}
static int utf8(uint32_t cp, char *o) {
    if (cp < 0x80) { o[0] = cp; return 1; }
    if (cp < 0x800) { o[0] = 0xC0 | cp >> 6; o[1] = 0x80 | (cp & 63); return 2; }
    if (cp < 0x10000) { o[0] = 0xE0 | cp >> 12; o[1] = 0x80 | (cp >> 6 & 63); o[2] = 0x80 | (cp & 63); return 3; }
    o[0] = 0xF0 | cp >> 18; o[1] = 0x80 | (cp >> 12 & 63); o[2] = 0x80 | (cp >> 6 & 63); o[3] = 0x80 | (cp & 63);
    return 4;
}

// ---- files ----
static int do_open(void) {                                                          // 0, -errno, or 1 (said why not)
    struct { uint32_t ino, mode, nlink, uid, gid, size, mtime, rdev; } st;
    int fd = SYS4(openat, TRTOS_AT_FDCWD, path, TRTOS_O_RDONLY, 0);
    if (fd < 0) return fd;
    int r = SYS(fstat, fd, &st, 0), n = 0;
    if (r >= 0 && st.size > CAP) r = -TRTOS_ENOSPC;
    while (r >= 0 && n < CAP) {
        int got = SYS(read, fd, tmp + n, CAP - n);
        if (got < 0) r = got;
        else if (got == 0) break;
        else n += got;
    }
    SYS(close, fd, 0, 0);
    if (r < 0) return r;
    for (int i = 0; i < n; i++) if (!tmp[i]) { say("Not a text file (it has a zero byte)"); return 1; }
    __builtin_memcpy(buf, tmp, n);
    len = n;
    cur = top_line = left_col = dirty = 0;
    say("Opened ");
    add_u(msg, sizeof msg, n);
    add(msg, sizeof msg, " bytes");
    return 0;
}
static int do_save(void) {
    int fd = SYS4(openat, TRTOS_AT_FDCWD, path, TRTOS_O_WRONLY | TRTOS_O_CREAT | TRTOS_O_TRUNC, 0644);
    if (fd < 0) return fd;
    int r = 0;
    for (int done = 0; done < len && r >= 0;) {
        int w = SYS(write, fd, buf + done, len - done);
        if (w <= 0) r = w < 0 ? w : -TRTOS_EIO;
        else done += w;
    }
    SYS(close, fd, 0, 0);
    return r < 0 ? r : 0;
}
static void act(int b) {                                                            // a toolbar button was clicked
    int was = armed, r;
    armed = A_NONE;
    in_path = 0;                                                                    // the keyboard goes back to the text
    msg[0] = 0;
    switch (b) {
    case B_NEW:
        if (dirty && was != A_NEW) { armed = A_NEW; say("Unsaved changes: click NEW again"); break; }
        len = cur = top_line = left_col = dirty = 0;
        path[0] = 0;
        say("New file");
        break;
    case B_OPEN:
        if (!path[0]) { say("Type a path first"); in_path = 1; break; }
        if (dirty && was != A_OPEN) { armed = A_OPEN; say("Unsaved changes: click OPEN again"); break; }
        r = do_open();
        if (r == -TRTOS_ENOENT) say("No such file (SAVE creates it)");
        else if (r < 0) say_err("Open", r);
        break;
    case B_SAVE:
        if (!path[0]) { say("Type a path first"); in_path = 1; break; }
        r = do_save();
        if (r < 0) say_err("Save", r);
        else { dirty = 0; say("Saved "); add_u(msg, sizeof msg, len); add(msg, sizeof msg, " bytes"); }
        break;
    case B_PGUP: case B_PGDN: {
        int ls = line_start(cur);
        for (int n = rows > 1 ? rows - 1 : 1; n > 0; n--) {
            if (b == B_PGUP) { if (ls == 0) break; ls = line_start(ls - 1); }
            else { int e = line_end(ls); if (e >= len) break; ls = e + 1; }
        }
        cur = index_at(ls, want_col);
        break;
    }
    }
    moved(b == B_PGUP || b == B_PGDN);
}

// ---- keys ----
static int printable(uint32_t k) { return (k >= 32 && k < 127) || (k >= 160 && k <= 0x10FFFF); }
static void key_text(uint32_t k) {
    int ls = line_start(cur);
    if (k == TRTOS_KEY_LEFT) { cur = prev_char(cur); moved(0); }
    else if (k == TRTOS_KEY_RIGHT) { cur = next_char(cur); moved(0); }
    else if (k == TRTOS_KEY_UP) { cur = ls == 0 ? 0 : index_at(line_start(ls - 1), want_col); moved(1); }
    else if (k == TRTOS_KEY_DOWN) { int e = line_end(cur); cur = e >= len ? len : index_at(e + 1, want_col); moved(1); }
    else if (k == 8) { if (cur > 0) { int p = prev_char(cur); erase(p, cur); cur = p; } moved(0); }
    else if (k == 127) { if (cur < len) erase(cur, next_char(cur)); moved(0); }
    else if (k == 10 || k == 13) {
        char t[66] = "\n";
        int n = 1;
        for (int i = ls; i < cur && n < 65 && (buf[i] == ' ' || buf[i] == '\t'); i++) t[n++] = buf[i];   // keep the indentation
        insert(t, n);
        moved(0);
    } else if (k == 9) { insert("\t", 1); moved(0); }
    else if (printable(k)) { char t[4]; insert(t, utf8(k, t)); moved(0); }
    else return;
    msg[0] = 0;
    armed = A_NONE;
}
static void key_path(uint32_t k) {
    int n = 0;
    while (path[n]) n++;
    if (k == 8) { if (n) { n--; while (n > 0 && (path[n] & 0xC0) == 0x80) n--; path[n] = 0; } }
    else if (k == 10 || k == 13 || k == 9 || k == TRTOS_KEY_DOWN) in_path = 0;          // on to the text
    else if (printable(k)) { char t[4]; int m = utf8(k, t); if (n + m < PATH_MAX) { for (int i = 0; i < m; i++) path[n + i] = t[i]; path[n + m] = 0; } }
    else return;
    armed = A_NONE;
    need = 1;
}

// ---- drawing ----
static void layout(void) {
    s = wm_unit > 0 ? wm_unit : 2;
    for (;; s--) {                                                                  // a smaller scale until the toolbar and 30 columns fit
        int x = 2 * s;
        for (int i = 0; i < B_COUNT; i++) {
            int n = 0;
            while (label[i][n]) n++;
            bw[i] = (6 * n - 1) * s + 8 * s;
            bx[i] = x;
            x += bw[i] + 2 * s;
        }
        field_x = x;
        field_w = W - 2 * s - field_x;
        if (s == 1 || (field_w >= 14 * 6 * s && (W - 4 * s) / (6 * s) >= 30)) break;
    }
    cell = 6 * s;
    lh = 9 * s;
    text_y0 = 15 * s;
    rows = (H - text_y0 - 11 * s - 2 * s) / lh;
    if (rows < 1) rows = 1;
    cols = (W - 4 * s) / cell;
    if (cols < 1) cols = 1;
    if (cols > MAX_COLS) cols = MAX_COLS;
    scroll_to_cursor();
    force = need = 1;
}
static void fill(int x, int y, int w, int h, uint32_t c) { trtos_gfx_fill(&surf, x, y, w, h, c); }
static void text(int x, int y, const char *t, uint32_t c) { trtos_gfx_text(&surf, x, y, s, t, c); }
static void ring(int x, int y, int w, int h, uint32_t c) { fill(x, y, w, s, c); fill(x, y + h - s, w, s, c); fill(x, y, s, h, c); fill(x + w - s, y, s, h, c); }

static int compose(int ls, int e, char *out) {                                      // the visible part of a line; its length
    int c = 0, n = 0;
    for (int k = 0; k < cols; k++) out[k] = ' ';
    for (int i = ls; i < e && c < left_col + cols; i++) {
        if (cont(i)) continue;
        unsigned char ch = buf[i];
        int nc = adv(c, ch);
        for (int k = c; k < nc; k++)
            if (k >= left_col && k < left_col + cols) { out[k - left_col] = ch == '\t' ? ' ' : ch >= 32 && ch < 127 ? ch : '?'; n = k - left_col + 1; }
        c = nc;
    }
    out[n] = 0;
    return n;
}
static void draw_bar(void) {
    fill(0, 0, W, text_y0, BAR_BG);
    for (int i = 0; i < B_COUNT; i++) {
        fill(bx[i], 2 * s, bw[i], 11 * s, down == i && hot == i ? BTN_DOWN : hot == i ? BTN_HOT : BTN);
        text(bx[i] + 4 * s, 4 * s, label[i], FG);
    }
    fill(field_x, 2 * s, field_w, 11 * s, in_path && win_focused ? CARET : BAR_BG);   // the path field, outlined when it has the keyboard
    fill(field_x + s, 3 * s, field_w - 2 * s, 9 * s, FIELD_BG);
    char shown[PATH_MAX + 1];
    int n = 0, fc = (field_w - 6 * s) / cell;
    if (fc < 1) fc = 1;
    for (int i = 0; path[i]; i++) {
        unsigned char ch = path[i];
        if ((ch & 0xC0) != 0x80) shown[n++] = ch >= 32 && ch < 127 ? ch : '?';
    }
    shown[n] = 0;
    int tn = n > fc ? fc : n;                                                       // the end of a long path is what shows
    if (!n && !in_path) text(field_x + 3 * s, 4 * s, "path of the file", DIM);
    else text(field_x + 3 * s, 4 * s, shown + n - tn, FG);
    if (in_path && win_focused) fill(field_x + 3 * s + tn * cell, 4 * s, 2 * s, 7 * s, CARET);
}
static void draw_text(void) {
    fill(0, text_y0, W, H - 11 * s - text_y0, TEXT_BG);
    int idx = nth_line(top_line);
    for (int r = 0; r < rows; r++) {
        int e = line_end(idx), yl = text_y0 + s + r * lh;
        char out[MAX_COLS + 1];
        int n = compose(idx, e, out);
        text(2 * s, yl + s, out, FG);
        if (cur >= idx && cur <= e) {
            int cc = vcol(idx, cur) - left_col;
            if (cc >= 0 && cc < cols) {
                int x = 2 * s + cc * cell;
                if (win_focused && !in_path) {                                      // a block with the character in it, inverted
                    char under[2] = {cc < n ? out[cc] : ' ', 0};
                    fill(x, yl, cell, lh, CARET);
                    text(x, yl + s, under, TEXT_BG);
                } else ring(x, yl, cell, lh, CARET);
            }
        }
        if (e >= len) break;
        idx = e + 1;
    }
}
static void draw_status(void) {
    char st[128] = "";
    if (msg[0]) add(st, sizeof st, msg);
    else {
        int ls = line_start(cur);
        add(st, sizeof st, "Ln ");
        add_u(st, sizeof st, line_no(cur) + 1);
        add(st, sizeof st, ", Col ");
        add_u(st, sizeof st, vcol(ls, cur) + 1);
        add(st, sizeof st, "   ");
        add_u(st, sizeof st, len);
        add(st, sizeof st, " bytes");
        if (dirty) add(st, sizeof st, "   modified");
    }
    if (cols < 127) st[cols] = 0;
    fill(0, H - 11 * s, W, 11 * s, BAR_BG);
    text(2 * s, H - 9 * s, st, FG);
}
// Draw the window, then send the rows that differ from what the WM has (one PIXELS request per run of rows).
static void flush(void) {
    if (!need && !force) return;
    need = 0;
    draw_bar();
    draw_text();
    draw_status();
    for (int y = 0; y < H; y++) {
        uint32_t h = 2166136261u;
        for (int x = 0; x < W; x++) h = (h ^ px[y * W + x]) * 16777619u;
        now[y] = h;
    }
    for (int y = 0; y < H;) {
        if (!force && now[y] == sent[y]) { y++; continue; }
        int y0 = y;
        while (y < H && (force || now[y] != sent[y])) { sent[y] = now[y]; y++; }
        uint32_t head[4] = {TRTOS_WM_REQ_PIXELS, (uint32_t)y0, (uint32_t)(y - y0), (uint32_t)W};
        SYS(write, 1, head, 16);
        SYS(write, 1, px + y0 * W, (y - y0) * W * 4);
    }
    force = 0;
}

// ---- events ----
static int hit_button(int x, int y) {
    for (int i = 0; i < B_COUNT; i++) if (x >= bx[i] && x < bx[i] + bw[i] && y >= 2 * s && y < 13 * s) return i;
    return -1;
}
static int configure(const struct trtos_wm_msg *m) {
    if (m->a == 0 || m->b == 0 || m->b > 4096 || m->a > 16384 || m->a * m->b > TRTOS_WM_MAX_PX) return -1;
    W = m->a;
    H = m->b;
    wm_unit = (int)m->c;
    surf = (struct trtos_gfx_surface){px, W, H};
    layout();
    return 0;
}
static int handle(const struct trtos_wm_msg *m) {                                   // 0: the window is closed
    switch (m->type) {
    case TRTOS_WM_EV_CLOSE:
        if (dirty && armed != A_CLOSE) { armed = A_CLOSE; say("Unsaved changes: close again"); need = 1; return 1; }
        return 0;
    case TRTOS_WM_EV_CONFIGURE: return configure(m) == 0;
    case TRTOS_WM_EV_FOCUS: win_focused = m->a != 0; need = 1; break;
    case TRTOS_WM_EV_MOTION: { int h = hit_button(m->a, m->b); if (h != hot) { hot = h; need = 1; } break; }
    case TRTOS_WM_EV_LEAVE: if (hot >= 0) { hot = -1; need = 1; } break;
    case TRTOS_WM_EV_BUTTON: {
        if ((m->c & 0xff) != 0) break;                                              // left button only
        int x = m->a, y = m->b, b = hit_button(x, y);
        hot = b;
        if (m->c & TRTOS_WM_PRESSED) {
            down = b;
            if (b < 0 && y >= 2 * s && y < 13 * s && x >= field_x && x < field_x + field_w) { in_path = 1; armed = A_NONE; }
            else if (b < 0 && y >= text_y0 && y < H - 11 * s) {                       // put the cursor where the click is
                int line = top_line + (y - text_y0 - s < 0 ? 0 : (y - text_y0 - s) / lh);
                cur = index_at(nth_line(line), left_col + (x < 2 * s ? 0 : (x - 2 * s) / cell));
                in_path = 0;
                armed = A_NONE;
                msg[0] = 0;
                moved(0);
            }
        } else {
            int d = down;
            down = -1;
            if (d >= 0 && d == b) act(d);
        }
        need = 1;
        break;
    }
    case TRTOS_WM_EV_KEY:
        if (!(m->c & TRTOS_WM_PRESSED)) break;
        if (in_path) key_path(m->a); else key_text(m->a);
        break;
    }
    return 1;
}

__attribute__((export_name("trtos_start")))
void trtos_start(void) {
    struct trtos_wm_msg ev;
    if (SYS(read, 0, &ev, 16) != 16 || ev.type != TRTOS_WM_EV_CONFIGURE || configure(&ev) < 0) SYS(exit, 1, 0, 0);
    for (;;) {
        struct pollfd p = {0, TRTOS_POLLIN, 0};
        while (SYS(trtos_poll, &p, 1, 0) > 0 && (p.revents & TRTOS_POLLIN))        // everything already waiting, before a frame
            if (SYS(read, 0, &ev, 16) != 16 || !handle(&ev)) SYS(exit, 0, 0, 0);
        flush();
        if (SYS(read, 0, &ev, 16) != 16 || !handle(&ev)) SYS(exit, 0, 0, 0);        // then sleep until the next event
    }
}
