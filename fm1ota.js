// SPDX-License-Identifier: GPL-3.0-only
// Web MIDI port of tools/fm1_install.py: installs a Felucca package (.fwsc) on an FM-1.
"use strict";
const FM1 = (() => {
  const HS_QUERY = [0xF0, 0x00, 0x32, 0x45, 0x00, 0x00, 0x00, 0x40, 0x7F, 0xF7];
  const UPGRADE = [0xF0, 0x22, 0x24, 0x35, 0x7F, 0xF7];
  const FINISH_CHECK = 0xE0000000, FINISH_WRITE = 0xF0000000;
  const MAXDATA = 512, BLOCKS = 20, BLK = 0x30, KEEP = 0x2F, MAX_BLOCKS = 64;
  const PORT_RE = /fm-1|felucca|ota|usb-midi|dinghy/i;
  const OWN_LOADER_RE = /^ota-FM-1_9\d\d$/i;
  const sleep = ms => new Promise(r => setTimeout(r, ms));

  function pack7(d) { const o = []; let acc = 0, nb = 0;
    for (const b of d) { acc |= b << nb; nb += 8; while (nb >= 7) { o.push(acc & 0x7F); acc >>>= 7; nb -= 7; } }
    if (nb) o.push(acc & 0x7F); return o; }
  function unpack7(s) { const o = []; let acc = 0, nb = 0;
    for (const b of s) { acc |= (b & 0x7F) << nb; nb += 7; while (nb >= 8) { o.push(acc & 0xFF); acc >>>= 8; nb -= 8; } }
    return Uint8Array.from(o); }
  function response(addr, data, fl = 0) {
    const n = data.length, b = [0x00, 0x59, 0x30, (n + 8) & 0xFF, ((n + 8) >> 8) & 0xFF, 0, fl,
      addr & 0xFF, (addr >>> 8) & 0xFF, (addr >>> 16) & 0xFF, (addr >>> 24) & 0xFF, n & 0xFF, (n >> 8) & 0xFF, 0, ...data];
    let s = 0; for (let i = 6; i < b.length; i++) s += b[i]; b.push(~s & 0xFF);
    return [0xF0, ...pack7(b), 0xF7]; }
  function parseRequest(p) {
    if (p.length < 2 || p[0] !== 0xF0 || p[p.length - 1] !== 0xF7) return null;
    const u = unpack7(p.subarray(1, -1));
    if (u.length !== 15 || u[0] !== 0 || u[1] !== 0x59 || u[2] !== 0x30) return null;
    let s = 0; for (let i = 6; i < 14; i++) s += u[i]; if ((~s & 0xFF) !== u[14]) return null;
    return { fl: u[6], addr: (u[7] | u[8] << 8 | u[9] << 16 | u[10] << 24) >>> 0, n: u[11] | u[12] << 8 | u[13] << 16 }; }
  function parseIdentity(p) {
    if (p.length < 2 || p[0] !== 0xF0 || p[p.length - 1] !== 0xF7) return null;
    const d = unpack7(p.subarray(1, -1));
    if (d.length !== 34 || d[0] !== 0 || d[1] !== 0x59 || d[2] !== 0x11) return null;
    let t = ""; for (let i = 6; i < 33 && d[i]; i++) t += String.fromCharCode(d[i]);
    const m = /^([^_]+)_(\d+)$/.exec(t); if (!m) return null;
    return { text: t, model: m[1], loader: m[1].toLowerCase().startsWith("ota-") }; }

  // ---- package ----
  const idChar = (m, i) => { const c = (m - i - 1) & 0xFF; return c >= 0x20 && c < 0x7F; };
  function identityBlocks(raw) {
    const mk = k => (k + 1) * BLK <= raw.length ? raw[k * BLK + KEEP] : null;
    let n = BLOCKS, m;
    while (n < MAX_BLOCKS && (m = mk(n)) !== null && m !== 0x7D && idChar(m, n)) n++;
    return n > BLOCKS && mk(n) === 0x7D ? n : BLOCKS; }
  function blockCount(raw) { let n = identityBlocks(raw);
    while (n < MAX_BLOCKS && (n + 1) * BLK <= raw.length && raw[n * BLK + KEEP] === 0x7D) n++; return n; }
  function logical(raw, blocks) { const out = new Uint8Array(blocks * KEEP + raw.length - blocks * BLK);
    for (let i = 0; i < blocks; i++) out.set(raw.subarray(i * BLK, i * BLK + KEEP), i * KEEP);
    out.set(raw.subarray(blocks * BLK), blocks * KEEP); return out; }
  function crc16(d, c = 0) { for (const b of d) { c ^= b << 8;
    for (let k = 0; k < 8; k++) c = c & 0x8000 ? ((c << 1) ^ 0x1021) & 0xFFFF : (c << 1) & 0xFFFF; } return c; }
  function dec(b) { const o = Uint8Array.from(b); let key = 0xFFFF;
    for (let i = 0; i < o.length; i++) { o[i] ^= key & 0xFF; key = ((key << 1) ^ (key & 0x8000 ? 0x1021 : 0)) & 0xFFFF; } return o; }
  const le = (a, o, n) => { let v = 0; for (let i = n - 1; i >= 0; i--) v = v * 256 + a[o + i]; return v; };
  function damage(img) {
    if (img.length < 0x40) return "too short";
    const h = dec(img.subarray(0, 0x40));
    if (crc16(h.subarray(2, 0x40)) !== le(h, 0, 2)) return "header CRC";
    const count = le(h, 8, 2);
    if (count < 1 || count > 8 || img.length < 0x40 + 0x50 * count) return "file list";
    const lst = img.subarray(0x40, 0x40 + 0x50 * count);
    if (crc16(lst) !== le(h, 2, 2)) return "file list CRC";
    for (let i = 0; i < count; i++) {
      const e = dec(lst.subarray(i * 0x50, (i + 1) * 0x50));
      const off = le(e, 8, 4), size = le(e, 12, 4), typ = le(e, 0, 2);
      if (off + size > img.length) return "file cut short";
      if ((typ === 0 || typ === 100) && crc16(img.subarray(off, off + size)) !== le(e, 4, 2)) return "file CRC";
    }
    return null; }
  function loadPackage(raw) {
    if (raw.length < BLOCKS * BLK) throw new Error("not an FM-1 package");
    let n = blockCount(raw), img = logical(raw, n);
    if (n !== BLOCKS && damage(img)) { const alt = logical(raw, BLOCKS); if (!damage(alt)) { img = alt; n = BLOCKS; } }
    const ib = identityBlocks(raw), pn = ib === BLOCKS ? BLOCKS : Math.min(ib, n);
    let product = ""; for (let i = 0; i < pn; i++) { const m = raw[i * BLK + KEEP]; if (m !== 0x7D) product += String.fromCharCode((m - i - 1) & 0xFF); }
    const bad = damage(img); if (bad) throw new Error("damaged package (" + bad + ")");
    return { product, image: img }; }

  // ---- MIDI ----
  let access = null;
  async function init() { access = await navigator.requestMIDIAccess({ sysex: true }); }
  async function open(inp, out) {
    // a port that just appeared (the loader after a replug) drops what is sent before it is open; never wait forever on it
    const lim = p => Promise.race([p, sleep(2000).then(() => { throw new Error("open timeout"); })]);
    await lim(inp.open()); await lim(out.open());
    const q = [], waiters = [];
    const on = e => { if (e.data[0] !== 0xF0) return; const w = waiters.shift(); w ? w(e.data) : q.push(e.data); };
    inp.addEventListener("midimessage", on);
    return {
      name: inp.name, inp, out,
      send(p) { try { out.send(p); return true; } catch (_) { return false; } },
      read(ms) { if (q.length) return Promise.resolve(q.shift());
        return new Promise(r => { const w = d => { clearTimeout(t); r(d); }; waiters.push(w);
          const t = setTimeout(() => { const i = waiters.indexOf(w); if (i >= 0) waiters.splice(i, 1); r(null); }, ms); }); },
      drain() { q.length = 0; },
      get lost() { return inp.state === "disconnected"; },
      close() { inp.removeEventListener("midimessage", on);   // Windows MIDI ports are exclusive: really let go
        try { inp.close(); } catch (_) {} try { out.close(); } catch (_) {} },
    }; }
  function pairOut(inp) { const outs = [...access.outputs.values()];
    const base = s => s.replace(/\s+\d+$/, "");
    return outs.find(o => o.name === inp.name) || outs.find(o => base(o.name) === base(inp.name)) || (outs.length === 1 ? outs[0] : null); }
  async function handshake(link, tries = 2) { link.drain();
    for (let t = 0; t < tries; t++) { if (!link.send(HS_QUERY)) return null;
      const end = Date.now() + 1000; let left;
      while ((left = end - Date.now()) > 0) { const p = await link.read(left); if (!p) break; const id = parseIdentity(p); if (id) return id; } }
    return null; }
  async function find(want) {
    for (const inp of access.inputs.values()) {
      if (!PORT_RE.test(inp.name) || inp.state === "disconnected") continue;
      const out = pairOut(inp); if (!out) continue;
      if (/ble|#/i.test(inp.name)) continue;   // bluetooth links, not the USB updater
      let link; try { link = await open(inp, out); } catch (_) { try { inp.close(); out.close(); } catch (e) {} continue; }
      await sleep(300);
      const id = await handshake(link);
      if (id && (!want || want(id))) return { link, id };
      link.close();
    }
    return null; }
  let onWait = null;
  async function waitFor(want, secs) { const end = Date.now() + secs * 1000;
    try { await init(); } catch (_) {}   // once: Chrome adds the replugged FM-1 to this list itself
    while (Date.now() < end) {
      if (onWait) onWait([...access.inputs.values()].map(i => i.name + (i.state === "disconnected" ? " (gone)" : "")).join(", ") || "none");
      const d = await find(want); if (d) return d; await sleep(1000); } return null; }
  async function serve(link, image, finish, idle, progress) {
    let served = 0, last = Date.now();
    for (;;) {
      const p = await link.read(1000);
      if (!p) { if (link.lost) return { served, lost: true }; if (Date.now() - last > idle * 1000) return { served }; continue; }
      const r = parseRequest(p); if (!r) continue; last = Date.now();
      if (r.addr === FINISH_CHECK || r.addr === FINISH_WRITE) {
        link.send(response(r.addr, [..."success"].map(c => c.charCodeAt(0)).concat(0)));
        if (r.addr === finish) return { served, finished: true }; continue; }
      if (r.n > MAXDATA || r.addr + r.n > image.length) throw new Error("the device asked for data outside the package");
      await sleep(10);
      if (!link.send(response(r.addr, image.subarray(r.addr, r.addr + r.n), r.fl))) return { served, lost: true };
      served++; progress(r.addr + r.n);
    } }
  async function install(dev, pkg, step) {
    const { image, product } = pkg;
    if (dev.id.text.replace(/^ota-/, "").split("_")[0] !== product.split("_")[0]) { dev.link.close(); throw new Error(`the device is ${dev.id.text}, the package is for ${product}`); }
    if (dev.id.loader && !OWN_LOADER_RE.test(dev.id.text)) { dev.link.close(); throw new Error(`the FM-1 is in another firmware's update mode (${dev.id.text}); finish that first`); }
    let ota = dev;
    if (!dev.id.loader) {
      step("starting the update on " + dev.id.text);
      dev.link.send(UPGRADE); await sleep(2000);
      const r = await serve(dev.link, image, FINISH_CHECK, 8, () => step("checking the package…"));
      dev.link.close();
      if (!r.finished) throw new Error("the FM-1 stopped answering; nothing was written");
      step("switching to update mode…"); await sleep(3000);
      ota = await waitFor(i => i.loader, 10);
      if (!ota) { step("now unplug the fm-1's usb cable and plug it back in. it carries on by itself"); ota = await waitFor(i => i.loader, 120); }
      if (!ota) throw new Error("the update loader did not appear (chrome sees: " + [...access.inputs.values()].map(i => i.name + " " + i.state).join(", ") + "). Replug the USB cable and press connect, then install again");
    }
    step("writing", 0);
    ota.link.send(UPGRADE); await sleep(2000);
    const w = await serve(ota.link, image, FINISH_WRITE, 180, end => step("writing", Math.min(99, Math.floor(end * 100 / image.length))));
    ota.link.close();
    if (!w.finished) throw new Error("the loader stopped. Replug the USB cable and press connect, then install again to finish");
    step("writing", 100);
    step("restarting…"); await sleep(3000);
    const back = await waitFor(i => !i.loader, 120);
    if (!back) throw new Error("the FM-1 did not come back: power-cycle it");
    back.link.close();
    if (back.id.text !== product) throw new Error(`written, but the FM-1 reports ${back.id.text}`);
    return back.id.text; }

  return { init, find, install, loadPackage, set onWait(f) { onWait = f; } };
})();
