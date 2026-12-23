import Canon.Lyubashenko.Proofs.Contraction.LinkNumberBridge
import Canon.Lyubashenko.Proofs.Contraction.SlideCup

/-!
# Every closed class is cut open

Every minimum of a closed word that closes an arc on itself is slid to the left end of the bottom
line and turned so that its left end runs down.  What remains above these minima has no closed
component and joins the two ends of every pair.

## Main results

* `Lyubashenko.Contraction.exists_openedWord`
* `Lyubashenko.Contraction.exists_cutTangle_opening`
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Canon Canon.SlicedTangle

namespace Lyubashenko.Contraction

theorem length_cutWord : ∀ k, (cutWord k).length = 2 * k
  | 0 => rfl
  | k + 1 => by simp [cutWord, length_cutWord k]; omega

/-- A word between passive strands on the right is a path. -/
theorem isPath_map_addRight (R : List Bool) : ∀ {x : List (Slab sig)} {l l' : List Bool},
    WordCat.IsPath l x l' → WordCat.IsPath (l ++ R) (x.map (Slab.addRight R)) (l' ++ R)
  | [], _, _, h => congrArg (· ++ R) h
  | s :: x, _, _, ⟨rfl, h⟩ =>
    ⟨(Slab.addRight_src R s).symm, by simpa using isPath_map_addRight R h⟩

/-- Words with one morphism may be exchanged in front of a word. -/
theorem ofWord_append_congr {a a' b b' : List (Slab sig)} {v m w : List Bool}
    (h₁ : WordCat.IsPath v a m) (h₁' : WordCat.IsPath v a' m)
    (h₂ : WordCat.IsPath m b w) (h₂' : WordCat.IsPath m b' w)
    (ea : ofWord a h₁ = ofWord a' h₁') (eb : ofWord b h₂ = ofWord b' h₂')
    (h : WordCat.IsPath v (a ++ b) w) (h' : WordCat.IsPath v (a' ++ b') w) :
    ofWord _ h = ofWord _ h' := by
  show ofWord a h₁ ≫ ofWord b h₂ = ofWord a' h₁' ≫ ofWord b' h₂'
  rw [ea, eb]

/-- A word of events closes up lines of one length only. -/
theorem valid_length_unique : ∀ {w : List Ev} {D D' : List Bool}, Valid w D → Valid w D' →
    D.length = D'.length
  | [], _, _, h, h' => by rw [show _ = [] from h, show _ = [] from h']
  | .cross i _ :: w, D, D', ⟨_, h⟩, ⟨_, h'⟩ => by
    simpa [Canon.SlicedTangle.length_swapAt] using valid_length_unique h h'
  | .cap i :: w, D, D', ⟨hi, _, h⟩, ⟨hi', _, h'⟩ => by
    have := valid_length_unique h h'
    rw [length_erase2 hi, length_erase2 hi'] at this
    omega
  | .cup i _ :: w, D, D', ⟨hi, h⟩, ⟨hi', h'⟩ => by
    have := valid_length_unique h h'
    rw [length_insert2 hi, length_insert2 hi'] at this
    omega

/-- A slab beside a word may be put below it or above it. -/
theorem ofWord_exchange_of (x : Slab sig) : ∀ {C : List (Slab sig)} {q p : List Bool},
    WordCat.IsPath q C p → ∀ {v w : List Bool}
    (h : WordCat.IsPath v (C.map (Slab.addRight x.src) ++ [x.addLeft p]) w)
    (h' : WordCat.IsPath v (x.addLeft q :: C.map (Slab.addRight x.tgt)) w),
    ofWord _ h = ofWord _ h'
  | [], q, _, hC, v, w, h, h' => by
    obtain rfl := hC
    exact ofWord_congr rfl h h'
  | ⟨cl, g, cr⟩ :: C, _, p, ⟨rfl, hC⟩, v, w, h, h' => by
    obtain ⟨xl, g', xr⟩ := x
    set x : Slab sig := ⟨xl, g', xr⟩
    set c : Slab sig := ⟨cl, g, cr⟩
    obtain ⟨hv, hh⟩ := h
    have h₁ : WordCat.IsPath (c.addRight x.src).tgt
        (x.addLeft c.tgt :: C.map (Slab.addRight x.tgt)) w := by
      obtain ⟨m, hm, hm'⟩ := isPath_append_iff.1 hh
      obtain rfl : w = p ++ x.tgt := by simpa using hm'.2.symm
      exact ⟨by simp, by simpa using isPath_map_addRight x.tgt hC⟩
    refine (congrArg (ofWord [c.addRight x.src] ⟨hv, rfl⟩ ≫ ·)
      (ofWord_exchange_of x hC hh h₁)).trans ?_
    have k₁ : WordCat.IsPath v [c.addRight x.src, x.addLeft c.tgt] (x.addLeft c.tgt).tgt :=
      ⟨hv, h₁.1, rfl⟩
    have k₂ : WordCat.IsPath v [x.addLeft c.src, c.addRight x.tgt] (x.addLeft c.tgt).tgt :=
      ⟨h'.1, by simp [WordCat.IsPath]⟩
    refine ofWord_append_congr k₁ k₂ h₁.2 h₁.2 ?_ rfl ⟨hv, h₁⟩ h'
    have e₁ : [c.addRight x.src, x.addLeft c.tgt] = [(⟨cl, g, (cr ++ xl) ++ (g'.dom ++ xr)⟩ :
        Slab sig), ⟨cl ++ (g.cod ++ (cr ++ xl)), g', xr⟩] := by
      simp [c, x, Slab.addLeft, Slab.addRight, Slab.src, Slab.tgt]
    have e₂ : [x.addLeft c.src, c.addRight x.tgt] = [(⟨cl ++ (g.dom ++ (cr ++ xl)), g', xr⟩ :
        Slab sig), ⟨cl, g, (cr ++ xl) ++ (g'.cod ++ xr)⟩] := by
      simp [c, x, Slab.addLeft, Slab.addRight, Slab.src, Slab.tgt]
    exact (ofWord_congr e₁ k₁ (e₁ ▸ k₁)).trans
      ((ofWord_interchange cl (cr ++ xl) xr g g' (e₁ ▸ k₁) (e₂ ▸ k₂)).trans
        (ofWord_congr e₂ k₂ (e₂ ▸ k₂)).symm)

/-- A slab beside a word that starts at the empty line may be put below it or above it. -/
theorem ofWord_exchange (x : Slab sig) {C : List (Slab sig)} {p : List Bool}
    (hC : WordCat.IsPath [] C p) {v w : List Bool}
    (h : WordCat.IsPath v (C.map (Slab.addRight x.src) ++ [x.addLeft p]) w)
    (h' : WordCat.IsPath v (x :: C.map (Slab.addRight x.tgt)) w) :
    ofWord _ h = ofWord _ h' :=
  ofWord_exchange_of x hC h h'

/-- An event on shifted places leaves the places below it alone. -/
theorem mate_shift_lt {w' : List Ev} {o : ℕ} (hlow : ∀ n < o, mate w' n < o) (e : Ev) {n : ℕ}
    (hn : n < o) : mate (e.shift o :: w') n = mate w' n := by
  have h := hlow n hn
  cases e with
  | cross i p =>
    simp only [Ev.shift, mate]
    rw [show Equiv.swap (o + i) (o + i + 1) n = n from
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  | cap i =>
    simp only [Ev.shift, mate]
    rw [if_neg (by omega), if_neg (by omega), show del2 (o + i) n = n by simp [del2]; omega]
    simp [ins2]; omega
  | cup i d =>
    simp only [Ev.shift, mate]
    rw [show ins2 (o + i) n = n by simp [ins2]; omega, if_neg (by omega), if_neg (by omega)]
    simp [del2]; omega

/-- An event on shifted places pairs the shifted places as the event does. -/
theorem mate_shift_add {w w' : List Ev} {o : ℕ} {D : List Bool} (e : Ev)
    (hV : Valid (e :: w) D)
    (hs : ∀ D', Valid w D' → ∀ n < D'.length, mate w' (o + n) = o + mate w n) {n : ℕ}
    (hn : n < D.length) : mate (e.shift o :: w') (o + n) = o + mate (e :: w) n := by
  cases e with
  | cross i p =>
    obtain ⟨hi, hw⟩ := hV
    have hsw : ∀ m, Equiv.swap (o + i) (o + i + 1) (o + m) = o + Equiv.swap i (i + 1) m :=
      fun m => by simp only [Equiv.swap_apply_def]; split_ifs <;> omega
    simp only [Ev.shift, mate]
    rw [hsw, hs _ hw _ (by
      rw [Canon.SlicedTangle.length_swapAt, Equiv.swap_apply_def]; split_ifs <;> omega), hsw]
  | cap i =>
    obtain ⟨hi, hd, hw⟩ := hV
    simp only [Ev.shift, mate]
    by_cases h₁ : n = i
    · subst h₁; simp; omega
    by_cases h₂ : n = i + 1
    · subst h₂; rw [if_neg (by omega), if_pos (by omega)]; simp
    rw [if_neg (by omega), if_neg (by omega), if_neg h₁, if_neg h₂,
      show del2 (o + i) (o + n) = o + del2 i n by simp only [del2]; split_ifs <;> omega,
      hs _ hw _ (by rw [length_erase2 hi]; unfold del2; split_ifs <;> omega)]
    simp only [ins2]; split_ifs <;> omega
  | cup i d =>
    obtain ⟨hi, hw⟩ := hV
    have hl := length_insert2 hi d (!d)
    have a₁ := hs _ hw i (by omega)
    have a₂ := hs _ hw (i + 1) (by omega)
    have a₃ := hs _ hw (ins2 i n) (by rw [hl]; unfold ins2; split_ifs <;> omega)
    simp only [Ev.shift, mate]
    rw [show ins2 (o + i) (o + n) = o + ins2 i n by simp only [ins2]; split_ifs <;> omega, a₃,
      show o + i + 1 = o + (i + 1) by omega, a₁, a₂]
    have hm := hw.mate
    have hb : ins2 i n < (insert2 D i d !d).length := by rw [hl]; unfold ins2; split_ifs <;> omega
    have q₀ : mate w (ins2 i n) = i → mate w (i + 1) ≠ i ∧ mate w (i + 1) ≠ i + 1 := fun e =>
      ⟨fun e' => by
        have h₁ := hm.inv (i + 1) (by omega)
        have h₂ := hm.inv _ hb
        rw [e'] at h₁
        rw [e] at h₂
        exact (ins2_ne i n).2 (h₂.symm.trans h₁), hm.ne (by omega)⟩
    have q₁ : mate w (ins2 i n) = i + 1 → mate w i ≠ i ∧ mate w i ≠ i + 1 := fun e =>
      ⟨hm.ne (by omega), fun e' => by
        have h₁ := hm.inv i (by omega)
        have h₂ := hm.inv _ hb
        rw [e'] at h₁
        rw [e] at h₂
        exact (ins2_ne i n).1 (h₂.symm.trans h₁)⟩
    simp only [Nat.add_left_cancel_iff, del2]
    split_ifs <;> omega

/-- A shifted slab has the shifted event. -/
theorem evOfSlab_addLeft (p : List Bool) : ∀ x : Slab sig,
    evOfSlab (x.addLeft p) = (evOfSlab x).shift p.length
  | ⟨l, .box (q, s, t), r⟩ | ⟨l, .cup s, r⟩ | ⟨l, .cap s, r⟩ => by
    simp [Slab.addLeft, evOfSlab, Ev.shift]

/-- A word above the minima of the cuts of a suffix of a closed word, with their properties. -/
def IsOpened (W : List (Slab sig)) (v : List Bool) (k : ℕ) (W' : List (Slab sig)) : Prop :=
  WordCat.IsPath (cutWord k ++ v) W' [] ∧
    (∀ a < k, mate (W'.map evOfSlab) (2 * a) = 2 * a + 1) ∧
    (∀ n < v.length, mate (W'.map evOfSlab) (2 * k + n) = 2 * k + mate (W.map evOfSlab) n) ∧
    NoClose (W'.map evOfSlab) ∧
    ∀ (h₁ : WordCat.IsPath v ((cupSlabs k).map (Slab.addRight v) ++ W') [])
      (h₂ : WordCat.IsPath v W []), ofWord _ h₁ = ofWord _ h₂

/-- An opened word pairs the places of the cuts among themselves. -/
theorem IsOpened.mate_lt {W W' : List (Slab sig)} {v : List Bool} {k : ℕ}
    (h : IsOpened W v k W') {n : ℕ} (hn : n < 2 * k) : mate (W'.map evOfSlab) n < 2 * k := by
  obtain ⟨hp, hpair, -⟩ := h
  obtain ⟨a, rfl | rfl⟩ : ∃ a, n = 2 * a ∨ n = 2 * a + 1 := ⟨n / 2, by omega⟩
  · rw [hpair a (by omega)]; omega
  · have := (valid_evOfSlab hp).mate.inv (2 * a) (by simp [length_cutWord]; omega)
    rw [hpair a (by omega)] at this
    rw [this]; omega

/-- A slab that closes no arc is put beside the minima. -/
theorem IsOpened.cons {x : Slab sig} {W W' : List (Slab sig)} {k : ℕ}
    (hW : WordCat.IsPath x.tgt W []) (h : IsOpened W x.tgt k W')
    (hx : ∀ i d, evOfSlab x = .cup i d → mate (W.map evOfSlab) i ≠ i + 1) :
    IsOpened (x :: W) x.src k (x.addLeft (cutWord k) :: W') := by
  have hlow : ∀ n < 2 * k, mate (W'.map evOfSlab) n < 2 * k := fun n hn => h.mate_lt hn
  obtain ⟨hp, hpair, hs, hc, heq⟩ := h
  have hev : (x.addLeft (cutWord k) :: W').map evOfSlab =
      (evOfSlab x).shift (2 * k) :: W'.map evOfSlab := by
    rw [List.map_cons, evOfSlab_addLeft, length_cutWord]
  refine ⟨⟨(by simp), by simpa using hp⟩, fun a ha => ?_,
    fun n hn => ?_, ?_, fun h₁ h₂ => ?_⟩
  · rw [hev, mate_shift_lt hlow _ (by omega), hpair a ha]
  · rw [hev, List.map_cons]
    exact mate_shift_add _ (D := x.src) (valid_evOfSlab (W := x :: W) ⟨rfl, hW⟩)
      (fun D' hD' m hm => hs m (by
        have e := valid_evOfSlab hW
        have : D'.length = x.tgt.length := valid_length_unique hD' e
        omega)) hn
  · rw [hev]
    cases hx' : evOfSlab x with
    | cup i d =>
      refine ⟨?_, hc⟩
      have hi : i + 1 < x.tgt.length := by
        obtain ⟨l, g, r⟩ := x
        cases g with
        | cup s =>
          obtain ⟨rfl, rfl⟩ : l.length = i ∧ s = d := by simpa [evOfSlab] using hx'
          simp [Slab.tgt, Gen.cod]
        | box g => obtain ⟨p, s, t⟩ := g; simp [evOfSlab] at hx'
        | cap s => simp [evOfSlab] at hx'
      have := hx i d hx'
      rw [hs i (by omega)]
      omega
    | cross i p => exact hc
    | cap i => exact hc
  · have hC : WordCat.IsPath x.src (x :: (cupSlabs k).map (Slab.addRight x.tgt))
        (cutWord k ++ x.tgt) :=
      ⟨rfl, isPath_map_addRight x.tgt (isPath_cupSlabs k)⟩
    have hC' : WordCat.IsPath x.src
        ((cupSlabs k).map (Slab.addRight x.src) ++ [x.addLeft (cutWord k)])
        (cutWord k ++ x.tgt) :=
      (isPath_map_addRight x.src (isPath_cupSlabs k)).append
        ⟨(by simp), by simp [WordCat.IsPath]⟩
    refine (ofWord_congr (by simp) h₁ (hC'.append hp)).trans ?_
    refine (ofWord_append_congr hC' hC hp hp (ofWord_exchange x (isPath_cupSlabs k) hC' hC) rfl
      (hC'.append hp) (hC.append hp)).trans ?_
    exact congrArg (ofWord [x] ⟨rfl, rfl⟩ ≫ ·)
      (heq ((isPath_map_addRight x.tgt (isPath_cupSlabs k)).append hp) hW)

/-- A minimum that closes an arc becomes one more cut. -/
theorem IsOpened.cons_close {l r : List Bool} {s : Bool} {W W' : List (Slab sig)} {k : ℕ}
    (hW : WordCat.IsPath (Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)) W [])
    (h : IsOpened W (Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)) k W')
    (hx : mate (W.map evOfSlab) l.length = l.length + 1) :
    ∃ W'', IsOpened (⟨l, .cup s, r⟩ :: W) (Slab.src (⟨l, .cup s, r⟩ : Slab sig)) (k + 1) W'' := by
  obtain ⟨hp, hpair, hs, hc, heq⟩ := h
  set p := cutWord k ++ l with hpdef
  obtain ⟨H, hHe, hHp, hH⟩ := exists_slide s p.reverse r
  rw [List.reverse_reverse] at hHp
  simp only [List.reverse_reverse, List.length_reverse] at hH hHe
  set i := p.length with hi
  have hi' : i = 2 * k + l.length := by simp [hi, hpdef, length_cutWord]
  set w' := W'.map evOfSlab
  have hlen : (Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)).length = l.length + r.length + 2 := by
    simp [Slab.tgt, Gen.cod]; omega
  have hWm := (valid_evOfSlab hW).mate
  have m₀ : mate w' i = i + 1 := by
    rw [hi', hs _ (by omega), hx]; omega
  have hm' : mate (W.map evOfSlab) (l.length + 1) = l.length := by
    rw [← hx, hWm.inv _ (by omega)]
  have m₁ : mate w' (i + 1) = i := by
    rw [hi', show 2 * k + l.length + 1 = 2 * k + (l.length + 1) by omega, hs _ (by omega), hm']
  -- the pairing above the slid crossings
  set w₂ := moveEvs i ++ w'
  have hm := mate_moveEvs i w'
  have h0 : mate w₂ 0 = 1 := by
    rw [show w₂ = moveEvs i ++ w' from rfl, hm, show moveTo i 0 = i from rfl, m₀]
    simp [moveFrom]
  have h1 : mate w₂ 1 = 0 := by
    rw [show w₂ = moveEvs i ++ w' from rfl, hm, show moveTo i 1 = i + 1 from rfl, m₁]
    simp [moveFrom]
  have hpair₂ : ∀ a < k + 1, mate w₂ (2 * a) = 2 * a + 1 := by
    intro a ha
    cases a with
    | zero => simpa using h0
    | succ a =>
      rw [show w₂ = moveEvs i ++ w' from rfl, hm,
        show moveTo i (2 * (a + 1)) = 2 * a by
          rw [moveTo, if_neg (by omega), if_neg (by omega), ins2, if_pos (by omega)]; omega,
        hpair a (by omega)]
      simp only [moveFrom, del2]; split_ifs <;> omega
  have hrest : ∀ n < l.length + r.length, mate w₂ (2 * (k + 1) + n) =
      2 * (k + 1) + mate (.cup l.length s :: W.map evOfSlab) n := by
    intro n hn
    have hb : ins2 l.length n < l.length + r.length + 2 := by unfold ins2; split_ifs <;> omega
    have hb' : ins2 l.length n ≠ l.length ∧ ins2 l.length n ≠ l.length + 1 := ins2_ne _ _
    have q0 : mate (W.map evOfSlab) (ins2 l.length n) ≠ l.length := fun e => by
      have := hWm.inv _ (hlen ▸ hb)
      rw [e, hx] at this; omega
    have q1 : mate (W.map evOfSlab) (ins2 l.length n) ≠ l.length + 1 := fun e => by
      have := hWm.inv _ (hlen ▸ hb)
      rw [e, hm'] at this; omega
    rw [show w₂ = moveEvs i ++ w' from rfl, hm,
      show moveTo i (2 * (k + 1) + n) = 2 * k + ins2 l.length n by
        simp only [moveTo, ins2, hi']; split_ifs <;> omega, hs _ (hlen ▸ hb)]
    simp only [mate, q0, q1, if_false, moveFrom, del2, hi']
    split_ifs <;> omega
  -- the turning
  let F : List (Slab sig) := if s then flipSlabs (p ++ r) else []
  have hF : WordCat.IsPath (false :: true :: (p ++ r)) F (s :: (!s) :: (p ++ r)) := by
    cases s
    · exact rfl
    · exact isPath_flipSlabs _
  have hfix : ∀ n, n < 2 * (k + 1) + (l.length + r.length) →
      mate ((F ++ (H ++ W')).map evOfSlab) n = mate w₂ n := by
    intro n hn
    rw [List.map_append, List.map_append, hHe]
    cases s
    · rfl
    · rw [show F.map evOfSlab = _ from map_evOfSlab_flipSlabs _,
        mate_flipEvs_append (by simp [mate, h1, w₂, w'])]
      show Equiv.swap 0 1 (mate w₂ (Equiv.swap 0 1 n)) = mate w₂ n
      rcases Nat.lt_or_ge n 2 with hn₂ | hn₂
      · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · simp [h0, h1]
        · simp [h0, h1]
      · rw [show Equiv.swap 0 1 n = n from
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        have hb : moveTo i n ≠ i ∧ moveTo i n ≠ i + 1 := by
          unfold moveTo ins2; split_ifs <;> omega
        refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) (fun e => ?_) <;>
          rw [show w₂ = moveEvs i ++ w' from rfl, hm] at e <;>
          have hinv := (valid_evOfSlab hp).mate.inv (moveTo i n) (by
            rw [List.length_append, length_cutWord]
            have := hlen
            simp only [moveTo, ins2, hi']
            split_ifs <;> omega) <;>
          unfold moveFrom del2 at e <;> split_ifs at e with h₁ h₂ <;> first | omega | skip
        · rw [h₁, m₀] at hinv; omega
        · rw [h₂, m₁] at hinv; omega
  refine ⟨F ++ (H ++ W'), ?_, fun a ha => ?_, fun n hn => ?_, ?_, fun h₁ h₂ => ?_⟩
  · have hp' : WordCat.IsPath (p ++ s :: (!s) :: r) W' [] := by
      simpa [hpdef, Slab.tgt, Gen.cod] using hp
    have := hF.append (hHp.append hp')
    simpa [hpdef, cutWord, Slab.src, Gen.dom] using this
  · rw [hfix _ (by omega), hpair₂ a ha]
  · have hn' : n < l.length + r.length := by simpa [Slab.src, Gen.dom] using hn
    rw [hfix _ (by omega), hrest n hn']
    rfl
  · rw [List.map_append, List.map_append, hHe]
    cases s
    · exact noClose_moveEvs i hc
    · rw [show F.map evOfSlab = _ from map_evOfSlab_flipSlabs _]
      exact noClose_flipEvs_append (noClose_moveEvs i hc)
        (by simp [mate, h1, w₂, w'])
  · set y : Slab sig := (⟨l, .cup s, r⟩ : Slab sig).addLeft (cutWord k)
    have hC := isPath_map_addRight (Slab.src (⟨l, .cup s, r⟩ : Slab sig)) (isPath_cupSlabs k)
    have hy : WordCat.IsPath (cutWord k ++ Slab.src (⟨l, .cup s, r⟩ : Slab sig)) [y]
        (cutWord k ++ Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)) :=
      ⟨by simp [y, Slab.addLeft, Slab.src], by simp [y, WordCat.IsPath, Slab.addLeft, Slab.tgt]⟩
    have hone : WordCat.IsPath (cutWord k ++ Slab.src (⟨l, .cup s, r⟩ : Slab sig))
        (⟨[], .cup false, p ++ r⟩ :: (F ++ H))
        (cutWord k ++ Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)) := by
      refine ⟨by simp [hpdef, Slab.src, Gen.dom], ?_⟩
      have := hF.append hHp
      simpa [hpdef, Slab.tgt, Gen.cod] using this
    have hkey : ofWord _ hone = ofWord _ hy := by
      have hsl : WordCat.IsPath (cutWord k ++ Slab.src (⟨l, .cup s, r⟩ : Slab sig))
          (⟨[], .cup s, p ++ r⟩ :: H) (cutWord k ++ Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)) :=
        ⟨by simp [hpdef, Slab.src, Gen.dom],
          by simpa [hpdef, Slab.tgt, Gen.cod] using hHp⟩
      refine Eq.trans ?_ (hH hsl hy)
      cases s
      · exact ofWord_congr rfl hone hsl
      · have hflip : WordCat.IsPath (p ++ r)
            (⟨[], .cup false, p ++ r⟩ :: flipSlabs (p ++ r)) (true :: false :: (p ++ r)) :=
          ⟨by simp [Slab.src, Gen.dom], isPath_flipSlabs _⟩
        have hcup : WordCat.IsPath (p ++ r) [(⟨[], .cup true, p ++ r⟩ : Slab sig)]
            (true :: false :: (p ++ r)) :=
          ⟨by simp [Slab.src, Gen.dom], by simp [WordCat.IsPath, Slab.tgt, Gen.cod]⟩
        have e : cutWord k ++ Slab.src (⟨l, .cup true, r⟩ : Slab sig) = p ++ r := by
          simp [hpdef, Slab.src, Gen.dom]
        revert hone hsl
        rw [e]
        intro hone hsl
        exact ofWord_append_congr hflip hcup hsl.2 hsl.2 (ofWord_cup_flip _ hflip hcup) rfl
          hone hsl
    have hall : (cupSlabs (k + 1)).map (Slab.addRight (Slab.src (⟨l, .cup s, r⟩ : Slab sig))) ++
        (F ++ (H ++ W')) =
        ((cupSlabs k).map (Slab.addRight (Slab.src (⟨l, .cup s, r⟩ : Slab sig))) ++
          (⟨[], .cup false, p ++ r⟩ :: (F ++ H))) ++ W' := by
      simp [cupSlabs, Slab.addRight, hpdef, Slab.src, Gen.dom]
    set C := (cupSlabs k).map (Slab.addRight (Slab.src (⟨l, .cup s, r⟩ : Slab sig)))
    have hC' : WordCat.IsPath (Slab.src (⟨l, .cup s, r⟩ : Slab sig)) (⟨l, .cup s, r⟩ ::
        (cupSlabs k).map (Slab.addRight (Slab.tgt (⟨l, .cup s, r⟩ : Slab sig))))
        (cutWord k ++ Slab.tgt (⟨l, .cup s, r⟩ : Slab sig)) :=
      ⟨rfl, isPath_map_addRight _ (isPath_cupSlabs k)⟩
    refine (ofWord_congr hall h₁ ((hC.append hone).append hp)).trans ?_
    refine (ofWord_append_congr (hC.append hone) hC' hp hp
      ((ofWord_append_congr hC hC hone hy rfl hkey (hC.append hone) (hC.append hy)).trans
        (ofWord_exchange _ (isPath_cupSlabs k) (hC.append hy) hC')) rfl
      ((hC.append hone).append hp) (hC'.append hp)).trans ?_
    exact congrArg (ofWord [⟨l, .cup s, r⟩] ⟨rfl, rfl⟩ ≫ ·)
      (heq ((isPath_map_addRight _ (isPath_cupSlabs k)).append hp) hW)

/-- **Every closed word is opened.** -/
theorem exists_openedWord : ∀ {W : List (Slab sig)} {v : List Bool},
    WordCat.IsPath v W [] → ∃ k W', IsOpened W v k W'
  | [], _, h => ⟨0, [], h, fun a ha => absurd ha (Nat.not_lt_zero _), fun n _ => by simp [mate],
      trivial, fun _ _ => rfl⟩
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩ => by
    obtain ⟨k, W', hW'⟩ := exists_openedWord h
    cases g with
    | cup s =>
      by_cases hx : mate (W.map evOfSlab) l.length = l.length + 1
      · obtain ⟨W'', h''⟩ := hW'.cons_close h hx
        exact ⟨k + 1, W'', h''⟩
      · refine ⟨k, _, hW'.cons h fun i d e => ?_⟩
        obtain ⟨rfl, rfl⟩ : l.length = i ∧ s = d := by simpa [evOfSlab] using e
        exact hx
    | box g => exact ⟨k, _, hW'.cons h fun i d e => by simp [evOfSlab] at e⟩
    | cap s => exact ⟨k, _, hW'.cons h fun i d e => by simp [evOfSlab] at e⟩

/-- **Every closed class is the class of a tangle of the right shape behind the little arcs.** -/
theorem exists_cutTangle_opening (z : TangleB.FT.of [] ⟶ TangleB.FT.of []) :
    ∃ (k : ℕ) (g : TangleB.FT.of (cutWord k) ⟶ TangleB.FT.of []),
      TangleB.FramedHom.NoCircles g ∧
      TangleB.FramedHom.Admits g ((endLabels k).map Fin.val) ([] : List ℕ) ∧
      cutCups k ≫ g = z := by
  obtain ⟨W, h, hW⟩ := FramedHom.stacking.exists_wordClass_eq z
  obtain ⟨k, W', hp, hpair, -, hc, heq⟩ := exists_openedWord h
  rw [List.append_nil] at hp
  refine ⟨k, FramedHom.stacking.wordClass W' hp, noCircles_of_noClose hp hc, ?_, ?_⟩
  · obtain ⟨vb, hfst, hsnd⟩ := FramedHom.exists_coloured ((endLabels k).map Fin.val) (cutWord k)
      (by rw [map_val_endLabels, length_cutWord]; simp [List.length_flatMap]; omega)
    rw [← hfst]
    refine admits_of_fit hp hsnd fun n hn => ?_
    have hvb : vb.length = 2 * k := by
      rw [← length_cutWord k, ← hsnd, List.length_map]
    obtain ⟨a, rfl | rfl⟩ : ∃ a, n = 2 * a ∨ n = 2 * a + 1 := ⟨n / 2, by omega⟩
    · rw [hpair a (by omega), ← List.getElem?_map, ← List.getElem?_map, hfst, map_val_endLabels,
        getElem?_flatMap_pairs k (by omega), getElem?_flatMap_pairs k (by omega)]
      congr 1; omega
    · have hb : 2 * a < (cutWord k).length := by rw [length_cutWord]; omega
      have := (valid_evOfSlab hp).mate.inv (2 * a) hb
      rw [hpair a (by omega)] at this
      rw [this, ← List.getElem?_map, ← List.getElem?_map, hfst, map_val_endLabels,
        getElem?_flatMap_pairs k (by omega), getElem?_flatMap_pairs k (by omega)]
      congr 1; omega
  · rw [← hW]
    have e : (cupSlabs k).map (Slab.addRight ([] : List Bool)) = cupSlabs k :=
      (List.map_congr_left fun x _ => by
        obtain ⟨a, g, b⟩ := x
        exact congrArg (Slab.mk a g) (List.append_nil b)).trans (List.map_id _)
    have h₁ : WordCat.IsPath [] (cupSlabs k ++ W') [] := (isPath_cupSlabs k).append hp
    have hw := (congrArg FramedHom.stacking.real
      ((ofWord_congr (by rw [e]) h₁ (e.symm ▸ h₁)).trans (heq (e.symm ▸ h₁) h)))
    rw [FramedHom.stacking.real_ofWord, FramedHom.stacking.real_ofWord] at hw
    refine Eq.trans ?_ hw
    refine Eq.trans ?_ (FramedHom.stacking.wordClass_append (isPath_cupSlabs k) hp).symm
    rw [wordClass_cupSlabs]
    rfl

end Lyubashenko.Contraction
