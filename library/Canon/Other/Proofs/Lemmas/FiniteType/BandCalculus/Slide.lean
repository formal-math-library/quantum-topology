import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Pattern
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls

/-!
# Sliding a commutator into the next pattern

The commutator of a braid with the full twist of the last two strands is absorbed over the patterns
of a level when the doubling excess of the braid is absorbed over the next one: the twist is pulled
into a new pair of ends of the pattern. Conversely, for a braid whose excess is a conjugate of the
braid itself, absorbing the commutator is enough to absorb the braid over the next level.

## Main results

* `Canon.SlicedTangle.commutator_mem_absorbedBraids`: from the excess to the commutator.
* `Canon.SlicedTangle.mem_absorbedBraids_succ`: from the commutator to the braid.
-/

noncomputable section

namespace Canon.SlicedTangle

open BraidGroup (ofWord toPerm natGen inclusion doubleLast doublingExcess insertBeforeLast
  toPerm_doublingExcess)
open CodeValue (Word)
open scoped commutatorElement

variable {κ : Type} [Inhabited κ] {n j M : ℕ} {D E : Set (TangleEnd κ)}
  {s t L P : List (TangleEnd κ)} {W : Word κ}

/-! ### Braids on bundles -/

/-- A word read on more strands gives the included braid. -/
theorem ofWord_shiftWord_zero {N : ℕ} (h : M ≤ N) (w : BraidWord M) :
    ofWord (shiftWord 0 (show 0 + M ≤ N by omega) w) = inclusion h (ofWord w) :=
  BraidGroup.ofWord_map_inclusion h w (fun i => ⟨0 + i, by omega⟩) fun i => Nat.zero_add _

/-- A pure word read on one strand more is pure. -/
theorem toPerm_shiftWord_zero {w : BraidWord (M + 1)} (hw : toPerm (ofWord w) = 1) :
    toPerm (ofWord (shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) w)) = 1 := by
  rw [ofWord_shiftWord_zero (M + 1).le_succ]
  exact MonoidHom.mem_ker.1 (BraidGroup.inclusion_mem_pure _ (MonoidHom.mem_ker.2 hw))

omit [Inhabited κ] in
/-- A word away from the bundle has straight strands over the bundle. -/
theorem bundleSlices_shiftWord (hP : P.length = M) (t : List (TangleEnd κ)) (w : BraidWord M) :
    bundleSlices P t (shiftWord 0 (show 0 + M ≤ M + 1 by omega) w) =
      (braidSlices P w).map (Slice.whisker · [] t) := by
  rw [bundleSlices, bundleWord_shiftWord]
  simpa using braidSlices_shiftWord (Coupon := NoCoupon κ) (l := []) (t := P) (r := t) hP
    (show [].length + M ≤ M + t.length by simp) w

/-- The slices of a product are those of the factors, the left one on top. -/
theorem wordIsotopic_bundle_mul (hL : L.length = M) (ht : 1 ≤ t.length)
    {u v w : BraidWord (M + 1)} (hv : toPerm (ofWord v) = 1) (hw : toPerm (ofWord w) = 1)
    (e : ofWord u = ofWord v * ofWord w) :
    WordIsotopic (L ++ t) (L ++ t) (bundleSlices L t u)
      (bundleSlices L t w ++ bundleSlices L t v) := by
  rw [← BraidGroup.ofWord_append] at e
  have := (wordIsotopic_bundleSlices_congr hL ht e).cast rfl
    (braidEnds_bundleWord hL (by rw [e, BraidGroup.ofWord_append, map_mul, hv, hw, mul_one]) t)
  rwa [bundleSlices_append v (by rw [hw]; rfl) (braidEnds_bundleWord hL hw t)] at this

/-- Inverse words on a bundle cancel. -/
theorem wordIsotopic_bundle_cancel (hL : L.length = M) (ht : 1 ≤ t.length)
    {v w : BraidWord (M + 1)} (hw : toPerm (ofWord w) = 1) (e : ofWord v * ofWord w = 1) :
    WordIsotopic (L ++ t) (L ++ t) (bundleSlices L t w ++ bundleSlices L t v) [] := by
  have hv : toPerm (ofWord v) = 1 := by rw [eq_inv_of_mul_eq_one_left e, map_inv, hw, inv_one]
  simpa [bundleSlices, bundleWord, cableWord, braidSlices] using
    (wordIsotopic_bundle_mul hL ht hv hw (u := []) (by rw [e, BraidGroup.ofWord_nil])).symm

/-- The full twist of the last two strands, as a word. -/
def twistTop (M : ℕ) (o : Bool) : BraidWord (M + 1 + 1) :=
  [(⟨M, by omega⟩, o), (⟨M, by omega⟩, o)]

/-- The words of the full twist and of its inverse. -/
theorem ofWord_twistTop (M : ℕ) :
    ofWord (twistTop M true) = natGen (M + 2) M ^ 2 ∧
      ofWord (twistTop M false) = (natGen (M + 2) M ^ 2)⁻¹ := by
  simp only [twistTop, BraidGroup.ofWord_cons, BraidGroup.ofWord_nil, mul_one, cond_true,
    cond_false, BraidGroup.natGen_of_lt (show M < M + 2 - 1 by omega), pow_two, mul_inv_rev,
    and_self]

/-- The full twist is pure. -/
theorem toPerm_twistTop (M : ℕ) (o : Bool) : toPerm (ofWord (twistTop M o)) = 1 := by
  rw [twistTop, BraidGroup.ofWord_cons, BraidGroup.ofWord_cons, BraidGroup.ofWord_nil, mul_one,
    map_mul]
  cases o <;> simp [Equiv.swap_inv, Equiv.swap_mul_self]

omit [Inhabited κ] in
/-- With the last strand a bundle the full twist is the double crossing with it. -/
theorem bundleSlices_twistTop (hL : L.length = M) (p : TangleEnd κ) (t : List (TangleEnd κ)) :
    bundleSlices (L ++ [p]) t (twistTop M true) = (claspWord p t).map (Slice.whisker · L []) := by
  subst hL
  have hlast : toPerm (ofWord [((⟨L.length, by omega⟩ : Fin (L.length + 1 + 1 - 1)), true)])
      (Fin.last (L.length + 1)) = BraidGroup.left ⟨L.length, by omega⟩ := by
    rw [toPerm_ofWord_letter]
    exact Equiv.swap_apply_right _ _
  obtain ⟨g₁, g₂⟩ := braidSlices_blockWord (Coupon := NoCoupon κ)
    (M := L.length + 1 + t.length) true p t L [] (by omega)
  obtain ⟨k₁, k₂⟩ := braidSlices_reverse_blockWord (Coupon := NoCoupon κ)
    (M := L.length + 1 + t.length) true p t L [] (by omega)
  simp only [List.append_nil] at g₁ g₂ k₁ k₂
  simp only [bundleSlices, bundleWord, twistTop, cableWord, hlast, BraidGroup.ofWord_nil,
    map_one, Equiv.Perm.coe_one, id_eq, List.append_nil, cableLetter, BraidGroup.left,
    Fin.val_last, dite_true, add_eq_left, one_ne_zero, dite_false, List.append_assoc,
    List.singleton_append, braidSlices_append, k₁, k₂, g₂, claspWord, List.map_append]

omit [Inhabited κ] in
/-- A double crossing drawn with a new pair of ends on the strand. -/
theorem wordIsotopic_claspWord (a : TangleEnd κ) (t : List (TangleEnd κ)) :
    WordIsotopic (a :: t) (a :: t) (claspWord a t)
      (⟨[a], .cup a.flip, t⟩ :: ((claspWord a t).map (Slice.whisker · [a, a.flip] []) ++
        [⟨[], .cap a, a :: t⟩])) := by
  have pc : IsPath (Coupon := NoCoupon κ) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (wordIsotopic_comm pc (isPath_claspWord a t) []).appendLeft (u := a :: t)
    (v := [⟨[a], .cup a.flip, t⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) a [] t).appendRight
    (u := a :: t) (v := claspWord a t) (isPath_claspWord a t)
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, List.map_id'] at h₁ h₂ ⊢
  exact h₂.symm.trans h₁

omit [Inhabited κ] in
/-- A braid above a maximum on its last strand is the double below it. -/
theorem wordIsotopic_doubleLast_cap (hL : L.length = M) (p : TangleEnd κ)
    {y : BraidWord (M + 1)} (hy : toPerm (ofWord y) = 1) :
    WordIsotopic (L ++ [p] ++ [p.flip, p]) (L ++ [p])
      (bundleSlices (L ++ [p]) [p.flip, p] (bundleWord 2 y) ++ [⟨L, .cap p, [p]⟩])
      (⟨L, .cap p, [p]⟩ :: braidSlices (L ++ [p]) y) := by
  have pv : IsPath (Coupon := NoCoupon κ) [p, p.flip, p] [⟨[], .cap p, [p]⟩] [p] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have nat := (wordIsotopic_cableWord_of_pure (Coupon := NoCoupon κ) (L := L) (R := [])
    (a := p) (p := Fin.last M) (by simp [hL]) (by simp [hL]) (MonoidHom.mem_ker.2 hy)
    [p, p.flip, p] (M := M + 1 + 2) (by simp)).2 [p] (M' := M + 1) (by simp) _ pv
  have e : bundleSlices (L ++ [p]) [p.flip, p] (bundleWord 2 y) = braidSlices
      (L ++ [p] ++ [p.flip, p])
      (cableWord (show M + 1 + 2 + 1 = M + 1 + [p, p.flip, p].length by simp) (Fin.last M) y) :=
    congrArg (braidSlices _) (cableWord_cableWord (show M + 2 + 1 = M + 1 + 2 by omega)
      (show M + 1 + 2 + 1 = M + 2 + 2 by omega) one_le_two (q := Fin.last (M + 1))
      (p := Fin.last M) (by simp) y).1
  rw [e]
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, List.append_assoc] at nat ⊢
  simpa [cableWord_one] using nat

/-- The double is the excess above the braid with a straight strand added. -/
theorem wordIsotopic_excess_cap (hL : L.length = M) (p : TangleEnd κ) {y : BraidWord (M + 1)}
    (hy : toPerm (ofWord y) = 1) {d : BraidWord (M + 1 + 1)}
    (hd : ofWord d = doublingExcess M (ofWord y)) :
    WordIsotopic (L ++ [p] ++ [p.flip, p]) (L ++ [p])
      ((braidSlices (L ++ [p]) y).map (Slice.whisker · [] [p.flip, p]) ++
        (bundleSlices (L ++ [p]) [p.flip, p] d ++ [⟨L, .cap p, [p]⟩]))
      (⟨L, .cap p, [p]⟩ :: braidSlices (L ++ [p]) y) := by
  have hP : (L ++ [p]).length = M + 1 := by simp [hL]
  have h₁ := (wordIsotopic_bundle_mul (t := [p.flip, p]) hP (by simp) (v := d)
    (w := shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) y) (u := bundleWord 2 y)
    (by rw [hd]; exact toPerm_doublingExcess hy)
    (toPerm_shiftWord_zero hy)
    (by rw [hd, ofWord_shiftWord_zero (M + 1).le_succ, doublingExcess, inv_mul_cancel_right,
      BraidGroup.doubleLast_ofWord])).appendRight (u := L ++ [p]) (v := [⟨L, .cap p, [p]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  rw [bundleSlices_shiftWord hP] at h₁
  simpa only [List.append_assoc] using h₁.symm.trans (wordIsotopic_doubleLast_cap hL p hy)

omit [Inhabited κ] in
/-- A new pair clasped with the bundle on a pattern is the next pattern with the bundle bent up. -/
theorem wordIsotopic_patternStep_bend (hW : IsPath s W t) (e : TangleEnd κ) :
    WordIsotopic s (e :: e.flip :: t)
      (W ++ ⟨[], .cup e, t⟩ :: (claspWord e.flip t).map (Slice.whisker · [e] []))
      ((cupsWord (dualEnds t)).map (Slice.whisker · s []) ++
        (patternStep t e W).map (Slice.whisker · [] t)) := by
  set V : Word κ :=
    W ++ ⟨[], .cup e, t⟩ :: (claspWord e.flip t).map (Slice.whisker · [e] []) with hV
  have pV : IsPath s V (e :: e.flip :: t) := hW.append ⟨rfl, by
    simpa [Slice.tgt, Generator.tgt] using (isPath_claspWord e.flip t).whisker [e] []⟩
  have pc : IsPath (Coupon := NoCoupon κ) [] (cupsWord (dualEnds t)) (dualEnds t ++ t) := by
    simpa using isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds t)
  have pk : IsPath (Coupon := NoCoupon κ) (e :: e.flip :: (t ++ (dualEnds t ++ t)))
      ((capsWord t).map (Slice.whisker · [e, e.flip] t)) (e :: e.flip :: t) := by
    simpa using (isPath_capsWord (Coupon := NoCoupon κ) t).whisker [e, e.flip] t
  have h₁ := ((wordIsotopic_comm pV pc []).cast (s' := s)
    (t' := e :: e.flip :: (t ++ (dualEnds t ++ t))) (by simp) (by simp)).appendRight pk
  have z : WordIsotopic (Coupon := NoCoupon κ) t t
      ((cupsWord (dualEnds t)).map (Slice.whisker · t []) ++
        (capsWord t).map (Slice.whisker · [] t)) [] := by
    simpa using wordIsotopic_cups_caps_left (Coupon := NoCoupon κ) (dualEnds t)
  have h₂ := ((z.whisker [e, e.flip] []).cast (s' := e :: e.flip :: t)
    (t' := e :: e.flip :: t) (by simp) (by simp)).appendLeft pV
  simp only [hV, patternStep, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, List.map_id'] at h₁ h₂ ⊢
  exact h₂.symm.trans h₁

/-- The next pattern with the bundle bent up, a braid on its new pair and the strand on the left,
and a maximum that closes the strand with the pair. -/
def slideWord (L : List (TangleEnd κ)) (e : TangleEnd κ) (s t : List (TangleEnd κ))
    (W : Word κ) (d : BraidWord (M + 1 + 1)) : Word κ :=
  (cupsWord (dualEnds t)).map (Slice.whisker · (L ++ [e.flip] ++ s) []) ++
    ((patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) t) ++
      ((bundleSlices (L ++ [e.flip]) [e, e.flip] d).map (Slice.whisker · [] t) ++
        [⟨L, .cap e.flip, e.flip :: t⟩]))

/-- A commutator with the twist over a pattern is the excess over the next pattern. -/
theorem wordIsotopic_commutator_slide (hW : IsPath s W t) (ht : 1 ≤ t.length)
    (hL : L.length = M) (e : TangleEnd κ) {y : BraidWord (M + 1)} (hy : toPerm (ofWord y) = 1)
    {d c : BraidWord (M + 1 + 1)} (hd : ofWord d = doublingExcess M (ofWord y))
    (hc : ofWord c = ⁅inclusion (M + 1).le_succ (ofWord y), natGen (M + 2) M ^ 2⁆) :
    WordIsotopic (L ++ [e.flip] ++ s) (L ++ [e.flip] ++ t)
      (W.map (Slice.whisker · (L ++ [e.flip]) []) ++ bundleSlices (L ++ [e.flip]) t c)
      (bundleSlices (L ++ [e.flip]) s (twistTop M false) ++ slideWord L e s t W d) := by
  set P := L ++ [e.flip] with hPdef
  have hP : P.length = M + 1 := by simp [P, hL]
  set Y : Word κ := braidSlices P y
  set X : Word κ := ⟨[], .cup e, t⟩ :: (claspWord e.flip t).map (Slice.whisker · [e] [])
  set K : Word κ := [⟨L, .cap e.flip, e.flip :: t⟩]
  obtain ⟨y', hy'⟩ := BraidGroup.ofWord_surjective (ofWord y)⁻¹
  have hy'p : toPerm (ofWord y') = 1 := by rw [hy', map_inv, hy, inv_one]
  set ys := shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) y with hys
  set ys' := shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) y' with hys'
  have perm : ∀ {v w : BraidWord (M + 1 + 1)}, toPerm (ofWord v) = 1 → toPerm (ofWord w) = 1 →
      toPerm (ofWord (v ++ w)) = 1 := fun hv hw => by
    rw [BraidGroup.ofWord_append, map_mul, hv, hw, mul_one]
  have hc' : ofWord c = ofWord (ys ++ twistTop M true) * ofWord (ys' ++ twistTop M false) := by
    rw [hc, BraidGroup.ofWord_append, BraidGroup.ofWord_append, hys, hys',
      ofWord_shiftWord_zero (M + 1).le_succ, ofWord_shiftWord_zero (M + 1).le_succ, hy', map_inv,
      (ofWord_twistTop M).1, (ofWord_twistTop M).2, commutatorElement_def]
    group
  -- the commutator, factor by factor
  have pT := fun o => isPath_bundleSlices hP (toPerm_twistTop M o) t
  have py : IsPath (P ++ t) (Y.map (Slice.whisker · [] t)) (P ++ t) := by
    have := (isPath_braidSlices (Coupon := NoCoupon κ) P y).whisker [] t
    rwa [braidEnds_of_pure hP (MonoidHom.mem_ker.2 hy)] at this
  have py' := isPath_bundleSlices hP (toPerm_shiftWord_zero hy'p) t
  rw [bundleSlices_shiftWord hP] at py'
  have h₁ := wordIsotopic_bundle_mul hP ht
    (perm (toPerm_shiftWord_zero hy) (toPerm_twistTop M true))
    (perm (toPerm_shiftWord_zero hy'p) (toPerm_twistTop M false)) hc'
  rw [bundleSlices_append ys (by rw [toPerm_twistTop]; rfl)
      (braidEnds_bundleWord hP (toPerm_twistTop M true) t),
    bundleSlices_append ys' (by rw [toPerm_twistTop]; rfl)
      (braidEnds_bundleWord hP (toPerm_twistTop M false) t),
    bundleSlices_twistTop hL, hys, hys', bundleSlices_shiftWord hP,
    bundleSlices_shiftWord hP] at h₁
  -- the twist on top becomes a pair clasped with the bundle, and the braid above passes below it
  have pX : IsPath t X (e :: e.flip :: t) := ⟨rfl, by
    simpa [Slice.tgt, Generator.tgt] using (isPath_claspWord e.flip t).whisker [e] []⟩
  have pD : IsPath (P ++ [e, e.flip]) (bundleSlices P [e, e.flip] d) (P ++ [e, e.flip]) :=
    isPath_bundleSlices hP (by rw [hd]; exact toPerm_doublingExcess hy) _
  have pK : IsPath (P ++ e :: e.flip :: t) K (P ++ t) := by
    simp [P, K, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pDK : IsPath (P ++ e :: e.flip :: t)
      ((bundleSlices P [e, e.flip] d).map (Slice.whisker · [] t) ++ K) (P ++ t) := by
    refine IsPath.append ?_ pK
    simpa using pD.whisker [] t
  have z := ((wordIsotopic_claspWord e.flip t).whisker L []).cast (s' := P ++ t) (t' := P ++ t)
    (by simp [P]) (by simp [P]) |>.appendRight py
  have k := ((wordIsotopic_excess_cap hL e.flip hy hd).symm.whisker [] t).cast
    (s' := P ++ e :: e.flip :: t) (t' := P ++ t) (by simp [P]) (by simp [P]) |>.appendLeft
      (u := P ++ t) (v := X.map (Slice.whisker · P [])) (by simpa using pX.whisker P [])
  have m := ((wordIsotopic_comm (show IsPath P Y P by
      have := isPath_braidSlices (Coupon := NoCoupon κ) P y
      rwa [braidEnds_of_pure hP (MonoidHom.mem_ker.2 hy)] at this) pX []).symm.cast
    (s' := P ++ t) (t' := P ++ e :: e.flip :: t) (by simp) (by simp)).appendRight pDK
  simp only [X, K, Y, P, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append, TangleEnd.flip_flip] at z k m
  have h₂ := (z.trans (k.trans m)).cast (s' := P ++ t) (t' := P ++ t) (by simp [P]) (by simp [P])
  -- assembling
  have pWP : IsPath (P ++ s) (W.map (Slice.whisker · P [])) (P ++ t) := by
    simpa using hW.whisker P []
  have a₁ := h₁.appendLeft pWP
  have a₂ := (h₂.appendLeft py').appendLeft (pWP.append (pT false))
  have pXD : IsPath (P ++ t) (X.map (Slice.whisker · P []) ++
      ((bundleSlices P [e, e.flip] d).map (Slice.whisker · [] t) ++ K)) (P ++ t) :=
    (show IsPath _ _ _ by simpa using pX.whisker P []).append pDK
  have a₃ := ((wordIsotopic_bundle_cancel hP ht (toPerm_shiftWord_zero hy'p) (v := ys) (by
    rw [hys, ofWord_shiftWord_zero (M + 1).le_succ, ofWord_shiftWord_zero (M + 1).le_succ,
      hy', map_inv, mul_inv_cancel])).appendRight pXD).appendLeft (pWP.append (pT false))
  rw [bundleSlices_shiftWord hP, bundleSlices_shiftWord hP] at a₃
  have a₄ := ((wordIsotopic_bundle_natural hP (toPerm_twistTop M false) hW).symm).appendRight pXD
  have a₅ := (((wordIsotopic_patternStep_bend hW e).whisker P []).cast (s' := P ++ s)
    (t' := P ++ e :: e.flip :: t) (by simp) (by simp) |>.appendRight pDK).appendLeft
      (isPath_bundleSlices hP (toPerm_twistTop M false) s)
  simp only [slideWord, X, K, P, List.map_cons, List.map_append,
    List.map_map, Function.comp_def, Slice.whisker, List.append_nil, List.nil_append,
    List.append_assoc, List.cons_append] at a₁ a₂ a₃ a₄ a₅ ⊢
  exact a₁.trans (a₂.trans (a₃.trans (a₄.trans a₅)))

/-- The pattern below the twist and the bent next pattern with nothing on it. -/
theorem wordIsotopic_slide_nil (hW : IsPath s W t) (ht : 1 ≤ t.length) (hL : L.length = M)
    (e : TangleEnd κ) :
    WordIsotopic (L ++ [e.flip] ++ s) (L ++ [e.flip] ++ t)
      (W.map (Slice.whisker · (L ++ [e.flip]) []))
      (bundleSlices (L ++ [e.flip]) s (twistTop M false) ++
        slideWord (M := M) L e s t W []) := by
  have := wordIsotopic_commutator_slide hW ht hL e (y := []) (d := []) (c := [])
    (by rw [BraidGroup.ofWord_nil, map_one])
    (by rw [BraidGroup.ofWord_nil, BraidGroup.ofWord_nil, doublingExcess,
      BraidGroup.doubleLast_one, map_one, inv_one, mul_one])
    (by rw [BraidGroup.ofWord_nil, BraidGroup.ofWord_nil, map_one, commutatorElement_one_left])
  simpa [bundleSlices, bundleWord, cableWord, braidSlices] using this

/-! ### From the excess to the commutator -/

/-- The commutator with the full twist is pure. -/
theorem toPerm_commutator {y : BraidGroup (M + 1)} (hy : toPerm y = 1) :
    toPerm ⁅inclusion (M + 1).le_succ y, natGen (M + 2) M ^ 2⁆ = 1 := by
  rw [map_commutatorElement,
    MonoidHom.mem_ker.1 (BraidGroup.inclusion_mem_pure _ (MonoidHom.mem_ker.2 hy)),
    commutatorElement_one_left]

/-- A commutator with the twist is absorbed when the excess is absorbed over the next level. -/
theorem commutator_mem_absorbedBraids {y : BraidGroup (M + 1)} (hy : toPerm y = 1)
    (h : doublingExcess M y ∈ absorbedBraids n D E (j + 1) (M + 1)) :
    ⁅inclusion (M + 1).le_succ y, natGen (M + 2) M ^ 2⁆ ∈ absorbedBraids n D E j (M + 1) := by
  refine ⟨toPerm_commutator hy, fun s t W hW P hP hD c hc => ?_⟩
  obtain ⟨L, p, rfl⟩ := (List.eq_nil_or_concat' P).resolve_left (by rintro rfl; simp at hP)
  have hL : L.length = M := by simpa using hP
  obtain ⟨e, rfl⟩ : ∃ e : TangleEnd κ, p = e.flip := ⟨p.flip, p.flip_flip.symm⟩
  obtain ⟨y, rfl⟩ := BraidGroup.ofWord_surjective y
  obtain ⟨d, hd⟩ := BraidGroup.ofWord_surjective (doublingExcess M (ofWord y))
  have pK : IsPath (Coupon := NoCoupon κ) (L ++ [e.flip] ++ e :: e.flip :: t)
      [⟨L, .cap e.flip, e.flip :: t⟩] (L ++ [e.flip] ++ t) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pc : IsPath (Coupon := NoCoupon κ) (L ++ [e.flip] ++ s)
      ((cupsWord (dualEnds t)).map (Slice.whisker · (L ++ [e.flip] ++ s) []))
      (L ++ [e.flip] ++ (s ++ dualEnds t) ++ t) := by
    simpa using (isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds t)).whisker
      (L ++ [e.flip] ++ s) []
  have g := ((((h.2 _ _ _ (hW.succ e (hD _ (by simp))) _ hP hD d hd).whisker [] t).cast
    (s' := L ++ [e.flip] ++ (s ++ dualEnds t) ++ t) (t' := L ++ [e.flip] ++ e :: e.flip :: t)
    (by simp) (by simp)).appendRight pK).appendLeft pc |>.appendLeft
      (isPath_bundleSlices hP (toPerm_twistTop M false) s)
  have A := (wordIsotopic_commutator_slide hW.isPath hW.one_le_top hL e hy hd hc).boxEquivalent
    (n := n) (D := D) (E := E)
  have A₀ := (wordIsotopic_slide_nil hW.isPath hW.one_le_top hL e).boxEquivalent
    (n := n) (D := D) (E := E)
  simp only [slideWord, bundleSlices, bundleWord, cableWord, braidSlices, List.map_nil,
    List.map_append, List.map_map, Function.comp_def, Slice.whisker, List.append_nil,
    List.nil_append, List.append_assoc, List.cons_append] at g A A₀
  simp only [AbsorbedWord, bundleSlices, bundleWord,
    Slice.whisker, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  exact A.trans (g.trans A₀.symm)

/-! ### From the commutator to the braid -/

omit [Inhabited κ] in
/-- A bundle bent up below a word on its other strands and down again above it is straightened. -/
theorem wordIsotopic_unbend {A B : List (TangleEnd κ)} {V : Word κ}
    (hV : IsPath (A ++ dualEnds t) V B) :
    WordIsotopic (A ++ dualEnds t) B
      (((cupsWord (dualEnds t)).map (Slice.whisker · A []) ++
        V.map (Slice.whisker · [] t)).map (Slice.whisker · [] (dualEnds t)) ++
          (capsWord t).map (Slice.whisker · B [])) V := by
  have pc : IsPath (Coupon := NoCoupon κ) (A ++ dualEnds t)
      ((cupsWord (dualEnds t)).map (Slice.whisker · A (dualEnds t)))
      (A ++ (dualEnds t ++ (t ++ dualEnds t))) := by
    simpa using (isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds t)).whisker A (dualEnds t)
  have h₁ := ((wordIsotopic_comm hV (isPath_capsWord (Coupon := NoCoupon κ) t) []).cast
    (s' := A ++ (dualEnds t ++ (t ++ dualEnds t))) (t' := B) (by simp) (by simp)).appendLeft pc
  have h₂ := (((wordIsotopic_cups_caps_right (Coupon := NoCoupon κ) (dualEnds t)).whisker A []
    ).cast (s' := A ++ dualEnds t) (t' := A ++ dualEnds t) (by simp) (by simp)).appendRight hV
  simp only [List.map_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc, List.map_id', dualEnds_dualEnds]
    at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- An absorbed commutator leaves of its excess nothing under the maximum on the next pattern. -/
theorem boxEquivalent_excess_cap (hW : IsPattern D E j s t W) (hL : L.length = M)
    (hLD : ∀ a ∈ L, a ∈ D) (e : TangleEnd κ) (he : e.flip ∈ D) {y : BraidGroup (M + 1)}
    (hy : toPerm y = 1)
    (hc : ⁅inclusion (M + 1).le_succ y, natGen (M + 2) M ^ 2⁆ ∈ absorbedBraids n D E j (M + 1))
    {d : BraidWord (M + 1 + 1)} (hd : ofWord d = doublingExcess M y) :
    BoxEquivalent n D E (L ++ [e.flip] ++ (s ++ dualEnds t)) (L ++ [e.flip])
      ((patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) []) ++
        (bundleSlices (L ++ [e.flip]) [e, e.flip] d ++ [⟨L, .cap e.flip, [e.flip]⟩]))
      ((patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) []) ++
        [⟨L, .cap e.flip, [e.flip]⟩]) := by
  set P := L ++ [e.flip] with hPdef
  have hP : P.length = M + 1 := by simp [P, hL]
  have hPD : ∀ a ∈ P, a ∈ D := List.forall_mem_append.2 ⟨hLD, by simpa using he⟩
  obtain ⟨y, rfl⟩ := BraidGroup.ofWord_surjective y
  obtain ⟨c, hc'⟩ := BraidGroup.ofWord_surjective
    ⁅inclusion (M + 1).le_succ (ofWord y), natGen (M + 2) M ^ 2⁆
  have ht := hW.one_le_top
  have pT := isPath_bundleSlices hP (toPerm_twistTop M true) s
  have A := (wordIsotopic_commutator_slide hW.isPath ht hL e hy hd hc').boxEquivalent
    (n := n) (D := D) (E := E)
  have A₀ := (wordIsotopic_slide_nil hW.isPath ht hL e).boxEquivalent (n := n) (D := D) (E := E)
  have g := ((A.symm.trans (hc.2 _ _ _ hW _ hP hPD c hc')).trans A₀).appendLeft pT
  -- the twist cancels, and the bundle is bent down
  have pK : IsPath (Coupon := NoCoupon κ) (P ++ [e, e.flip])
      [⟨L, .cap e.flip, [e.flip]⟩] P := by
    simp [P, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pV : ∀ d : BraidWord (M + 1 + 1), toPerm (ofWord d) = 1 → IsPath (P ++ s ++ dualEnds t)
      ((patternStep t e W).map (Slice.whisker · P []) ++
        (bundleSlices P [e, e.flip] d ++ [⟨L, .cap e.flip, [e.flip]⟩])) P := fun d hd' => by
    refine IsPath.append (t := P ++ [e, e.flip]) ?_ ((isPath_bundleSlices hP hd' _).append pK)
    simpa using (hW.succ e he).isPath.whisker P []
  have hd' : toPerm (ofWord d) = 1 := by rw [hd]; exact toPerm_doublingExcess hy
  have ps : ∀ d : BraidWord (M + 1 + 1), toPerm (ofWord d) = 1 →
      IsPath (P ++ s) (slideWord L e s t W d) (P ++ t) := fun d hd' => by
    have h := (pV d hd').whisker [] t
    have h' : IsPath (Coupon := NoCoupon κ) (P ++ s)
        ((cupsWord (dualEnds t)).map (Slice.whisker · (P ++ s) []))
        (P ++ s ++ dualEnds t ++ t) := by
      simpa using (isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds t)).whisker (P ++ s) []
    have h'' := h'.append (show IsPath _ _ (P ++ t) by simpa using h)
    simpa [slideWord, P, Function.comp_def, Slice.whisker] using h''
  have hone : toPerm (ofWord ([] : BraidWord (M + 1 + 1))) = 1 := by
    rw [BraidGroup.ofWord_nil, map_one]
  have cancel := fun d (hd : toPerm (ofWord d) = 1) => ((wordIsotopic_bundle_cancel hP
    hW.one_le_bottom (v := twistTop M false) (toPerm_twistTop M true) (by
      rw [(ofWord_twistTop M).1, (ofWord_twistTop M).2, inv_mul_cancel])).appendRight
        (ps d hd)).boxEquivalent (n := n) (D := D) (E := E)
  simp only [P, List.append_assoc, List.nil_append] at cancel g
  have pk : IsPath (Coupon := NoCoupon κ) (P ++ t ++ dualEnds t)
      ((capsWord t).map (Slice.whisker · P [])) P := by
    simpa using (isPath_capsWord (Coupon := NoCoupon κ) t).whisker P []
  have b := ((((cancel d hd').symm.trans (g.trans (cancel [] hone))).whisker [] (dualEnds t)).cast
    (s' := P ++ s ++ dualEnds t) (t' := P ++ t ++ dualEnds t) (by simp [P])
    (by simp [P])).appendRight pk
  have u := fun d hd' => (wordIsotopic_unbend (pV d hd')).boxEquivalent (n := n) (D := D) (E := E)
  have u₁ := u d hd'
  have u₀ := u [] hone
  simp only [slideWord, bundleSlices, bundleWord, cableWord, braidSlices, P, List.map_cons,
    List.map_nil, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append] at b u₁ u₀ ⊢
  exact u₁.symm.trans (b.trans u₀)

open BraidGroup in
/-- A word away from the strand at the last but one place keeps its letters, that strand bundled. -/
theorem cableWord_shiftWord_castSucc {c : ℕ} (p : Fin (M + 1)) (w : BraidWord (M + 1)) :
    cableWord (show M + 1 + c + 1 = M + 1 + 1 + c by omega) p.castSucc
        (shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) w) =
      shiftWord 0 (show 0 + (M + c) ≤ M + 1 + c by omega)
        (cableWord (show M + c + 1 = M + 1 + c by omega) p w) ∧
    toPerm (ofWord (shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) w)) p.castSucc =
      (toPerm (ofWord w) p).castSucc := by
  induction w with
  | nil =>
    simp only [shiftWord, List.map_nil, cableWord, BraidGroup.ofWord_nil, map_one]
    exact ⟨trivial, rfl⟩
  | cons l w ih =>
    obtain ⟨i, o⟩ := l
    obtain ⟨ih₁, ih₂⟩ := ih
    simp only [shiftWord] at ih₁ ih₂ ⊢
    rw [List.map_cons, cableWord, cableWord, List.map_append, ih₁, ih₂]
    refine ⟨congrArg (· ++ _) ?_, ?_⟩
    · have := i.isLt
      unfold cableLetter
      simp only [Fin.val_castSucc, Nat.zero_add]
      split_ifs <;> simp [blockWord, List.ofFn_eq_map, Function.comp_def]
    · rw [← List.singleton_append, BraidGroup.ofWord_append, map_mul, Equiv.Perm.mul_apply,
        ih₂,
        ← List.singleton_append (x := (i, o)), BraidGroup.ofWord_append, map_mul,
        Equiv.Perm.mul_apply, toPerm_ofWord_letter, toPerm_ofWord_letter]
      refine Fin.ext ?_
      simp only [val_swap, Fin.val_castSucc, Nat.zero_add]

/-- The conjugate of the last generator on a bundle. -/
theorem bundleSlices_conj (hL : L.length = M) (p : TangleEnd κ) (t : List (TangleEnd κ))
    {z : BraidWord (M + 1)} (hz : toPerm (ofWord z) = 1) :
    bundleSlices (L ++ [p]) t ((⟨M, by omega⟩, true) ::
        (shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) z ++ [(⟨M, by omega⟩, false)])) =
      (braidWord false [p] t).map (Slice.whisker · L []) ++
        ((bundleSlices L t z).map (Slice.whisker · [] [p]) ++
          (braidWord true t [p]).map (Slice.whisker · L [])) := by
  subst hL
  have hσ : toPerm (ofWord [((⟨L.length, by omega⟩ : Fin (L.length + 1 + 1 - 1)), false)])
      (Fin.last (L.length + 1)) = (Fin.last L.length).castSucc := by
    rw [toPerm_ofWord_letter]
    exact Equiv.swap_apply_right _ _
  obtain ⟨hc, hp⟩ := cableWord_shiftWord_castSucc (c := t.length) (Fin.last L.length) z
  rw [hz, Equiv.Perm.coe_one, id_eq] at hp
  obtain ⟨g₁, g₂⟩ := braidSlices_blockWord (Coupon := NoCoupon κ)
    (M := L.length + 1 + t.length) true p t L [] (by omega)
  obtain ⟨k₁, k₂⟩ := braidSlices_reverse_blockWord (Coupon := NoCoupon κ)
    (M := L.length + 1 + t.length) false p t L [] (by omega)
  simp only [List.append_nil] at g₁ g₂ k₁ k₂
  have hm := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := []) (t := L ++ t) (r := [p])
    (by simp) (show [].length + (L.length + t.length) ≤ L.length + 1 + t.length by
      rw [List.length_nil]; omega)
    (cableWord (show L.length + t.length + 1 = L.length + 1 + t.length by omega)
      (Fin.last L.length) z)
  have he := braidEnds_shiftWord (l := []) (t := L ++ t) (r := [p])
    (by simp) (show [].length + (L.length + t.length) ≤ L.length + 1 + t.length by
      rw [List.length_nil]; omega)
    (cableWord (show L.length + t.length + 1 = L.length + 1 + t.length by omega)
      (Fin.last L.length) z)
  simp only [List.length_nil, List.nil_append, List.append_assoc] at hm he
  have hb : braidEnds (L ++ t) (cableWord (show L.length + t.length + 1 = L.length + 1 + t.length
      by omega) (Fin.last L.length) z) = L ++ t := braidEnds_bundleWord rfl hz t
  simp only [bundleSlices, bundleWord, cableWord, cableWord_append, hσ, hp, hc,
    BraidGroup.ofWord_append, map_mul, Equiv.Perm.mul_apply, BraidGroup.ofWord_nil, map_one,
    Equiv.Perm.coe_one, id_eq, List.append_nil, cableLetter, Fin.val_last, Fin.val_castSucc,
    dite_true, add_eq_left, one_ne_zero, dite_false, List.append_assoc, List.singleton_append,
    braidSlices_append, braidEnds_append, k₁, k₂, hm, he, hb, g₂]

omit [Inhabited κ] in
/-- A strand bent down, carried under a pair of opposite ends and closed up with the one next to it
is one crossing of the pair. -/
theorem plainIsotopic_turn_crossing (e : TangleEnd κ) :
    PlainIsotopic (κ := κ) [e, e.flip] [e.flip, e]
      (⟨[e, e.flip], .cup e.flip, []⟩ ::
        ((braidWord true [e, e.flip] [e.flip]).map (Slice.whisker · [] [e]) ++
          [⟨[], .cap e.flip, [e.flip, e]⟩]))
      [⟨[], .crossing e e.flip false, []⟩] := by
  -- a crossing closed up at once is a maximum
  have hk : PlainIsotopic (κ := κ) [e, e.flip] []
      [⟨[], .crossing e e.flip true, []⟩, ⟨[], .cap e.flip, []⟩]
      [⟨[], .cap e, []⟩] := by
    have c := ((wordIsotopic_loop_curlWord (Coupon := NoCoupon κ) e true).plain.trans
      (PlainIsotopic.uncurl e !true)).whisker [] [e.flip] |>.append
        (PlainIsotopic.refl (t := []) (w := [⟨[], .cap e, []⟩])
          (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
    have d := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [e, e.flip]) (t := [])
      (w := [⟨[], .crossing e e.flip true, []⟩, ⟨[], .cap e.flip, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (isPath_capsWord [e]) []).appendLeft (u := [e, e.flip])
        (v := [⟨[e], .cup e.flip, [e.flip]⟩])
        (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).plain
    have z := ((wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) e.flip [e] []).appendRight
      (v := [⟨[], .crossing e e.flip true, []⟩, ⟨[], .cap e.flip, []⟩]) (u := [])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).plain
    simp only [capsWord, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.nil_append, List.cons_append, TangleEnd.flip_flip] at c d z
    exact (z.symm.trans d.symm).trans c
  -- the new minimum goes round the other crossing and straightens
  have h₁ := (PlainIsotopic.refl (s := [e, e.flip]) (t := [e, e.flip, e.flip, e])
    (w := [⟨[e, e.flip], .cup e.flip, []⟩, ⟨[e], .crossing e.flip e.flip true, [e]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).append
      ((hk.whisker [] [e.flip, e]).cast rfl rfl)
  have h₂ := ((wordIsotopic_cup_crossing (Coupon := NoCoupon κ) e.flip e.flip true).whisker [e]
    []).appendRight (v := [⟨[], .cap e, [e.flip, e]⟩]) (u := [e.flip, e])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [e, e.flip]) (t := [])
    (w := [⟨[], .cap e, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (s' := [e, e.flip]) (t' := [e.flip, e]) (v := [⟨[], .crossing e e.flip false, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.appendLeft
      (u := [e, e.flip]) (v := [⟨[e], .cup e.flip, [e.flip]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have h₄ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) e [] [e.flip]).appendRight
    (v := [⟨[], .crossing e e.flip false, []⟩]) (u := [e.flip, e])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip, Bool.not_true] at h₁ h₂ h₃ h₄
  simp only [braidWord, passRight, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append]
  exact h₁.trans (h₂.plain.trans (h₃.plain.trans h₄.plain))

/-- A word for a straight strand inserted before the last one. -/
def insertWord (M : ℕ) (z : BraidWord (M + 1)) : BraidWord (M + 1 + 1) :=
  (⟨M, by omega⟩, true) ::
    (shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) z ++ [(⟨M, by omega⟩, false)])

/-- The word gives the braid with the strand inserted. -/
theorem ofWord_insertWord (z : BraidWord (M + 1)) :
    ofWord (insertWord M z) = insertBeforeLast (M + 1) (ofWord z) := by
  rw [insertWord, BraidGroup.ofWord_cons, BraidGroup.ofWord_append, BraidGroup.ofWord_cons,
    BraidGroup.ofWord_nil, ofWord_shiftWord_zero (M + 1).le_succ, mul_one]
  simp [insertBeforeLast, BraidGroup.natGen_of_lt (show M < M + 1 + 1 - 1 by omega), mul_assoc]

/-- An inserted strand keeps a braid pure. -/
theorem toPerm_insertWord {z : BraidWord (M + 1)} (hz : toPerm (ofWord z) = 1) :
    toPerm (ofWord (insertWord M z)) = 1 := by
  rw [ofWord_insertWord, insertBeforeLast, MonoidHom.comp_apply]
  simp [MonoidHom.mem_ker.1 (BraidGroup.inclusion_mem_pure (M + 1).le_succ
    (MonoidHom.mem_ker.2 hz))]

/-- With the excess a conjugate of the braid inserted before the last strand, the braid inserted
there disappears under the maximum on the next pattern. -/
theorem boxEquivalent_insert_cap (hW : IsPattern D E j s t W) (hL : L.length = M)
    (hLD : ∀ a ∈ L, a ∈ D) (e : TangleEnd κ) (he : e.flip ∈ D) {a ww vw : BraidWord (M + 1)}
    (ha : toPerm (ofWord a) = 1)
    (hw : toPerm (ofWord ww) = 1) (hv : toPerm (ofWord vw) = 1)
    (hρ : doublingExcess M (ofWord a) = inclusion (M + 1).le_succ (ofWord ww) *
      insertBeforeLast (M + 1) (ofWord a) * (inclusion (M + 1).le_succ (ofWord ww))⁻¹)
    (hwv : (doubleLast M (ofWord ww))⁻¹ * inclusion (M + 1).le_succ (ofWord ww) =
      insertBeforeLast (M + 1) (ofWord vw))
    (hc : ⁅inclusion (M + 1).le_succ (ofWord a), natGen (M + 2) M ^ 2⁆ ∈
      absorbedBraids n D E j (M + 1)) :
    BoxEquivalent n D E (L ++ [e.flip] ++ (s ++ dualEnds t)) (L ++ [e.flip])
      ((patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) []) ++
        (bundleSlices (L ++ [e.flip]) [e, e.flip] (insertWord M (vw ++ a)) ++
          [⟨L, .cap e.flip, [e.flip]⟩]))
      ((patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) []) ++
        (bundleSlices (L ++ [e.flip]) [e, e.flip] (insertWord M vw) ++
          [⟨L, .cap e.flip, [e.flip]⟩])) := by
  obtain ⟨ww', hww'⟩ := BraidGroup.ofWord_surjective (ofWord ww)⁻¹
  have hw' : toPerm (ofWord ww') = 1 := by rw [hww', map_inv, hw, inv_one]
  have hP : (L ++ [e.flip]).length = M + 1 := by simp [hL]
  have hpr : 1 ≤ [e, e.flip].length := by simp
  set r := s ++ dualEnds t
  have hr1 : 1 ≤ r.length := (hW.succ e he).one_le_bottom
  set ws := shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) ww with hws
  set ws' := shiftWord 0 (show 0 + (M + 1) ≤ M + 1 + 1 by omega) ww' with hws'
  have hwsp : toPerm (ofWord ws) = 1 := toPerm_shiftWord_zero hw
  have hws'p : toPerm (ofWord ws') = 1 := toPerm_shiftWord_zero hw'
  have hsw : ofWord ws' * ofWord ws = 1 := by
    rw [hws, hws', ofWord_shiftWord_zero (M + 1).le_succ, ofWord_shiftWord_zero (M + 1).le_succ,
      hww', ← map_mul, inv_mul_cancel, map_one]
  have hmid : toPerm (ofWord (insertWord M a ++ ws')) = 1 := by
    rw [BraidGroup.ofWord_append, map_mul, toPerm_insertWord ha, hws'p, mul_one]
  set Q : Word κ := (patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) [])
  set K : Word κ := [⟨L, .cap e.flip, [e.flip]⟩]
  have pW := (hW.succ e he).isPath
  have pQ : IsPath (L ++ [e.flip] ++ r) Q (L ++ [e.flip] ++ [e, e.flip]) := by
    simpa [Q, r] using pW.whisker (L ++ [e.flip]) []
  have pK : IsPath (L ++ [e.flip] ++ [e, e.flip]) K (L ++ [e.flip]) := by
    simp [K, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pB := fun z (hz : toPerm (ofWord z) = 1) =>
    isPath_bundleSlices (w := z) hP hz [e, e.flip]
  -- the excess is taken apart, and its factor below slides under the pattern
  have b₀ := boxEquivalent_excess_cap (d := ws ++ (insertWord M a ++ ws')) hW hL hLD e he ha hc (by
    rw [BraidGroup.ofWord_append, BraidGroup.ofWord_append, hρ, ofWord_insertWord, hws, hws',
      ofWord_shiftWord_zero (M + 1).le_succ, ofWord_shiftWord_zero (M + 1).le_succ, hww', map_inv,
      mul_assoc])
  rw [bundleSlices_append ws (by rw [hmid]; rfl) (braidEnds_bundleWord hP hmid _),
    bundleSlices_append (insertWord M a) (by rw [hws'p]; rfl)
      (braidEnds_bundleWord hP hws'p _)] at b₀
  have n₁ := ((wordIsotopic_bundle_natural hP hws'p (t := r) (t' := [e, e.flip]) pW
    ).appendRight ((pB _ (toPerm_insertWord ha)).append ((pB _ hwsp).append pK))).boxEquivalent
      (n := n) (D := D) (E := E)
  have n₂ := ((wordIsotopic_bundle_natural hP hwsp (t := r) (t' := [e, e.flip]) pW
    ).appendRight pK).boxEquivalent (n := n) (D := D) (E := E)
  have c₁ := ((wordIsotopic_bundle_cancel hP hr1 hwsp hsw).appendRight (pQ.append
    ((pB _ (toPerm_insertWord ha)).append ((pB _ hwsp).append pK)))).boxEquivalent
      (n := n) (D := D) (E := E)
  simp only [Q, K, r, List.append_assoc, List.nil_append] at b₀ n₁ n₂ c₁
  have b₁ := c₁.symm.trans (((n₁.trans b₀).appendLeft
    (by simpa [r] using isPath_bundleSlices hP hwsp r)).trans n₂)
  -- the remaining conjugating braid is the double of `w` and a conjugate of `v`
  have hd : toPerm (ofWord (bundleWord 2 ww)) = 1 :=
    MonoidHom.mem_ker.1 (cableWord_mem_pure _ _ (MonoidHom.mem_ker.2 hw))
  have m := (wordIsotopic_bundle_mul hP hpr (u := ws) (v := bundleWord 2 ww)
    (w := insertWord M vw) hd (toPerm_insertWord hv) (by
      rw [hws, ofWord_shiftWord_zero (M + 1).le_succ, ofWord_insertWord, ← hwv,
        BraidGroup.doubleLast_ofWord, mul_inv_cancel_left])).appendRight pK
  have hcap : WordIsotopic (L ++ [e.flip] ++ [e, e.flip]) (L ++ [e.flip])
      (bundleSlices (L ++ [e.flip]) [e, e.flip] (bundleWord 2 ww) ++ K)
      (K ++ bundleSlices L [e.flip] ww) := by
    simpa [K, bundleSlices, bundleWord] using wordIsotopic_doubleLast_cap hL e.flip hw
  have pYw : IsPath (L ++ [e.flip]) (bundleSlices L [e.flip] ww') (L ++ [e.flip]) :=
    isPath_bundleSlices hL hw' _
  have m₁ : WordIsotopic (L ++ [e.flip] ++ [e, e.flip]) (L ++ [e.flip])
      (bundleSlices (L ++ [e.flip]) [e, e.flip] ws ++ (K ++ bundleSlices L [e.flip] ww'))
      (bundleSlices (L ++ [e.flip]) [e, e.flip] (insertWord M vw) ++ K) := by
    have h₁ := m.appendRight pYw
    have h₂ := (hcap.appendRight pYw).appendLeft (pB _ (toPerm_insertWord hv))
    have h₃ := ((wordIsotopic_bundle_cancel hL (t := [e.flip]) le_rfl hw (v := ww')
      (by rw [hww', inv_mul_cancel])).appendLeft pK).appendLeft (pB _ (toPerm_insertWord hv))
    simp only [List.append_assoc, List.append_nil] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)
  have b₂ := b₁.appendRight pYw
  have m₂ := (m₁.appendLeft (pQ.append (pB _ (toPerm_insertWord ha)))).boxEquivalent
    (n := n) (D := D) (E := E)
  have m₃ := (m₁.appendLeft pQ).boxEquivalent (n := n) (D := D) (E := E)
  have hvv : ofWord (insertWord M (vw ++ a)) = ofWord (insertWord M vw) *
      ofWord (insertWord M a) := by
    simp only [ofWord_insertWord, BraidGroup.ofWord_append, map_mul]
  have m₄ := (((wordIsotopic_bundle_mul hP hpr (toPerm_insertWord hv) (toPerm_insertWord ha)
    hvv).appendRight pK).appendLeft pQ).boxEquivalent (n := n) (D := D) (E := E)
  simp only [Q, K, r, List.append_assoc, List.cons_append, List.nil_append]
    at b₂ m₂ m₃ m₄ ⊢
  exact m₄.trans (m₂.symm.trans (b₂.trans m₃))

/-- A braid is absorbed over the next level when the commutator is and its excess is conjugate to
the braid. -/
theorem mem_absorbedBraids_succ {x w v : BraidGroup (M + 1)} (hx : toPerm x = 1)
    (hw : toPerm w = 1) (hv : toPerm v = 1)
    (hρ : doublingExcess M x⁻¹ = inclusion (M + 1).le_succ w * insertBeforeLast (M + 1) x⁻¹ *
      (inclusion (M + 1).le_succ w)⁻¹)
    (hwv : (doubleLast M w)⁻¹ * inclusion (M + 1).le_succ w = insertBeforeLast (M + 1) v)
    (h : ⁅inclusion (M + 1).le_succ x, natGen (M + 2) M ^ 2⁆ ∈ absorbedBraids n D E j (M + 1)) :
    x ∈ absorbedBraids n D E (j + 1) M := by
  have hcy : ⁅inclusion (M + 1).le_succ x⁻¹, natGen (M + 2) M ^ 2⁆ ∈
      absorbedBraids n D E j (M + 1) := by
    have := conj_mem_absorbedBraids (inv_mem h)
      (k := inclusion (M + 1).le_succ x⁻¹) (BraidGroup.toPerm_inclusion_last _ _)
    convert this using 1
    simp only [commutatorElement_def, map_inv]
    group
  suffices x⁻¹ ∈ absorbedBraids n D E (j + 1) M by simpa using inv_mem this
  have hxi : toPerm x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
  refine ⟨hxi, fun s' t' W' hW' L hL hLD a ha => ?_⟩
  cases hW' with
  | @succ _ s t W hW e he =>
  obtain ⟨ww, rfl⟩ := BraidGroup.ofWord_surjective w
  obtain ⟨vw, rfl⟩ := BraidGroup.ofWord_surjective v
  obtain ⟨vw', hvw'⟩ := BraidGroup.ofWord_surjective (ofWord vw)⁻¹
  have ha1 : toPerm (ofWord a) = 1 := by rw [ha, hxi]
  have hv' : toPerm (ofWord vw') = 1 := by rw [hvw', map_inv, hv, inv_one]
  have hva : toPerm (ofWord (vw ++ a)) = 1 := by
    rw [BraidGroup.ofWord_append, map_mul, hv, ha1, mul_one]
  have hpr : 1 ≤ [e, e.flip].length := by simp
  set r := s ++ dualEnds t
  have pW := (hW.succ e he).isPath
  rw [← ha] at hρ hcy
  have b₃ := boxEquivalent_insert_cap hW hL hLD e he ha1 hw hv hρ hwv hcy
  rw [insertWord, insertWord, bundleSlices_conj hL e.flip _ hva, bundleSlices_conj hL e.flip _ hv]
    at b₃
  -- the strand slides below the pattern and is bent to the other end
  set R : Word κ := (braidWord true [e, e.flip] [e.flip]).map (Slice.whisker · L []) ++
    [⟨L, .cap e.flip, [e.flip]⟩]
  set X : BraidWord (M + 1) → (Word κ) := fun z =>
    (patternStep t e W).map (Slice.whisker · L []) ++ bundleSlices L [e, e.flip] z
  have pX : ∀ z, toPerm (ofWord z) = 1 → IsPath (L ++ r) (X z) (L ++ [e, e.flip]) := fun z hz =>
    (show IsPath _ _ _ by simpa [r] using pW.whisker L []).append (isPath_bundleSlices hL hz _)
  have pR : IsPath (L ++ ([e, e.flip] ++ [e.flip])) R (L ++ [e.flip]) := by
    refine IsPath.append (t := L ++ ([e.flip] ++ [e, e.flip])) ?_ ?_
    · simpa using
        (isPath_braidWord (Coupon := NoCoupon κ) true [e, e.flip] [e.flip]).whisker L []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have under : ∀ z, toPerm (ofWord z) = 1 →
      BoxEquivalent n D E (L ++ (r ++ [e.flip])) (L ++ [e.flip])
      ((X z).map (Slice.whisker · [] [e.flip]) ++ R)
      ((braidWord true r [e.flip]).map (Slice.whisker · L []) ++
        ((patternStep t e W).map (Slice.whisker · (L ++ [e.flip]) []) ++
          ((braidWord false [e.flip] [e, e.flip]).map (Slice.whisker · L []) ++
            ((bundleSlices L [e, e.flip] z).map (Slice.whisker · [] [e.flip]) ++ R)))) := by
    intro z hz
    have pz : IsPath (L ++ ([e, e.flip] ++ [e.flip]))
        ((bundleSlices L [e, e.flip] z).map (Slice.whisker · [] [e.flip]) ++ R) (L ++ [e.flip]) :=
      IsPath.append (by simpa using (isPath_bundleSlices hL hz [e, e.flip]).whisker [] [e.flip]) pR
    have k₁ := ((((wordIsotopic_braidWord_natural_right (Coupon := NoCoupon κ) false [e.flip]
      pW).whisker L []).cast (s' := L ++ ([e.flip] ++ r)) (t' := L ++ ([e, e.flip] ++ [e.flip]))
      (by simp [r]) (by simp)).appendRight pz).appendLeft (u := L ++ (r ++ [e.flip]))
        (v := (braidWord true r [e.flip]).map (Slice.whisker · L []))
        (by simpa using (isPath_braidWord (Coupon := NoCoupon κ) true r [e.flip]).whisker L [])
    have k₂ := (((wordIsotopic_braidWord_back (Coupon := NoCoupon κ) true r [e.flip]).whisker L
      []).cast (s' := L ++ (r ++ [e.flip])) (t' := L ++ (r ++ [e.flip])) (by simp)
      (by simp)).appendRight (IsPath.append (by simpa [r] using pW.whisker L [e.flip]) pz)
    simp only [X, r, Bool.not_true, List.map_nil, List.map_append, List.map_map,
      Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
      List.cons_append] at k₁ k₂ ⊢
    exact (k₁.trans k₂).symm.boxEquivalent
  have b₄ := b₃.appendLeft (u := L ++ (r ++ [e.flip]))
    (v := (braidWord true r [e.flip]).map (Slice.whisker · L []))
    (by simpa [r] using
      (isPath_braidWord (Coupon := NoCoupon κ) true r [e.flip]).whisker L [])
  have u₁ := under _ hva
  have u₂ := under _ hv
  simp only [X, R, r, List.map_append, List.map_map, Function.comp_def, Slice.whisker,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append] at b₄ u₁ u₂
  have b₅ := ((((u₁.trans b₄).trans u₂.symm).whisker [] [e]).appendLeft (u := L ++ r)
    (v := [⟨L ++ r, .cup e.flip, []⟩])
    (by simp [r, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]))
  have turn : ∀ z, toPerm (ofWord z) = 1 → PlainIsotopic (L ++ r) (L ++ [e.flip, e])
      ([⟨L ++ r, .cup e.flip, []⟩] ++
        ((X z).map (Slice.whisker · [] [e.flip]) ++ R).map (Slice.whisker · [] [e]))
      (X z ++ [⟨L, .crossing e e.flip false, []⟩]) := by
    intro z hz
    have k₁ := ((wordIsotopic_comm (pX z hz) (show IsPath (Coupon := NoCoupon κ) []
      [⟨[], .cup e.flip, []⟩] [e.flip, e] by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.cast
      (s' := L ++ r) (t' := L ++ ([e, e.flip] ++ [e.flip] ++ [e])) (by simp)
      (by simp)).appendRight (u := L ++ [e.flip, e]) (v := R.map (Slice.whisker · [] [e]))
        (by simpa using pR.whisker [] [e])
    have k₂ := ((PlainIsotopic.refl (pX z hz)).append
      (((plainIsotopic_turn_crossing e).whisker L []).cast
        (s' := L ++ [e, e.flip]) (t' := L ++ [e.flip, e]) (by simp) (by simp)))
    simp only [R, List.map_cons, List.map_nil, List.map_append, List.map_map, Function.comp_def,
      Slice.whisker, List.append_nil, List.nil_append, List.append_assoc, List.cons_append,
      List.map_id'] at k₁ k₂ ⊢
    exact k₁.plain.trans k₂
  have pC : IsPath (Coupon := NoCoupon κ) (L ++ [e.flip, e])
      [⟨L, .crossing e.flip e true, []⟩] (L ++ [e, e.flip]) := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have back : ∀ z, toPerm (ofWord z) = 1 → BoxEquivalent n D E (L ++ r) (L ++ [e, e.flip])
      ([⟨L ++ r, .cup e.flip, []⟩] ++
        ((X z).map (Slice.whisker · [] [e.flip]) ++ R).map (Slice.whisker · [] [e]) ++
          [⟨L, .crossing e.flip e true, []⟩])
      (X z) := by
    intro z hz
    have k₁ := ((WordIsotopic.of_move (s := [e, e.flip]) (t := [e, e.flip])
      (Or.inl (Move.crossingPair (Coupon := NoCoupon κ) e e.flip false))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker L []
      ).cast (s' := L ++ [e, e.flip]) (t' := L ++ [e, e.flip]) (by simp) (by simp) |>.appendLeft
        (pX z hz)
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, Bool.not_false] at k₁
    have k₂ := (turn z hz).boxEquivalent (n := n) (D := D) (E := E) |>.appendRight pC
    rw [List.append_assoc (X z)] at k₂
    exact k₂.trans k₁.boxEquivalent
  have e₁ := back _ hva
  have e₂ := back _ hv
  have b₆ := (b₅.cast rfl (t' := L ++ [e.flip, e]) (by simp)).appendRight pC
  simp only [X, R, r, List.map_cons, List.map_nil, List.map_append, List.map_map,
    Function.comp_def, Slice.whisker, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append] at e₁ e₂ b₆
  -- the braid `v` cancels
  have pL : IsPath (L ++ r) ((patternStep t e W).map (Slice.whisker · L []))
      (L ++ [e, e.flip]) := by simpa [r] using pW.whisker L []
  have q₁ := ((wordIsotopic_bundle_mul hL hpr hv ha1 (BraidGroup.ofWord_append vw a)).appendLeft
    pL).appendRight (isPath_bundleSlices hL hv' [e, e.flip]) |>.boxEquivalent
      (n := n) (D := D) (E := E)
  have can := wordIsotopic_bundle_cancel hL hpr hv (v := vw') (by rw [hvw', inv_mul_cancel])
  have q₂ := (can.appendLeft (pL.append (isPath_bundleSlices hL ha1 _))).boxEquivalent
    (n := n) (D := D) (E := E)
  have q₃ := (can.appendLeft pL).boxEquivalent (n := n) (D := D) (E := E)
  have q₀ :=
    (e₁.symm.trans (b₆.trans e₂)).appendRight (isPath_bundleSlices hL hv' [e, e.flip])
  simp only [AbsorbedWord, r, Slice.whisker, List.append_nil, List.append_assoc]
    at q₀ q₁ q₂ q₃ ⊢
  exact q₂.symm.trans (q₁.symm.trans (q₀.trans q₃))

end Canon.SlicedTangle
