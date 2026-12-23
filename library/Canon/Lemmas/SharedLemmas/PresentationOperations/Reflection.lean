/-
Closed strings, full turns and the reflection of boxes of a presented planar algebra.
-/
import Canon.Lemmas.SharedLemmas.PresentationOperations.Calculus
import Canon.Lemmas.GJS.Zigzag

/-!
# Closed strings, full turns and the reflection

This file proves the remaining relations of boxes: a closed string is the factor `δ`, a box that
makes a full turn is unchanged, and the reflection in a vertical line is an involution that respects
cups, caps and insertions.

## Main results

* `PresentedBoxes.cap_cup_self`: a closed string.
* `PresentedBoxes.contractWith_turn`: a full turn.
* `PresentedBoxes.adjoint_adjoint`, `PresentedBoxes.adjoint_insertBox`: the laws of the reflection.
-/

noncomputable section

namespace SharedLemmas.PresentedBoxes

open PlanarAlgebraB PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl} {s : Bool}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

section

variable (h : Std Φ δ) {p m n : ℕ} {x y : Boxes Φ s}

include h

/-- A closed loop next to a list of slices. -/
theorem boxOf_loop {w : List (Slice L)} (hw : Valid s m w 0) (hp : p ≤ m) :
    boxOf Φ s (Slice.cap p :: Slice.cup p :: w) = (δ : ℂ) • boxOf Φ s w := by
  refine (Submodule.Quotient.eq _).2 (mem_negligible fun c => ?_)
  have hw' := valid_cap_cons (valid_cup_cons hw hp) hp
  rw [mul_sub, mul_smul_comm, map_sub, map_smul, sub_eq_zero, ← WordCalc.wd_append,
    ← WordCalc.wd_append, smul_eq_mul]
  by_cases hc : Valid s 0 c m
  · have := closedValue_loop h (i := p) (u := c) (w := w)
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hc.append hw')
      (hc.append hw)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
  · have key : ∀ {v : List (Slice L)}, Valid s m v 0 → ¬ Valid s 0 (c ++ v) 0 := by
      intro v hv h0
      obtain ⟨n, h1, h2⟩ := h0.of_append
      exact hc (eq_of_valid h2 hv ▸ h1)
    rw [closedValue_of_not_valid (key hw), closedValue_of_not_valid (key hw'), mul_zero]

/-- A closed string is the factor `δ`. -/
theorem cap_cup_self (hy : y ∈ gr Φ s m) (hp : p ≤ m) : cap Φ s p (cup Φ s p y) = (δ : ℂ) • y :=
  eqOn_gr (f := cap Φ s p ∘ₗ cup Φ s p) (g := (δ : ℂ) • LinearMap.id) (fun w hw => by
    rw [LinearMap.comp_apply, cup_boxOf, cap_boxOf, LinearMap.smul_apply, LinearMap.id_apply,
      boxOf_loop h hw hp]) hy

/-- A full turn of a list of slices without points below. -/
theorem boxOf_turn {w : List (Slice L)} (hw : Valid s n w 0) :
    boxOf Φ s ((nestCaps n).map (Slice.shift n) ++ (w.map (Slice.shift n) ++ nestCups n)) =
      boxOf Φ s w := by
  have hi := (IsotopicB.turn_eq hw).symm
  have e : halfTurnWord 0 n (halfTurnWord n 0 w) =
      (nestCaps n).map (Slice.shift n) ++ (w.map (Slice.shift n) ++ nestCups n) := by
    rw [halfTurnWord_zero, halfTurnWord, map_shift_zero, map_shift_zero]
    simp [nestCups]
  rw [e] at hi
  exact (boxOf_isotopic h hw hi).symm

/-- A box that makes a full turn is unchanged. -/
theorem contractWith_turn (hn : Even n) (hx : x ∈ gr Φ s n) :
    PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) n n
      (insertBox n x (PlanarEmbedding.nestWith (W := Boxes Φ) (fun {s} => cup Φ s)
        (fun s => boxOf Φ s []) s n)) = x := by
  rw [nestWith_eq_boxOf]
  refine eqOn_gr (f := PlanarEmbedding.contractWith (W := Boxes Φ) (fun {s} => cap Φ s) n n ∘ₗ
    (insertBox n).flip (boxOf Φ s (nestCups n))) (g := LinearMap.id) (fun w hw => ?_) hx
  rw [LinearMap.comp_apply, LinearMap.flip_apply,
    insertBox_boxOf' h (PlanarEmbedding.shade_even s hn).symm hw
      ((valid_nestCups s 0 n).cast (Nat.zero_add _) rfl) (Nat.le_add_left n n),
    contractWith_boxOf, boxOf_turn h hw, LinearMap.id_apply]

/-! ### The reflection -/

/-- The reflection keeps the number of points. -/
theorem adjoint_mem_gr (hy : y ∈ gr Φ s m) : adjoint h y ∈ gr Φ s m :=
  map_mem_gr (f := adjoint h) (fun w hw => by
    rw [adjoint_boxOf h hw]; exact boxOf_mem_gr (valid_halfTurn hw.star)) hy

/-- The empty diagram is its own reflection. -/
theorem adjoint_unit (s : Bool) : adjoint h (boxOf Φ s []) = boxOf Φ s [] :=
  (adjoint_boxOf h (show Valid s 0 [] 0 from rfl)).trans rfl

/-- Reflecting a list of slices twice changes nothing. -/
theorem adjoint_adjoint_boxOf {w : List (Slice L)} (hw : Valid s m w 0) :
    adjoint h (adjoint h (boxOf Φ s w)) = boxOf Φ s w := by
  rw [adjoint_boxOf h hw, adjoint_boxOf h (valid_halfTurn hw.star)]
  have hi := (isotopic_zigzag_right hw le_rfl).symm
  have e : capsN m m ++ w.map (Slice.shift (2 * m)) ++ cupsN 0 m =
      halfTurnWord 0 m (starWord (halfTurnWord 0 m (starWord w))) := by
    have e1 : (capsN m m : List (Slice L)) = (nestCaps m).map (Slice.shift m) := by
      rw [← capsN_zero, map_shift_capsN, Nat.add_zero]
    rw [halfTurnWord_zero, halfTurnWord_zero, starWord_append, starWord_nestCups,
      PlanarAlgebraB.starWord_map_shift, starWord_involutive, List.map_append, map_shift_map_shift,
      cupsN_zero, e1, Nat.two_mul]
  rw [e] at hi
  exact (boxOf_isotopic h hw hi).symm

/-- The reflection is an involution. -/
theorem adjoint_adjoint (x : Boxes Φ s) : adjoint h (adjoint h x) = x := by
  obtain ⟨σ, hσ⟩ := exists_section Φ s
  obtain ⟨h1, h2⟩ := hσ x
  have := eqOn_uppers (f := (adjoint h ∘ₛₗ adjoint h : Boxes Φ s →ₗ[ℂ] Boxes Φ s) ∘ₗ
    (Negligible Φ s).mkQ) (g := (Negligible Φ s).mkQ)
    (fun m w hw => adjoint_adjoint_boxOf h hw) h1
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, h2] at this
  exact this

/-- The reflection of a box below a list of slices. -/
theorem adjoint_boxOf_append {g g' w : List (Slice L)} (hw : Valid s m w 0) (hg : Valid s n g m)
    (hi : IsotopicB s n m (halfTurnWord m n (starWord g)) g') :
    adjoint h (boxOf Φ s (g ++ w)) = boxOf Φ s (g' ++ halfTurnWord 0 m (starWord w)) := by
  have h1 := IsotopicB.halfTurnWord_append hw.star hg.star
  rw [← (hw.star.append hg.star).shade_eq s] at h1
  have h2 := h1.trans (hi.append_right (valid_halfTurn hw.star))
  rw [adjoint_boxOf h (hg.append hw), starWord_append]
  exact boxOf_isotopic h (valid_halfTurn (hw.star.append hg.star)) h2

omit h [∀ k, InvolutiveStar (L k)] in
/-- A cap turned half-way with strings on both sides. -/
theorem halfTurnWord_capAt (s : Bool) (p q : ℕ) : IsotopicB (L := L) s (p + q + 2) (p + q)
    (halfTurnWord (p + q) (p + q + 2) [Slice.cap p]) [Slice.cup q] := by
  have hi := halfTurnWord_shift (L := L) (s := shade s q) (a := 0) (b := 2) (t := [Slice.cap 0])
    (t' := [Slice.cup 0]) ⟨le_rfl, rfl⟩ (IsotopicB.halfTurnWord_cap _) p q
  have es : shade (shade s q) (2 + q) = s := by
    rw [Nat.add_comm]
    exact (Bool.not_not _).trans (shade_shade s q)
  rw [es, show 2 + q + p = p + q + 2 by omega, show 0 + q + p = p + q by omega] at hi
  exact hi

omit h [∀ k, InvolutiveStar (L k)] in
/-- A cup turned half-way with strings on both sides. -/
theorem halfTurnWord_cupAt (s : Bool) (p q : ℕ) : IsotopicB (L := L) s (p + q) (p + q + 2)
    (halfTurnWord (p + q + 2) (p + q) [Slice.cup p]) [Slice.cap q] := by
  have hi := halfTurnWord_shift (L := L) (s := shade s q) (a := 2) (b := 0) (t := [Slice.cup 0])
    (t' := [Slice.cap 0]) ⟨le_rfl, rfl⟩ (IsotopicB.halfTurnWord_cup _) p q
  rw [Nat.zero_add, shade_shade, show 2 + q + p = p + q + 2 by omega,
    show q + p = p + q by omega] at hi
  exact hi

/-- The reflection of a cup. -/
theorem adjoint_cup (hy : y ∈ gr Φ s m) (hp : p ≤ m) :
    adjoint h (cup Φ s p y) = cup Φ s (m - p) (adjoint h y) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  refine eqOn_gr (f := (adjoint h).comp (cup Φ s p)) (g := (cup Φ s q).comp (adjoint h))
    (fun w hw => ?_) hy
  rw [LinearMap.comp_apply, cup_boxOf, LinearMap.comp_apply, adjoint_boxOf h hw, cup_boxOf]
  exact adjoint_boxOf_append h (n := p + q + 2) (g := [Slice.cup p]) (g' := [Slice.cup q]) hw
    ⟨Nat.add_le_add_right (Nat.le_add_right p q) 2, rfl⟩ (halfTurnWord_capAt s p q)

/-- The reflection of a cap. -/
theorem adjoint_cap (hy : y ∈ gr Φ s (m + 2)) (hp : p ≤ m) :
    adjoint h (cap Φ s p y) = cap Φ s (m - p) (adjoint h y) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  refine eqOn_gr (f := (adjoint h).comp (cap Φ s p)) (g := (cap Φ s q).comp (adjoint h))
    (fun w hw => ?_) hy
  rw [LinearMap.comp_apply, cap_boxOf, LinearMap.comp_apply, adjoint_boxOf h hw, cap_boxOf]
  exact adjoint_boxOf_append h (n := p + q) (g := [Slice.cap p]) (g' := [Slice.cap q]) hw
    ⟨Nat.le_add_right p q, rfl⟩ (halfTurnWord_cupAt s p q)

/-- The reflection of an insertion. -/
theorem adjoint_insertBox {t : Bool} {j : ℕ} {x : Boxes Φ t} (ht : t = PlanarEmbedding.shade s p)
    (hx : x ∈ gr Φ t j) (hy : y ∈ gr Φ s m) (hp : p ≤ m) :
    adjoint h (insertBox p x y) = insertBox (m - p) (adjoint h x) (adjoint h y) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]
  -- both sides are semilinear in each box
  have key : ∀ u v : List (Slice L), Valid t j u 0 → Valid s (p + q) v 0 →
      adjoint h (insertBox p (boxOf Φ t u) (boxOf Φ s v)) =
        insertBox q (adjoint h (boxOf Φ t u)) (adjoint h (boxOf Φ s v)) := by
    intro u v hu hv
    have hs : s = PlanarEmbedding.shade s (p + q) := by
      rw [← shade_eq]
      exact hv.star.shade_eq s
    have ht' : t = PlanarEmbedding.shade s q := by
      have h1 := shade_shade (PlanarEmbedding.shade s p) q
      rw [shade_eq, shade_eq, ← PlanarEmbedding.shade_add s p q, ← hs] at h1
      exact ht.trans h1.symm
    rw [insertBox_boxOf' h ht hu hv hp, adjoint_boxOf h hu, adjoint_boxOf h hv,
      insertBox_boxOf' h ht' (valid_halfTurn hu.star) (valid_halfTurn hv.star)
        (Nat.le_add_left q p)]
    have hu' := (show Valid (shade s p) j u 0 by rw [shade_eq, ← ht]; exact hu).shift q
    have hi := halfTurnWord_shift hu.star (IsotopicB.refl _ _ _ _) p q
    have es : shade t (j + q) = s := by
      rw [shade_eq, PlanarEmbedding.shade_add, ← shade_eq t j, ← hu.star.shade_eq t, ← shade_eq]
      show shade t q = s
      rw [ht', ← shade_eq, shade_shade]
    rw [es, show j + q + p = p + q + j by omega, show 0 + q + p = p + q by omega,
      ← PlanarAlgebraB.starWord_map_shift] at hi
    exact adjoint_boxOf_append h hv (hu'.cast (by omega) (by omega)) hi
  refine eqOn_gr (f := (adjoint h).comp ((insertBox p).flip y))
    (g := ((insertBox q).flip (adjoint h y)).comp (adjoint h)) (fun u hu => ?_) hx
  exact eqOn_gr (f := (adjoint h).comp (insertBox p (boxOf Φ t u)))
    (g := (insertBox q (adjoint h (boxOf Φ t u))).comp (adjoint h)) (fun v hv => key u v hu hv) hy

end

end SharedLemmas.PresentedBoxes

end
