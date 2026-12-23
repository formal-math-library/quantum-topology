/-
The Alexander gradings of the complex of a knot diagram are integers.
-/
import Canon.Lemmas.BorderedKnot.Euler.Knot
import Canon.Lemmas.BorderedKnot.Invariance.Closing
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis

/-!
# Integral Alexander gradings

The Alexander gradings of the local bimodules are half-integers.  Twice the grading of a generator
of a crossing, a maximum or a minimum has, up to a constant of the row, the parity of the sum of
the occupied intervals on its two sides.  So the gradings of the generators of the complex of a
marked sliced diagram differ by integers, and for a diagram of a knot one of them is an integer,
because the signed count of the generators is the Alexander polynomial.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.IsIteratedProduct.isParityGraded`: the products of rows.
* `BorderedKnot.MarkedSlicedDiagram.exists_int_alexander`: the gradings are integers.
-/

namespace BorderedKnot

open Finset

variable {m k m₂ k₂ m₁ k₁ i : ℕ} {S S₂ S₁ : Finset ℕ}

/-- The sum of the occupied intervals modulo two. -/
def intervalParity (y : Finset ℕ) : ZMod 2 := ∑ t ∈ y, (t : ZMod 2)

/-- Modulo one the Alexander grading of a generator is half the difference of the sums of the
occupied intervals on its two sides, up to a constant. -/
def DAOperations.IsParityGraded (P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) : Prop :=
  ∃ κ : ZMod 2, ∀ g, ∃ a : ℤ, 2 * P.alexander g = a ∧
    (a : ZMod 2) = κ + intervalParity (P.left g).1 + intervalParity (P.right g).1

/-- An interval moved past an end of a crossing changes the parity. -/
theorem intervalParity_insert_erase {y : Finset ℕ} {i j : ℕ} (hi : i ∉ y) (hj : j ∈ y)
    (hij : i = j + 1 ∨ j = i + 1) :
    intervalParity (insert i (y.erase j)) = intervalParity y + 1 := by
  unfold intervalParity
  rw [sum_insert (fun h => hi (mem_of_mem_erase h)), ← add_sum_erase y _ hj]
  rcases hij with rfl | rfl <;> push_cast
  · ring
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    linear_combination -this

/-- Twice the grading of a corner of a crossing has the parity of the intervals around it. -/
theorem CrossingState.corner_parity (S : Finset ℕ) (g : CrossingState m k i) :
    ∃ a : ℤ, 2 * g.corner.alexander S i = a ∧
      (a : ZMod 2) = (if (i ∈ S ↔ i + 1 ∈ S) then 1 else 0) + intervalParity g.lower.1 +
        intervalParity g.upper.1 := by
  have key : ∀ q : Corner, ∃ a : ℤ, 2 * q.alexander S i = a ∧
      (a : ZMod 2) = (if (i ∈ S ↔ i + 1 ∈ S) then 1 else 0) +
        if q = .west ∨ q = .east then 1 else 0 := by
    intro q
    by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;> cases q <;>
      simp only [Corner.alexander, h1, h2, if_true, if_false] <;>
      solve
        | (refine ⟨0, ?_, by decide⟩; norm_num [Corner.grading])
        | (refine ⟨1, ?_, by decide⟩; norm_num [Corner.grading])
        | (refine ⟨-1, ?_, by decide⟩; norm_num [Corner.grading])
  obtain ⟨a, ha, ha'⟩ := key g.corner
  refine ⟨a, ha, ha'.trans ?_⟩
  rw [add_assoc]
  congr 1
  obtain ⟨⟨q, y⟩, ⟨hi, hm⟩, hq⟩ := g
  change (if q = .west ∨ q = .east then (1 : ZMod 2) else 0) =
    intervalParity (q.lowerState i y.1) + intervalParity y.1
  cases q with
  | north => simpa [Corner.lowerState] using (CharTwo.add_self_eq_zero _).symm
  | south => simpa [Corner.lowerState] using (CharTwo.add_self_eq_zero _).symm
  | west =>
    change (1 : ZMod 2) = intervalParity (insert i (y.1.erase (i - 1))) + _
    rw [intervalParity_insert_erase hq.1 hq.2 (by omega), add_right_comm, CharTwo.add_self_eq_zero,
      zero_add]
  | east =>
    change (1 : ZMod 2) = intervalParity (insert i (y.1.erase (i + 1))) + _
    rw [intervalParity_insert_erase hq.1 hq.2 (by omega), add_right_comm, CharTwo.add_self_eq_zero,
      zero_add]

/-- The gradings of a positive crossing follow the parity of the intervals. -/
theorem isParityGraded_positiveCrossing : (positiveCrossing m k S i).IsParityGraded :=
  ⟨_, fun g => g.corner_parity _⟩

/-- The gradings of a negative crossing follow the parity of the intervals. -/
theorem isParityGraded_negativeCrossing : (negativeCrossing m k S i).IsParityGraded :=
  ⟨_, fun g => by
    obtain ⟨a, ha, ha'⟩ := CrossingState.corner_parity (S.image (Equiv.swap i (i + 1))) g
    refine ⟨-a, ?_, ?_⟩
    · change 2 * -_ = _
      push_cast
      linarith
    · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
      exact ha'⟩

/-- Merging the intervals at an extremum keeps their parities. -/
theorem intervalParity_image_mergeInterval {c : ℕ} (hc : 1 ≤ c) {y : Finset ℕ} (hy : c ∉ y)
    (h : ¬ (c - 1 ∈ y ∧ c + 1 ∈ y)) :
    intervalParity (y.image (mergeInterval c)) = intervalParity y := by
  unfold intervalParity
  rw [sum_image (mergeInterval_injOn hc h hy)]
  refine sum_congr rfl fun t ht => ?_
  have htc : t ≠ c := fun e => hy (e ▸ ht)
  unfold mergeInterval
  split_ifs with h1 h2
  · rfl
  · obtain rfl | rfl : t = c - 1 ∨ t = c + 1 := by omega
    · rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
      push_cast
      have : (1 : ZMod 2) + 1 = 0 := by decide
      linear_combination -this
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ t by omega)
    push_cast
    have : (2 : ZMod 2) = 0 := by decide
    simp [this]

/-- The gradings of a maximum follow the parity of the intervals. -/
theorem isParityGraded_maximum {c : ℕ} {up : Bool} : (maximum m k S c up).IsParityGraded := by
  refine ⟨c, fun g => ⟨0, mul_zero _, ?_⟩⟩
  obtain ⟨y, ⟨hc, hm⟩, hy, h⟩ := g
  change ((0 : ℤ) : ZMod 2) = c + intervalParity y.1 +
    intervalParity ((y.1.erase c).image (mergeInterval c))
  rw [intervalParity_image_mergeInterval hc (notMem_erase _ _) (fun e => h
    ⟨mem_of_mem_erase e.1, mem_of_mem_erase e.2⟩)]
  unfold intervalParity
  rw [← add_sum_erase y.1 _ hy]
  simp only [Int.cast_zero]
  linear_combination -CharTwo.add_self_eq_zero (c : ZMod 2) -
    CharTwo.add_self_eq_zero (∑ t ∈ y.1.erase c, (t : ZMod 2))

/-- The gradings of a minimum follow the parity of the intervals. -/
theorem isParityGraded_reducedMinimum {c : ℕ} : (reducedMinimum m k c S).IsParityGraded := by
  refine ⟨c + 1, fun g => ⟨0, mul_zero _, ?_⟩⟩
  obtain ⟨z, ⟨hc, hm⟩, hz, h⟩ := g
  change ((0 : ℤ) : ZMod 2) = c + 1 + intervalParity
    ((z.1.erase (if c + 1 ∈ z.1 then c + 1 else c - 1)).image (mergeInterval c)) +
      intervalParity z.1
  rw [intervalParity_image_mergeInterval hc (fun e => hz (mem_of_mem_erase e)) (fun e => by
    split_ifs at e with h'
    · exact ne_of_mem_erase e.2 rfl
    · exact h' (mem_of_mem_erase e.2))]
  unfold intervalParity
  have hmem : (if c + 1 ∈ z.1 then c + 1 else c - 1) ∈ z.1 := by
    split_ifs with h'
    · exact h'
    · exact h.resolve_right h'
  rw [← add_sum_erase z.1 _ hmem]
  have hcast : (((if c + 1 ∈ z.1 then c + 1 else c - 1 : ℕ) : ZMod 2)) = c + 1 := by
    split_ifs
    · push_cast
      rfl
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
      push_cast
      have : (1 : ZMod 2) + 1 = 0 := by decide
      simp [add_assoc, this]
  rw [hcast]
  simp only [Int.cast_zero]
  linear_combination -CharTwo.add_self_eq_zero (c + 1 : ZMod 2) - CharTwo.add_self_eq_zero
    (∑ t ∈ z.1.erase (if c + 1 ∈ z.1 then c + 1 else c - 1), (t : ZMod 2))

/-- The parities of the intervals in the middle cancel in a box tensor product. -/
theorem DAOperations.IsParityGraded.box {P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}
    {X : DAOperations m₁ k₁ S₁ m k S} (hP : P.IsParityGraded) (hX : X.IsParityGraded) :
    (P.box X).IsParityGraded := by
  obtain ⟨κ, h⟩ := hP
  obtain ⟨κ', h'⟩ := hX
  refine ⟨κ + κ', fun g => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h g.1.1
  obtain ⟨b, hb, hb'⟩ := h' g.1.2
  refine ⟨a + b, ?_, ?_⟩
  · change 2 * (P.alexander g.1.1 + X.alexander g.1.2) = _
    push_cast
    linarith
  · rw [Int.cast_add, ha', hb', g.2]
    change _ = κ + κ' + intervalParity (P.left g.1.1).1 + intervalParity (X.right g.1.2).1
    linear_combination CharTwo.add_self_eq_zero (intervalParity (X.left g.1.2).1)

/-- The generators of an iterated product never occupy an outer interval. -/
theorem IsIteratedProduct.avoidsOuter {X : DAOperations m k S 0 0 ∅} {cX : X.Gen → List Corner}
    {d : Prop} (h : IsIteratedProduct X cX d) : ∀ g, 0 ∉ (X.left g).1 ∧ m ∉ (X.left g).1 := by
  have hempty : ∀ x : IdemState 0 0, 0 ∉ x.1 := fun x e => by
    simp [card_eq_zero.1 x.card] at e
  have keep : ∀ {m k : ℕ} {x y : IdemState m k}, x = y → 0 ∉ y.1 ∧ m ∉ y.1 → 0 ∉ x.1 ∧ m ∉ x.1 :=
    fun h => h ▸ id
  induction h with
  | empty => exact fun g => ⟨hempty g, hempty g⟩
  | crossPos c _ ih | crossNeg c _ ih =>
    exact fun p => avoidsOuter_lowerState p.1.1.2.1.1 p.1.1.2.1.2 (keep p.2 (ih p.1.2)) _
  | max c up _ ih => exact fun p => avoidsOuter_below_maximum p.1.1.2 (keep p.2 (ih p.1.2))
  | min c _ ih =>
    intro p
    match c, p with
    | 0, p | 1, p | _ + 2, p =>
      exact avoidsOuter_belowMinimum p.1.1.2 (keep p.2 (ih p.1.2))
  | terminal => exact fun p => ⟨hempty _, hempty _⟩

/-- **The gradings of an iterated product follow the parity of the intervals.** -/
theorem IsIteratedProduct.isParityGraded {X : DAOperations m k S 0 0 ∅}
    {cX : X.Gen → List Corner} {d : Prop} (h : IsIteratedProduct X cX d) : X.IsParityGraded := by
  induction h with
  | empty => exact ⟨0, fun g => ⟨0, mul_zero _, by
      change ((0 : ℤ) : ZMod 2) = 0 + intervalParity g.1 + intervalParity g.1
      rw [Int.cast_zero, zero_add, CharTwo.add_self_eq_zero]⟩⟩
  | crossPos c _ ih => exact isParityGraded_positiveCrossing.box ih
  | crossNeg c _ ih => exact isParityGraded_negativeCrossing.box ih
  | max c up _ ih => exact isParityGraded_maximum.box ih
  | min c _ ih => exact isParityGraded_reducedMinimum.box ih
  | terminal hS h ih =>
    obtain ⟨κ, hκ⟩ := ih
    refine ⟨κ + 1, fun p => ?_⟩
    obtain ⟨a, ha, ha'⟩ := hκ p.1.2
    refine ⟨a, ?_, ?_⟩
    · change 2 * (0 + _) = _
      rw [zero_add, ha]
    · rw [ha', eq_middleState _ (h.avoidsOuter p.1.2)]
      simp [intervalParity, DAOperations.box, DifferentialModule.atOne, middleState]

/-- The Alexander gradings of the generators of the complex of a marked sliced diagram differ by
integers. -/
theorem MarkedSlicedDiagram.exists_parity_alexander (D : MarkedSlicedDiagram) :
    ∃ κ : ZMod 2, ∀ g : D.vComplex.Gen, ∃ a : ℤ,
      2 * D.vComplex.alexander g = a ∧ (a : ZMod 2) = κ := by
  unfold vComplex
  rw [D.partialProduct_eq_productUpTo]
  have hlen := D.isRowDiagram.two_le
  have htr := D.isTracked_productUpTo (D.word.length - 1) (by omega)
  have hS := D.upward_productUpTo_last
  obtain ⟨hm, hk⟩ := D.productUpTo_last
  generalize D.productUpTo (D.word.length - 1) = A at htr hS hm hk
  obtain ⟨m, k, S, X, corners, dfd, hlc, hit⟩ := A
  dsimp only at htr hS hm hk
  have hmid := D.left_productUpTo_last htr hm hk
  subst hm hk
  rw [PartialProduct.close_eq hS]
  obtain ⟨κ, hκ⟩ := hit.isParityGraded
  refine ⟨κ + 1, fun g => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hκ g.1.2
  refine ⟨a, ?_, ?_⟩
  · change 2 * (0 + X.alexander g.1.2) = _
    rw [zero_add, ha]
  · rw [ha', hmid, show (X.right g.1.2).1 = ∅ from card_eq_zero.1 (X.right g.1.2).card]
    simp [intervalParity]

open scoped Manifold in
/-- **The Alexander gradings of the generators of the complex of a knot diagram are integers.** -/
theorem MarkedSlicedDiagram.exists_int_alexander
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : MarkedSlicedDiagram} (hD : D.IsDiagramOf K) (g : D.vComplex.Gen) :
    ∃ z : ℤ, D.vComplex.alexander g = z := by
  obtain ⟨κ, hκ⟩ := D.exists_parity_alexander
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  obtain ⟨g₀, z₀, hz₀⟩ : ∃ (g₀ : D.vComplex.Gen) (z₀ : ℤ), D.vComplex.alexander g₀ = z₀ := by
    by_contra! hne
    have hsum := sum_signedMonomial_eq_alexander hD hΔ
    have hinj : Function.Injective fun z : ℤ => (z : ℚ) := Int.cast_injective
    have hzero : Δ = 0 := by
      have h := congrArg (AddMonoidAlgebra.comapDomainAddMonoidHom _ hinj) hsum
      rw [map_sum] at h
      refine Eq.trans ?_ (h.symm.trans (sum_eq_zero fun g _ => by
        have hg : ∀ z : ℤ, D.complex.alexander g ≠ z := hne g
        ext z
        simp [hg]))
      exact (AddMonoidAlgebra.coeff_injective
        (Finsupp.comapDomain_mapDomain _ hinj Δ.coeff)).symm
    have h1 := hΔ.2.2
    rw [hzero, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨a₀, ha₀, rfl⟩ := hκ g₀
  obtain ⟨a, ha, haa⟩ := hκ g
  obtain rfl : a₀ = 2 * z₀ := by
    rw [hz₀] at ha₀
    exact_mod_cast ha₀.symm
  have : (a : ZMod 2) = 0 := by
    rw [haa]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  obtain ⟨z, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 this
  refine ⟨z, ?_⟩
  push_cast at ha
  linarith

end BorderedKnot
