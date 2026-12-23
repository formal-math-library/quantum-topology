/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Diagram.EuclideanLinkSkein
import Canon.Diagram.TuraevGenus.Bracket
import Canon.Knot.JonesPolynomial
import Canon.Knot.Standard
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.LinkPoly.JonesUnique
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The normalisation of the Jones polynomial through the bracket

With `t ^ (1 / 4)` for the variable, the Jones polynomial is `(-A ^ 3) ^ (-w) ⟨D⟩` at
`A = t ^ (-1 / 4)`, the bracket being `1` on a circle; it is `1` on the unknot and satisfies the
skein relation on links.

## Main results

* `StandardForms.PeriodicCongruence.eval₂_jonesPolynomial_eq`: the bracket formula.
* `StandardForms.PeriodicCongruence.jonesPolynomial_unknot_eq_one`: the unknot.
* `StandardForms.PeriodicCongruence.jonesPolynomial_skein_relation`: the skein relation.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial Diagram Knot

namespace StandardForms.PeriodicCongruence

/-- The Jones polynomial of a link is that of each of its diagrams. -/
theorem jonesPolynomial_eq_jones_of_isDiagramOf {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o L) : L.jonesPolynomial = LinkPoly.jones D o :=
  LinkPoly.jones_eq_of_isDiagramOf (PD.exists_isDiagramOf_link L).choose_spec.choose_spec h

/-- The inverse of the unit `T e`. -/
theorem val_inv_unit_T (e : ℤ) :
    (((isUnit_T (R := ℤ) e).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-e) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]

/-- Substituting `T ^ 2` in the Jones polynomial of a diagram gives the state sum there. -/
theorem eval₂_jones_T_two (D : PD) (o : D.Orientation) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (LinkPoly.jones D o) =
      LinkPoly.jonesAt (isUnit_T 2).unit D o := by
  rw [LinkPoly.jones, LinkPoly.map_jonesAt]
  congr 1
  ext
  simp

/-- The writhe counts the positive crossings less the negative ones, and these are all. -/
theorem writhe_eq_card_sub_card (D : PD) (o : D.Orientation) :
    D.writhe o = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
        (Finset.univ.filter fun c => D.sign o c = -1).card ∧
      (D.numCrossings : ℤ) = ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) +
        (Finset.univ.filter fun c => D.sign o c = -1).card := by
  constructor
  · rw [PD.writhe, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  · rw [← Nat.cast_add, Nat.cast_inj, ← Finset.card_union_of_disjoint]
    · rw [show (Finset.univ.filter fun c => D.sign o c = 1) ∪
          (Finset.univ.filter fun c => D.sign o c = -1) = Finset.univ from
        Finset.eq_univ_of_forall fun c => by simpa using D.sign_eq_one_or o c]
      simp [PD.Crossing]
    · refine Finset.disjoint_filter.2 fun c _ h h' => ?_
      omega

/-- **The bracket formula**: in `t ^ (1 / 4)`, the Jones polynomial of a diagram is
`(-A ^ 3) ^ (-w) ⟨D⟩` at `A = t ^ (-1 / 4)`. -/
theorem eval₂_jones_eq (D : PD) (o : D.Orientation) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit (LinkPoly.jones D o) =
      invert ((Int.negOnePow (-D.writhe o) : ℤ) • T (-3 * D.writhe o) *
        LinkPoly.unitCircleBracket D) := by
  obtain ⟨hw, hn⟩ := writhe_eq_card_sub_card D o
  rw [eval₂_jones_T_two, LinkPoly.jonesAt, LinkPoly.unitCircleBracket, val_inv_unit_T,
    IsUnit.unit_spec, map_mul, map_zsmul, invert_T, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsign : ((Int.negOnePow (-D.writhe o) : ℤ) : ℤ) = (-1) ^ D.numCrossings := by
    rw [← Int.coe_negOnePow_natCast, Units.val_inj, Int.negOnePow_eq_iff, hn, hw]
    exact ⟨-((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ), by ring⟩
  have hab : ((Finset.univ.filter fun c => s c = false).card : ℤ) +
      (Finset.univ.filter fun c => s c = true).card = D.numCrossings := by
    rw [← Nat.cast_add, Nat.cast_inj, ← Finset.card_union_of_disjoint]
    · rw [show (Finset.univ.filter fun c => s c = false) ∪
          (Finset.univ.filter fun c => s c = true) = Finset.univ from
        Finset.eq_univ_of_forall fun c => by simp]
      simp [PD.Crossing]
    · exact Finset.disjoint_filter.2 fun c _ h h' => by simp [h] at h'
  rw [map_mul, map_pow, map_sub, map_neg, invert_T, invert_T, invert_T, neg_neg, hsign,
    show (-T (-2) - T 2 : ℤ[T;T⁻¹]) = -T 2 - T (-2) by ring, zsmul_eq_mul, T_pow, T_pow, T_pow,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  simp only [← mul_assoc]
  simp only [mul_assoc ((-1 : ℤ[T;T⁻¹]) ^ D.numCrossings), ← T_add]
  congr 2
  refine congrArg (fun e : ℤ => (T e : ℤ[T;T⁻¹])) ?_
  push_cast
  linarith

/-- The bracket formula for the Jones polynomial of a link. -/
theorem eval₂_jonesPolynomial_eq {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PD}
    {o : D.Orientation} (h : D.IsDiagramOf o L) :
    eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (isUnit_T 2).unit L.jonesPolynomial =
      invert ((Int.negOnePow (-D.writhe o) : ℤ) • T (-3 * D.writhe o) *
        LinkPoly.unitCircleBracket D) := by
  rw [jonesPolynomial_eq_jones_of_isDiagramOf h, eval₂_jones_eq]

/-- The Jones polynomial of the unknot is `1`. -/
theorem jonesPolynomial_unknot_eq_one : unknot.jonesPolynomial = 1 := by
  obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link unknot
  rw [jonesPolynomial_eq_jones_of_isDiagramOf hD]
  exact LinkPoly.jones_eq_one_of_isDiagramOf_unknot hD

/-- The skein relation `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`. -/
theorem jonesPolynomial_skein_relation {a b : ℕ}
    {Lp Lm : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
    {L0 : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b} (h : IsEuclideanLinkSkeinTriple Lp Lm L0) :
    T (-2) * Lp.jonesPolynomial - T 2 * Lm.jonesPolynomial =
      (T 1 - T (-1)) * L0.jonesPolynomial := by
  obtain ⟨P, M, Z, hT, hP, hM, hZ⟩ := h
  rw [jonesPolynomial_eq_jones_of_isDiagramOf hP, jonesPolynomial_eq_jones_of_isDiagramOf hM,
    jonesPolynomial_eq_jones_of_isDiagramOf hZ]
  exact LinkPoly.jones_skein hT

end StandardForms.PeriodicCongruence
