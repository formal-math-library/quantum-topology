import Canon.Other.Proofs.Knot.LinkingNumber.DiagramMatrix
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.Data.Fintype.Sum

/-!
# The inertia indices of small diagrams

The linking matrices of the curls, of separate circles and of knot diagrams, and their indices.
-/

namespace Canon.LinkDiagram

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma realForm_diagonal (d : n → ℤ) :
    IntegralForm.realForm (diagonal d) =
      QuadraticMap.weightedSumSquares ℝ fun i => (d i : ℝ) := by
  ext x
  simp [IntegralForm.realForm, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply,
    QuadraticMap.weightedSumSquares_apply, diagonal_apply, mul_comm, mul_assoc]

theorem indices_of_diagonal {D : LinkDiagram} {d : D.Component → ℤ}
    (h : D.doubledLinkingMatrix = diagonal d) :
    D.positiveIndex = {i | 0 < d i}.ncard ∧ D.negativeIndex = {i | d i < 0}.ncard := by
  simp [positiveIndex, negativeIndex, h, realForm_diagonal,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares]

lemma closureUnder_inSlot (D : LinkDiagram) (c : Fin D.numCrossings) :
    closureUnder D.edge D.opposite (c, D.inSlot c true) = closureUnder D.edge D.opposite (c, 1) ∧
      closureUnder D.edge D.opposite (c, D.inSlot c false) =
        closureUnder D.edge D.opposite (c, 0) := by
  refine ⟨?_, rfl⟩
  cases h : D.isPositive c
  · simp [inSlot, h]
  · have h3 := D.componentOf_opposite (c, 1)
    simp only [UnorientedDiagram.componentOf, Sum.inl.injEq, Subtype.mk.injEq] at h3
    simpa [inSlot, h, UnorientedDiagram.opposite, UnorientedDiagram.componentSlots] using h3

/-- The entries of the matrix, with components given by their sets of slots. -/
theorem doubledLinkingMatrix_inl (D : LinkDiagram) (s t : {S // S ∈ Finset.univ.image D.componentSlots}) :
    D.doubledLinkingMatrix (.inl s) (.inl t) = ∑ c, D.sign c *
      ((if closureUnder D.edge D.opposite (c, 1) = s.1 ∧
          closureUnder D.edge D.opposite (c, 0) = t.1 then 1 else 0) +
        if closureUnder D.edge D.opposite (c, 1) = t.1 ∧
          closureUnder D.edge D.opposite (c, 0) = s.1 then 1 else 0) := by
  simp [doubledLinkingMatrix, componentAt, UnorientedDiagram.componentOf, Subtype.ext_iff,
    UnorientedDiagram.componentSlots, (closureUnder_inSlot D _).1, (closureUnder_inSlot D _).2]

theorem doubledLinkingMatrix_curl : ∀ x y, curl.doubledLinkingMatrix x y = (2 : ℤ) := by
  rintro (s | i) (t | j) <;> first | exact i.elim0 | exact j.elim0 | skip
  rw [doubledLinkingMatrix_inl]
  revert s t; decide +kernel

theorem doubledLinkingMatrix_curl_mirror :
    ∀ x y, curl.mirror.doubledLinkingMatrix x y = (-2 : ℤ) := by
  rintro (s | i) (t | j) <;> first | exact i.elim0 | exact j.elim0 | skip
  rw [doubledLinkingMatrix_inl]
  revert s t; decide +kernel

/-- A positive curl has framing one. -/
theorem indices_curl : curl.positiveIndex = 1 ∧ curl.negativeIndex = 0 := by
  have : Subsingleton curl.Component :=
    Fintype.card_le_one_iff_subsingleton.mp (by decide +kernel)
  have hc : Fintype.card curl.Component = 1 := by decide +kernel
  have h : curl.doubledLinkingMatrix = diagonal fun _ => 2 := by
    ext x y; rw [doubledLinkingMatrix_curl, Subsingleton.elim x y, diagonal_apply_eq]
  obtain ⟨h1, h2⟩ := indices_of_diagonal h
  simp [h1, h2, hc]

/-- A negative curl has framing minus one. -/
theorem indices_curl_mirror : curl.mirror.positiveIndex = 0 ∧ curl.mirror.negativeIndex = 1 := by
  have : Subsingleton curl.mirror.Component :=
    Fintype.card_le_one_iff_subsingleton.mp (by decide +kernel)
  have hc : Fintype.card curl.mirror.Component = 1 := by decide +kernel
  have h : curl.mirror.doubledLinkingMatrix = diagonal fun _ => -2 := by
    ext x y; rw [doubledLinkingMatrix_curl_mirror, Subsingleton.elim x y, diagonal_apply_eq]
  obtain ⟨h1, h2⟩ := indices_of_diagonal h
  simp [h1, h2, hc]

/-- Separate circles have no crossings, so both indices vanish. -/
theorem indices_circles (k : ℕ) : (circles k).positiveIndex = 0 ∧ (circles k).negativeIndex = 0 := by
  have h : (circles k).doubledLinkingMatrix = diagonal fun _ => 0 := by
    ext x y
    simp only [doubledLinkingMatrix]
    rw [diagonal_zero, Finset.sum_eq_zero]
    · rfl
    · exact fun c _ => c.elim0
  obtain ⟨h1, h2⟩ := indices_of_diagonal h
  simp [h1, h2]

/-- The inertia indices of a knot diagram are those of its writhe. -/
theorem IsKnotDiagram.indices {D : LinkDiagram} (hD : D.IsKnotDiagram) :
    D.positiveIndex = (if 0 < D.writhe then 1 else 0) ∧
      D.negativeIndex = (if D.writhe < 0 then 1 else 0) := by
  have hc : Fintype.card D.Component = 1 := by
    simp only [UnorientedDiagram.Component, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    exact hD
  have : Subsingleton D.Component := Fintype.card_le_one_iff_subsingleton.mp hc.le
  have h : D.doubledLinkingMatrix = diagonal fun _ => 2 * D.writhe := by
    ext x y
    rw [Subsingleton.elim x y, diagonal_apply_eq, doubledLinkingMatrix, writhe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]
    ring
  obtain ⟨h1, h2⟩ := indices_of_diagonal h
  have hn : (Set.univ : Set D.Component).ncard = 1 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hc]
  rw [h1, h2]
  constructor <;> split_ifs with hw
  all_goals simp [hw, hn, mul_neg_iff]

end Canon.LinkDiagram
