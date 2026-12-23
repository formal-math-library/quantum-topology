import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Congruence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The congruence class of the linking matrix under a handle slide

Isotopies without directions change the linking matrix by signs of a basis, band slides by a
transvection, so framed links that differ by a handle slide have congruent linking matrices.

## Main results

* `Canon.SpatialFramedLink.IsHandleSlide.matrixCongruent_linkingMatrix`
-/

noncomputable section

open Matrix

namespace Canon.SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- Links isotopic without directions have congruent linking matrices. -/
theorem IsIsotopicUnoriented.matrixCongruent_linkingMatrix (h : L.IsIsotopicUnoriented L') :
    MatrixCongruent L.linkingMatrix L'.linkingMatrix := by
  obtain ⟨e, s, hs⟩ := h.exists_linkingMatrix_eq
  refine (MatrixCongruent.of_isUnit_det L.linkingMatrix
    (P := diagonal fun k => (s k : ℤ)) ?_).trans ?_
  · rw [det_diagonal, IsUnit.prod_univ_iff]
    exact fun k => (s k).isUnit
  convert MatrixCongruent.of_equiv _ e.symm
  ext i k
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨k, rfl⟩ := e.surjective k
  rw [hs, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply, diagonal_transpose,
    mul_diagonal, diagonal_mul, Units.val_mul]
  ring

/-- Links that differ by a band slide have congruent linking matrices. -/
theorem IsBandSlide.matrixCongruent_linkingMatrix (h : L.IsBandSlide L') :
    MatrixCongruent L.linkingMatrix L'.linkingMatrix := by
  classical
  obtain ⟨e, i, j, a, b, hij, h₀, h₁, h₂⟩ := exists_linkingMatrix_of_isBandSlide h
  set c : ℤ := (a : ℤ) * b with hc
  set d : Fin L.numComponents → ℤ := fun k => if k = i then (a : ℤ) else 1 with hd
  refine (MatrixCongruent.of_isUnit_det L.linkingMatrix
    (P := transvection j i c * diagonal d) ?_).trans ?_
  · rw [det_mul, det_transvection_of_ne j i hij.symm, one_mul, det_diagonal, IsUnit.prod_univ_iff]
    intro k
    simp only [hd]
    split_ifs
    exacts [a.isUnit, isUnit_one]
  convert MatrixCongruent.of_equiv _ e.symm
  ext k l
  obtain ⟨k, rfl⟩ := e.surjective k
  obtain ⟨l, rfl⟩ := e.surjective l
  have ht : (transvection j i c)ᵀ = transvection i j c := by
    rw [transvection, transvection, transpose_add, transpose_one, transpose_single]
  have hsym := L.isSymm_linkingMatrix
  have hsym' := L'.isSymm_linkingMatrix
  have ha : (a : ℤ) * a = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hb : (b : ℤ) * b = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [submatrix_apply, e.symm_apply_apply, e.symm_apply_apply, transpose_mul, diagonal_transpose,
    ht, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc L.linkingMatrix,
    ← Matrix.mul_assoc (transvection i j c), diagonal_mul, mul_diagonal]
  by_cases hk : k = i <;> by_cases hl : l = i
  · subst hk hl
    rw [transvection_mul_apply_same, mul_transvection_apply_same, mul_transvection_apply_same,
      h₂, hsym.apply l j, Units.val_mul]
    simp only [hd, ↓reduceIte, hc]
    linear_combination (-(L.linkingMatrix l l + L.linkingMatrix j j * ((a : ℤ) * a) *
      ((b : ℤ) * b) +
      2 * (a : ℤ) * b * L.linkingMatrix l j + L.linkingMatrix j j * ((b : ℤ) * b))) * ha -
        L.linkingMatrix j j * hb
  · subst hk
    rw [transvection_mul_apply_same, mul_transvection_apply_of_ne _ _ _ _ hl,
      mul_transvection_apply_of_ne _ _ _ _ hl, ← hsym'.apply, h₁ l hl, hsym.apply k l,
      hsym.apply j l]
    simp only [hd, ↓reduceIte, if_neg hl, hc]
    linear_combination (-((b : ℤ) * L.linkingMatrix j l)) * ha
  · subst hl
    rw [transvection_mul_apply_of_ne _ _ _ _ hk, mul_transvection_apply_same, h₁ k hk]
    simp only [hd, ↓reduceIte, if_neg hk, hc]
    linear_combination (-((b : ℤ) * L.linkingMatrix k j)) * ha
  · rw [transvection_mul_apply_of_ne _ _ _ _ hk, mul_transvection_apply_of_ne _ _ _ _ hl,
      h₀ k l hk hl]
    simp only [hd, if_neg hk, if_neg hl]
    ring

/-- Links that differ by a handle slide have congruent linking matrices. -/
theorem IsHandleSlide.matrixCongruent_linkingMatrix (h : L.IsHandleSlide L') :
    MatrixCongruent L.linkingMatrix L'.linkingMatrix :=
  let ⟨_, _, hA, hAB, hB⟩ := h
  (hA.matrixCongruent_linkingMatrix.trans hAB.matrixCongruent_linkingMatrix).trans
    hB.matrixCongruent_linkingMatrix

end Canon.SpatialFramedLink

end
