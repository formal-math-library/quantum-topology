/-
The linear algebra of 2-forms of type `(0, 2)` in dimension four.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexValues

/-!
# Self-dual 2-forms and the type `(0, 2)`

In dimension four a positive orthogonal complex structure splits the self-dual 2-forms into the
multiples of the Kähler form and the real parts of the forms of type `(0, 2)`.  This is the linear
algebra at a point: `G` is the matrix of the metric and `J` that of the complex structure.

## Main results

* `InstantonWeb.Dolbeault.parts_iff`: the real and the imaginary part of a form of type `(0, 2)`.
* `InstantonWeb.Dolbeault.hodge_parts`: the real 2-forms of these are self-dual.
* `InstantonWeb.Dolbeault.mul_selfDual`: the converse.
-/

open scoped Matrix
open GaugeAnalysis.FourComplex

noncomputable section

namespace InstantonWeb.Dolbeault

variable {G J P X Y : Matrix (Fin 4) (Fin 4) ℝ}

/-- The real and the imaginary part of a form of type `(0, 2)`. -/
theorem parts_iff (hJ : J * J = -1) : ((4 : ℝ)⁻¹ • (X - Jᵀ * Y - Y * J - Jᵀ * X * J) = X ∧
    (4 : ℝ)⁻¹ • (Y + Jᵀ * X + X * J - Jᵀ * Y * J) = Y) ↔ Jᵀ * X = Y ∧ X * J = Y := by
  have hJ' : Jᵀ * Jᵀ = -1 := by
    rw [← Matrix.transpose_mul, hJ, Matrix.transpose_neg, Matrix.transpose_one]
  refine ⟨fun ⟨hX, hY⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · refine (congrArg (Jᵀ * ·) hX).symm.trans (Eq.trans ?_ hY)
    simp only [Matrix.mul_smul, mul_sub, ← mul_assoc, hJ', neg_mul, one_mul]
    congr 1
    abel
  · refine (congrArg (· * J) hX).symm.trans (Eq.trans ?_ hY)
    simp only [Matrix.smul_mul, sub_mul, mul_assoc, hJ, mul_neg, mul_one]
    congr 1
    abel
  · have h3 : Jᵀ * Y = -X := by rw [← h1, ← mul_assoc, hJ', neg_one_mul]
    have h4 : Y * J = -X := by rw [← h2, mul_assoc, hJ, mul_neg_one]
    rw [h1, h2, h3, neg_mul, h2, h4]
    constructor <;> module

/-- The real 2-form of a number and a form of type `(0, 2)` is self-dual. -/
theorem hodge_parts (h : IsAdapted G J P) (hX : Xᵀ = -X) (h1 : Jᵀ * X = X * J) (c : ℝ) :
    hodge G ((2 : ℝ) • X - c • (Jᵀ * G)) = (2 : ℝ) • X - c • (Jᵀ * G) := by
  have h2 : Pᵀ * Jᵀ = stdJᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, h.standard, Matrix.transpose_mul]
  have h3 : Pᵀ * (Jᵀ * G) * P = stdJᵀ := by
    rw [← mul_assoc, h2, mul_assoc, mul_assoc, ← mul_assoc Pᵀ, h.orthonormal, mul_one]
  have h4 : (Pᵀ * X * P)ᵀ = -(Pᵀ * X * P) := by
    simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]
  have h5 : stdJᵀ * (Pᵀ * X * P) = Pᵀ * X * P * stdJ := by
    rw [← mul_assoc, ← mul_assoc, ← h2, mul_assoc Pᵀ, h1, mul_assoc _ P, ← h.standard]
    simp only [mul_assoc]
  refine h.eq_of_mul ?_
  rw [h.transpose_hodge]
  have h6 : Pᵀ * ((2 : ℝ) • X - c • (Jᵀ * G)) * P = (2 : ℝ) • (Pᵀ * X * P) - c • stdJᵀ := by
    rw [← h3]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h6]
  generalize Pᵀ * X * P = γ at h4 h5
  have a : ∀ k l, γ l k = -γ k l := fun k l => congrFun (congrFun h4 k) l
  have s (k l : Fin 4) := congrFun (congrFun h5 k) l
  have s00 := s 0 0
  have s02 := s 0 2
  have s03 := s 0 3
  have s22 := s 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_four, stdJ] at s00 s02 s03 s22
  rw [hodge_one _ (by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, h4]
    ext k l
    fin_cases k <;> fin_cases l <;> simp [stdJ] <;> ring)]
  ext k l
  fin_cases k <;> fin_cases l <;> simp [stdJ] <;>
    linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]

/-- A self-dual 2-form without its component along the Kähler form has type `(0, 2) + (2, 0)`. -/
theorem mul_selfDual (h : IsAdapted G J P) (hX : Xᵀ = -X) (hX' : hodge G X = X) :
    let Y := X + valueFst G J X • (Jᵀ * G)
    Jᵀ * Y = (2 : ℝ)⁻¹ • (Jᵀ * X + X * J) ∧ Y * J = (2 : ℝ)⁻¹ • (Jᵀ * X + X * J) := by
  have h2 : Pᵀ * Jᵀ = stdJᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, h.standard, Matrix.transpose_mul]
  have h3 : Pᵀ * (Jᵀ * G) * P = stdJᵀ := by
    rw [← mul_assoc, h2, mul_assoc, mul_assoc, ← mul_assoc Pᵀ, h.orthonormal, mul_one]
  have h4 : (Pᵀ * X * P)ᵀ = -(Pᵀ * X * P) := by
    simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]
  have h5 : hodge 1 (Pᵀ * X * P) = Pᵀ * X * P := by rw [← h.transpose_hodge, hX']
  have h6 (Z : Matrix (Fin 4) (Fin 4) ℝ) : Pᵀ * (Jᵀ * Z) * P = stdJᵀ * (Pᵀ * Z * P) := by
    simp only [← mul_assoc, h2]
  have h7 (Z : Matrix (Fin 4) (Fin 4) ℝ) : Pᵀ * (Z * J) * P = Pᵀ * Z * P * stdJ := by
    simp only [mul_assoc, h.standard]
  have h8 : Pᵀ * (X + valueFst G J X • (Jᵀ * G)) * P =
      Pᵀ * X * P + valueFst 1 stdJ (Pᵀ * X * P) • stdJᵀ := by
    rw [← h3, ← h.valueFst_eq]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h9 : Pᵀ * ((2 : ℝ)⁻¹ • (Jᵀ * X + X * J)) * P =
      (2 : ℝ)⁻¹ • (stdJᵀ * (Pᵀ * X * P) + Pᵀ * X * P * stdJ) := by
    rw [← h6, ← h7]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hodge_one _ h4] at h5
  have a : ∀ k l, (Pᵀ * X * P) l k = -(Pᵀ * X * P) k l := fun k l => congrFun (congrFun h4 k) l
  generalize Pᵀ * X * P = γ at a h5 h8 h9 h6 h7
  have s01 := congrFun (congrFun h5 0) 1
  have s02 := congrFun (congrFun h5 0) 2
  have s03 := congrFun (congrFun h5 0) 3
  simp at s01 s02 s03
  constructor
  · refine h.eq_of_mul ?_
    rw [h6, h8, h9]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [valueFst, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, stdJ] <;>
      linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]
  · refine h.eq_of_mul ?_
    rw [h7, h8, h9]
    ext k l
    fin_cases k <;> fin_cases l <;>
      simp [valueFst, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, stdJ] <;>
      linarith [a 0 0, a 1 1, a 2 2, a 3 3, a 0 1, a 0 2, a 0 3, a 1 2, a 1 3, a 2 3]

/-- The component of the real 2-form along the Kähler form. -/
theorem valueFst_parts (h : IsAdapted G J P) (hX : Xᵀ = -X) (h1 : Jᵀ * X = X * J) (c : ℝ) :
    valueFst G J ((2 : ℝ) • X - c • (Jᵀ * G)) = c := by
  have h2 : Pᵀ * Jᵀ = stdJᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, h.standard, Matrix.transpose_mul]
  have h3 : Pᵀ * (Jᵀ * G) * P = stdJᵀ := by
    rw [← mul_assoc, h2, mul_assoc, mul_assoc, ← mul_assoc Pᵀ, h.orthonormal, mul_one]
  have h4 : (Pᵀ * X * P)ᵀ = -(Pᵀ * X * P) := by
    simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]
  have h5 : stdJᵀ * (Pᵀ * X * P) = Pᵀ * X * P * stdJ := by
    rw [← mul_assoc, ← mul_assoc, ← h2, mul_assoc Pᵀ, h1, mul_assoc _ P, ← h.standard]
    simp only [mul_assoc]
  have h6 : Pᵀ * ((2 : ℝ) • X - c • (Jᵀ * G)) * P = (2 : ℝ) • (Pᵀ * X * P) - c • stdJᵀ := by
    rw [← h3]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [h.valueFst_eq, h6]
  generalize Pᵀ * X * P = γ at h4 h5
  have a : ∀ k l, γ l k = -γ k l := fun k l => congrFun (congrFun h4 k) l
  have s00 := congrFun (congrFun h5 0) 0
  have s22 := congrFun (congrFun h5 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_four, stdJ] at s00 s22
  simp [valueFst, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, stdJ]
  linarith [a 0 1, a 2 3]

end InstantonWeb.Dolbeault
