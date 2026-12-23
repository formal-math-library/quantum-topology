import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Hadamard's inequality for determinants

The absolute value of the determinant of a real square matrix is at most the product of the
Euclidean norms of its rows.
-/

open Matrix Finset
open scoped InnerProductSpace

namespace Matrix

variable {n : ℕ}

/-- Hadamard's inequality: the determinant of a real square matrix is at most the product of the
Euclidean norms of its rows, in absolute value. -/
theorem abs_det_le_prod_norm_row (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| ≤ ∏ i, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (M i)‖ := by
  set v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (M i)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hd v
  have hM : e.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply, ← det_transpose M]
    rfl
  have hb : e.toBasis.det v = e.toBasis.det b * b.toBasis.det v := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← det_mul,
      ← OrthonormalBasis.coe_toBasis, Module.Basis.toMatrix_mul_toMatrix]
  have h1 : |e.toBasis.det b| = 1 := by
    rcases e.det_to_matrix_orthonormalBasis_real b with h | h <;> simp [h]
  rw [← hM, hb, abs_mul, h1, one_mul, InnerProductSpace.gramSchmidtOrthonormalBasis_det, abs_prod]
  refine prod_le_prod (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  have := abs_real_inner_le_norm (b i) (v i)
  rwa [b.orthonormal.1 i, one_mul] at this

/-- Hadamard's inequality when the squares in each row sum to at most `B²`. -/
theorem abs_det_le_pow_of_sum_sq_le (M : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ∑ j, M i j ^ 2 ≤ B ^ 2) : |M.det| ≤ B ^ n := by
  refine M.abs_det_le_prod_norm_row.trans ?_
  refine (prod_le_prod (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq (Fin.prod_const n B)
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt (by simpa using h i)

end Matrix
