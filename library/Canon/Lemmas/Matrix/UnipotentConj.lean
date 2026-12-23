/-
Conjugacy of the elementary unipotent matrices in `SL(2, ℝ)`.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Real.Basic

/-!
# The unipotent matrices of `SL(2, ℝ)` up to conjugacy

In `SL(2, ℝ)` the upper unipotent matrix `u = [1, 1; 0, 1]` is conjugate to the inverse
`[1, 0; -1, 1]` of the lower unipotent matrix `l = [1, 0; 1, 1]`, by the rotation
`[0, 1; -1, 0]`, but it is not conjugate to `l` itself: a matrix `g` with `l g = g u` has
determinant `-g₀₁²`, which is not `1` over the reals.
-/

open Matrix

namespace Matrix.SpecialLinearGroup

/-- The upper unipotent matrix `[1, 1; 0, 1]` of `SL(2, ℝ)`. -/
def upperShear : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 1; 0, 1], by rw [det_fin_two_of]; norm_num⟩

/-- The lower unipotent matrix `[1, 0; 1, 1]` of `SL(2, ℝ)`. -/
def lowerShear : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 1, 1], by rw [det_fin_two_of]; norm_num⟩

/-- The inverse of the lower unipotent matrix is a conjugate of the upper unipotent matrix in
`SL(2, ℝ)`. -/
theorem exists_lowerShear_inv_eq_conj :
    ∃ g : SpecialLinearGroup (Fin 2) ℝ, lowerShear⁻¹ = g * upperShear * g⁻¹ := by
  let w : SpecialLinearGroup (Fin 2) ℝ := ⟨!![0, 1; -1, 0], by rw [det_fin_two_of]; norm_num⟩
  have key : lowerShear * (w * upperShear) = w := by
    apply Subtype.ext
    show (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 1; -1, 0] * !![1, 1; 0, 1]) =
      !![0, 1; -1, 0]
    rw [mul_fin_two, mul_fin_two]
    norm_num
  exact ⟨w, eq_mul_inv_of_mul_eq (inv_mul_eq_of_eq_mul key.symm)⟩

/-- The lower unipotent matrix is not a conjugate of the upper unipotent matrix in
`SL(2, ℝ)`. -/
theorem not_exists_lowerShear_eq_conj :
    ¬ ∃ g : SpecialLinearGroup (Fin 2) ℝ, lowerShear = g * upperShear * g⁻¹ := by
  rintro ⟨g, hg⟩
  have h : lowerShear * g = g * upperShear := by rw [hg, inv_mul_cancel_right]
  have h' : (lowerShear : Matrix (Fin 2) (Fin 2) ℝ) * g = g * upperShear := by
    rw [← SpecialLinearGroup.coe_mul, h, SpecialLinearGroup.coe_mul]
  have h01 := congrFun (congrFun h' 0) 1
  have h11 := congrFun (congrFun h' 1) 1
  have hd := g.det_coe
  simp only [lowerShear, upperShear, mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] at h01 h11
  simp only [one_mul, zero_mul, add_zero, mul_one, right_eq_add, add_left_inj] at h01 h11
  rw [det_fin_two, h01, ← h11, zero_mul, zero_sub] at hd
  linarith [mul_self_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]

end Matrix.SpecialLinearGroup
