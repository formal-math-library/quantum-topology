/-
The two-by-two matrices of the fundamental representation of quantum `sl(2)`.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The fundamental matrices of quantum `sl(2)`

Over a field `k` and for `q ≠ 0` the matrices

`E = !![0, 1; 0, 0]`, `F = !![0, 0; 1, 0]`, `K = !![q, 0; 0, q⁻¹]`, `K⁻¹ = !![q⁻¹, 0; 0, q]`,
`H = !![1, 0; 0, -1]`

satisfy the relations of the unrolled quantum group of `sl(2)`, and `E ^ r = F ^ r = 0` for
`r ≥ 2`. The relation `[E, F] = (K - K⁻¹) / (q - q⁻¹)` needs `q ^ 2 ≠ 1`. These identities are
stated on the matrices themselves, so that they serve any presentation of the algebra.
-/

namespace QuantumSl2.FundamentalMatrix

variable {k : Type*} [Field k]

/-- `H K = K H`. -/
theorem H_mul_K (q : k) :
    (!![1, 0; 0, -1] * !![q, 0; 0, q⁻¹] : Matrix (Fin 2) (Fin 2) k) =
      !![q, 0; 0, q⁻¹] * !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `H K⁻¹ = K⁻¹ H`. -/
theorem H_mul_Kinv (q : k) :
    (!![1, 0; 0, -1] * !![q⁻¹, 0; 0, q] : Matrix (Fin 2) (Fin 2) k) =
      !![q⁻¹, 0; 0, q] * !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `H E - E H = 2 E`. -/
theorem H_mul_E_sub :
    (!![1, 0; 0, -1] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, -1] :
      Matrix (Fin 2) (Fin 2) k) = (2 : k) • !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- `H F - F H = -2 F`. -/
theorem H_mul_F_sub :
    (!![1, 0; 0, -1] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![1, 0; 0, -1] :
      Matrix (Fin 2) (Fin 2) k) = (-2 : k) • !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- `K K⁻¹ = 1`. -/
theorem K_mul_Kinv {q : k} (hq : q ≠ 0) :
    (!![q, 0; 0, q⁻¹] * !![q⁻¹, 0; 0, q] : Matrix (Fin 2) (Fin 2) k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq]

/-- `K⁻¹ K = 1`. -/
theorem Kinv_mul_K {q : k} (hq : q ≠ 0) :
    (!![q⁻¹, 0; 0, q] * !![q, 0; 0, q⁻¹] : Matrix (Fin 2) (Fin 2) k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hq]

/-- `K E K⁻¹ = q² E`. -/
theorem K_mul_E_mul_Kinv (q : k) :
    (!![q, 0; 0, q⁻¹] * !![0, 1; 0, 0] * !![q⁻¹, 0; 0, q] : Matrix (Fin 2) (Fin 2) k) =
      (q ^ 2) • !![0, 1; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]

/-- `K F K⁻¹ = q⁻² F`. -/
theorem K_mul_F_mul_Kinv (q : k) :
    (!![q, 0; 0, q⁻¹] * !![0, 0; 1, 0] * !![q⁻¹, 0; 0, q] : Matrix (Fin 2) (Fin 2) k) =
      (q⁻¹ ^ 2) • !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]

/-- For `q ≠ 0` with `q ^ 2 ≠ 1` the difference `q - q⁻¹` is not zero. -/
theorem sub_inv_ne_zero {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq2
  field_simp at h
  linear_combination h

/-- `E F - F E = (q - q⁻¹)⁻¹ (K - K⁻¹)`, for `q ^ 2 ≠ 1`. -/
theorem E_mul_F_sub {q : k} (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    (!![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] :
      Matrix (Fin 2) (Fin 2) k) = (q - q⁻¹)⁻¹ • (!![q, 0; 0, q⁻¹] - !![q⁻¹, 0; 0, q]) := by
  have h := sub_inv_ne_zero hq hq2
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring

/-- `E ^ r = 0` for `r ≥ 2`. -/
theorem E_pow {r : ℕ} (hr : 2 ≤ r) : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) ^ r = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [pow_add, h, zero_mul]

/-- `F ^ r = 0` for `r ≥ 2`. -/
theorem F_pow {r : ℕ} (hr : 2 ≤ r) : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) ^ r = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [pow_add, h, zero_mul]

end QuantumSl2.FundamentalMatrix
