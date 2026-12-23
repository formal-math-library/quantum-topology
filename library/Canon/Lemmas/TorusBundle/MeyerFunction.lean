/-
Rademacher's class function and Meyer's function as modified by Turaev.
-/
import Canon.Lemmas.TorusBundle.Rademacher

/-!
# Rademacher's `Ψ` and the modified Meyer function

The modified Meyer function `φ` has `3 φ(A) = Φ(A) - 3 sgn(c (a + d - 2))`.  Three times `φ` is
Rademacher's `Ψ` on all hyperbolic matrices, and exactly where `c = 0` or the trace is none of
`0`, `1`, `2` (`TorusBundle.rademacherPsi_eq_three_mul_meyer_iff`).  On all of `SL(2, ℤ)` the
function `φ` is not constant on conjugacy classes (`TorusBundle.exists_isConj_meyer`), while `Ψ`
is (`TorusBundle.rademacherPsi_conj`).
-/

open Matrix.SpecialLinearGroup (rademacherPhi rademacherPsi)
open scoped MatrixGroups

namespace TorusBundle

variable {φ : SL(2, ℤ) → ℚ}
  (hφ : ∀ A, 3 * φ A = rademacherPhi A - 3 * ((A 1 0 * (A 0 0 + A 1 1 - 2)).sign : ℚ))

include hφ

/-- Rademacher's `Ψ` is three times the modified Meyer function `φ` exactly where `c = 0` or the
trace `a + d` is none of `0`, `1`, `2`, so on all hyperbolic matrices. -/
theorem rademacherPsi_eq_three_mul_meyer_iff (A : SL(2, ℤ)) :
    rademacherPsi A = 3 * φ A ↔ A 1 0 = 0 ∨ A 0 0 + A 1 1 < 0 ∨ 2 < A 0 0 + A 1 1 := by
  have key (t : ℤ) : t.sign = (t - 2).sign ↔ t < 0 ∨ 2 < t := by
    rcases lt_trichotomy t 0 with h | rfl | h
    · simp [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (show t - 2 < 0 by omega), h]
    · decide
    · rw [Int.sign_eq_one_of_pos h, eq_comm, Int.sign_eq_one_iff_pos]
      omega
  rw [hφ, rademacherPsi_eq_rademacherPhi, sub_right_inj, mul_right_inj' three_ne_zero,
    Int.cast_inj, Int.sign_mul, Int.sign_mul, mul_eq_mul_left_iff, Int.sign_eq_zero_iff_zero,
    key, or_comm]

/-- The modified Meyer function is not constant on the conjugacy classes of `SL(2, ℤ)`, unlike
Rademacher's `Ψ`: it has the values `1 / 3` and `-2 / 3` on two conjugate matrices of trace `2`. -/
theorem exists_isConj_meyer : ∃ A B : SL(2, ℤ), IsConj A B ∧ φ A = 1 / 3 ∧ φ B = -2 / 3 := by
  refine ⟨⟨!![1, 1; 0, 1], by simp⟩, ⟨!![1, 0; -1, 1], by simp⟩,
    isConj_iff.2 ⟨ModularGroup.S, ?_⟩, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have h := hφ ⟨!![1, 1; 0, 1], by simp⟩
    simp [rademacherPhi] at h
    linarith
  · have h := hφ ⟨!![1, 0; -1, 1], by simp⟩
    simp [rademacherPhi, dedekindSum] at h
    linarith

end TorusBundle
