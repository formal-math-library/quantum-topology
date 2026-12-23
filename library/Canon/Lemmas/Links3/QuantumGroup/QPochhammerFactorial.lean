import Canon.Algebra.BigOperators.QPochhammer
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.LinearCombination

/-!
# The q-Pochhammer symbol and the quantum factorial

For a unit `v` of a commutative ring the symbol `(v ^ 2; v ^ 2)_n` is the quantum factorial `[n]_v!`
up to the factor `(1 - v ^ 2) ^ n` and a power of `v`.
-/

namespace QuantumGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- `1 - v ^ (2 n + 2) = v ^ n (1 - v ^ 2) [n + 1]`. -/
theorem one_sub_sq_pow_succ (n : ℕ) :
    1 - ((v : R) ^ 2) ^ (n + 1) = (v : R) ^ n * (1 - (v : R) ^ 2) * qInt v ((n : ℤ) + 1) := by
  have h := sub_inv_mul_qInt v ((n : ℤ) + 1)
  have h1 : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := v.mul_inv
  have h2 : ((v ^ ((n : ℤ) + 1) : Rˣ) : R) = (v : R) ^ (n + 1) := by norm_cast
  have h3 : (v : R) ^ (n + 1) * ((v ^ (-((n : ℤ) + 1)) : Rˣ) : R) = 1 := by
    rw [← h2, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [h2] at h
  linear_combination (v : R) ^ (n + 1) * h - h3 + (v : R) ^ n * qInt v ((n : ℤ) + 1) * h1

/-- `(v ^ 2; v ^ 2)_n = v ^ (n (n - 1) / 2) (1 - v ^ 2) ^ n [n]!`. -/
theorem qPochhammerSelf_sq (n : ℕ) :
    qPochhammerSelf ((v : R) ^ 2) n =
      (v : R) ^ n.choose 2 * (1 - (v : R) ^ 2) ^ n * qFactorial v n := by
  induction n with
  | zero => simp [qPochhammerSelf, qFactorial]
  | succ n ih =>
    have h : qFactorial v (n + 1) = qFactorial v n * qInt v ((n : ℤ) + 1) :=
      Finset.prod_range_succ _ _
    rw [qPochhammerSelf, Finset.prod_Icc_succ_top (by omega), ← qPochhammerSelf, ih,
      one_sub_sq_pow_succ, h, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_succ]
    ring

end QuantumGroup
