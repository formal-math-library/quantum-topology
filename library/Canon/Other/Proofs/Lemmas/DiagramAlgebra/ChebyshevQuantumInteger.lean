import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Chebyshev polynomials and quantum integers

The rescaled Chebyshev polynomial `S k` takes the value `[k + 1]` at `q + q⁻¹` and
`(-1) ^ k * [k + 1]` at `-(q + q⁻¹)`; over a field `[k]` vanishes only if `q ^ (2 * k) = 1`.
-/

namespace Canon

open Polynomial

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- `(q - q⁻¹) [n] = q ^ n - q⁻¹ ^ n`. -/
theorem sub_mul_qNat (n : ℕ) :
    ((q : R) - (q⁻¹ : Rˣ)) * qNat q n = (q : R) ^ n - ((q⁻¹ : Rˣ) : R) ^ n := by
  have hterm : ∀ j, j < n →
      ((q ^ ((n : ℤ) - 1 - 2 * j) : Rˣ) : R) = (q : R) ^ (n - 1 - j) * ((q⁻¹ : Rˣ) : R) ^ j := by
    intro j hj
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast q, inv_pow, ← zpow_natCast q j, ← zpow_neg, ← zpow_add]
    congr 2
    omega
  rw [qNat, Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_range.mp hj)]
  have := geom_sum₂_mul (((q⁻¹ : Rˣ) : R)) (q : R) n
  calc ((q : R) - (q⁻¹ : Rˣ)) * ∑ j ∈ Finset.range n, (q : R) ^ (n - 1 - j) * ((q⁻¹ : Rˣ) : R) ^ j
      = -((∑ j ∈ Finset.range n, ((q⁻¹ : Rˣ) : R) ^ j * (q : R) ^ (n - 1 - j)) *
          (((q⁻¹ : Rˣ) : R) - q)) := by
        simp only [mul_comm ((q : R) ^ (_ - 1 - _))]
        ring
    _ = _ := by rw [this]; ring

/-- The recursion `[n + 2] = (q + q⁻¹) [n + 1] - [n]`. -/
theorem qNat_add_two (n : ℕ) :
    qNat q (n + 2) = ((q : R) + (q⁻¹ : Rˣ)) * qNat q (n + 1) - qNat q n := by
  have h : ∀ m : ℕ, qNat q (m + 1) =
      ((q⁻¹ : Rˣ) : R) * qNat q m + ((q ^ (m : ℤ) : Rˣ) : R) := by
    intro m
    rw [qNat, Finset.sum_range_succ', qNat, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (by congr 2; push_cast; ring)
    rw [← Units.val_mul, ← zpow_neg_one q, ← zpow_add]
    congr 2
    push_cast
    ring
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have hpow : ((q ^ ((n + 1 : ℕ) : ℤ) : Rˣ) : R) = (q : R) * ((q ^ (n : ℤ) : Rˣ) : R) := by
    rw [← Units.val_mul, Nat.cast_succ, zpow_add_one, mul_comm]
  rw [h (n + 1), h n, hpow]
  linear_combination -qNat q n * hq

/-- `S k` at `q + q⁻¹` is the quantum integer `[k + 1]`. -/
theorem chebyshevS_eval_eq_qInt (k : ℕ) :
    (Chebyshev.S R k).eval ((q : R) + (q⁻¹ : Rˣ)) = qInt q (k + 1 : ℕ) := by
  have hq : ∀ m : ℕ, qInt q m = qNat q m := fun m => by simp [qInt]
  rw [hq]
  induction k using Nat.twoStepInduction with
  | zero => simp [qNat]
  | one => simp [qNat, Finset.sum_range_succ]
  | more k ih0 ih1 =>
    rw [Nat.cast_succ, Nat.cast_succ, add_assoc, one_add_one_eq_two, Chebyshev.S_add_two,
      eval_sub, eval_mul, eval_X, qNat_add_two, ← ih0]
    congr 2

/-- `S k` at `-(q + q⁻¹)` is `(-1) ^ k * [k + 1]`. -/
theorem chebyshevS_eval_neg_eq_qInt (k : ℕ) :
    (Chebyshev.S R k).eval (-((q : R) + (q⁻¹ : Rˣ))) = (-1) ^ k * qInt q (k + 1 : ℕ) := by
  rw [← chebyshevS_eval_eq_qInt]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Nat.cast_succ, Nat.cast_succ, add_assoc, one_add_one_eq_two, Chebyshev.S_add_two]
    simp only [eval_sub, eval_mul, eval_X]
    push_cast at ih1
    rw [ih0, ih1]
    ring

/-- Over a field, a positive quantum integer is non-zero unless `q ^ (2 * k) = 1`. -/
theorem qInt_ne_zero {K : Type*} [Field K] (q : Kˣ) {k : ℕ} (h : (q : K) ^ (2 * k) ≠ 1) :
    qInt q k ≠ 0 := by
  intro h0
  have h1 := sub_mul_qNat q k
  rw [show qNat q k = qInt q k by simp [qInt], h0, mul_zero, eq_comm, sub_eq_zero] at h1
  apply h
  calc (q : K) ^ (2 * k) = (q : K) ^ k * (q : K) ^ k := by rw [two_mul, pow_add]
    _ = ((q⁻¹ : Kˣ) : K) ^ k * (q : K) ^ k := by rw [← h1]
    _ = 1 := by rw [← mul_pow]; simp

end Canon
