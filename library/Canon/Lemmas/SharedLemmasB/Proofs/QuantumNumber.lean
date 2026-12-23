/-
The balanced and the unbalanced quantum integers determine each other.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Skein.Quantum.Integer

/-!
# Balanced and unbalanced quantum integers

For a unit `v` of a commutative ring, the balanced quantum integer `v^(n-1) + v^(n-3) + ⋯ + v^(1-n)`
is the unbalanced quantum integer `1 + a + ⋯ + a^(n-1)` at `a = v²`, multiplied by `v^(1-n)`.
-/

namespace SharedLemmasB

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The two balanced quantum integers agree on the natural numbers. -/
theorem qNat_eq_qInt (n : ℕ) : Canon.qNat v n = QuantumGroup.qInt v n := by
  rw [← QuantumGroup.otherQInt_eq, Canon.qInt, if_pos n.cast_nonneg, Int.natAbs_natCast]

/-- The balanced quantum integer at `v` is `v^(1-n)` times the unbalanced one at `v²`. -/
theorem qNat_eq_mul_quantumNat (n : ℕ) :
    Canon.qNat v n = ((v ^ (1 - n : ℤ) : Rˣ) : R) * quantumNat ((v : R) ^ 2) n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [qNat_eq_qInt, QuantumGroup.qInt, quantumNat]
  rw [qNat_eq_qInt, QuantumGroup.qInt, Int.sign_eq_one_of_pos (by exact_mod_cast hn), Int.cast_one,
    one_mul, Int.natAbs_natCast, quantumNat, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 2
  push_cast [Nat.sub_sub, Nat.cast_sub (show 1 + j ≤ n by omega)]
  ring

/-- The unbalanced quantum integer at `v²` is `v^(n-1)` times the balanced one at `v`. -/
theorem quantumNat_sq_eq_mul_qNat (n : ℕ) :
    quantumNat ((v : R) ^ 2) n = ((v ^ (n - 1 : ℤ) : Rˣ) : R) * Canon.qNat v n := by
  rw [qNat_eq_mul_quantumNat, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  simp

end SharedLemmasB
