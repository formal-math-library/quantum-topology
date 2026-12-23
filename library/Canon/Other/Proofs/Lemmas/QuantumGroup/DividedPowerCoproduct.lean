import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Coproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegativeHalf.DividedPower
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Products and comultiplication of divided powers in `f`
-/

noncomputable section

open Finset
open scoped TensorProduct

namespace Canon.NegativeHalf

variable {I : Type*} {D : CartanDatum I}

lemma twist_dividedPower (i : I) (n : ℕ) :
    twist i (dividedPower (D := D) i n) =
      (((qVar ^ D.d i) ^ (-2 * (n : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • dividedPower i n := by
  rw [dividedPower, map_smul, map_pow, twist_theta, smul_pow, smul_smul, smul_smul,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast qVar (D.d i), ← zpow_mul, ← zpow_natCast, ← zpow_mul,
    D.dot_self, mul_comm (qFactorial _ _)⁻¹]
  congr 4
  ring

/-- `θ_i^(a) θ_i^(b) = [a + b, a]_i θ_i^(a + b)`. -/
lemma dividedPower_mul (i : I) (a b : ℕ) :
    dividedPower (D := D) i a * dividedPower i b =
      qBinom (qVar ^ D.d i) (a + b) a • dividedPower i (a + b) := by
  rw [dividedPower, dividedPower, dividedPower, smul_mul_smul_comm, ← pow_add, smul_smul]
  congr 1
  have h₁ := qFactorial_qVar_pow_ne_zero (D := D) i a
  have h₂ := qFactorial_qVar_pow_ne_zero (D := D) i b
  have h₃ := qFactorial_qVar_pow_ne_zero (D := D) i (a + b)
  field_simp
  linear_combination -qBinom_mul_qFactorial (qVar ^ D.d i) a b

/-- `r θ_i^(n) = Σ_{a + b = n} q_i ^ -(a b) θ_i^(a) ⊗ θ_i^(b)`. -/
theorem coproduct_dividedPower (i : I) (n : ℕ) :
    coproduct D (dividedPower i n) = ∑ p ∈ antidiagonal n,
      (((qVar ^ D.d i) ^ (-((p.1 : ℤ) * p.2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (dividedPower i p.1 ⊗ₜ[RatFunc ℚ] dividedPower i p.2) := by
  induction n with
  | zero => simp [dividedPower, qFactorial_zero]
  | succ n ih =>
    set u : (RatFunc ℚ)ˣ := qVar ^ D.d i
    refine smul_right_injective (NegativeHalf D ⊗[RatFunc ℚ] NegativeHalf D)
      (qNat_qVar_pow_ne_zero (D := D) i n) ?_
    show qNat u (n + 1) • _ = qNat u (n + 1) • _
    rw [← map_smul, ← theta_mul_dividedPower, coproduct_apply, map_mul, Module.End.mul_apply,
      ← coproduct_apply, ih, Finset.smul_sum]
    have hsplit : ∀ p ∈ antidiagonal (n + 1),
        qNat u (n + 1) • ((u ^ (-((p.1 : ℤ) * p.2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
            (dividedPower (D := D) i p.1 ⊗ₜ[RatFunc ℚ] dividedPower (D := D) i p.2) =
          (((u ^ ((p.2 : ℤ) - p.1 * p.2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qNat u p.1) •
              (dividedPower (D := D) i p.1 ⊗ₜ[RatFunc ℚ] dividedPower (D := D) i p.2) +
            (((u ^ (-(p.1 : ℤ) - p.1 * p.2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * qNat u p.2) •
              (dividedPower (D := D) i p.1 ⊗ₜ[RatFunc ℚ] dividedPower (D := D) i p.2) := by
      intro p hp
      rw [← mem_antidiagonal.1 hp, qNat_add, smul_smul, ← add_smul]
      congr 1
      simp only [sub_eq_add_neg, zpow_add, Units.val_mul]
      ring
    rw [Finset.sum_congr rfl hsplit, sum_add_distrib, Nat.sum_antidiagonal_succ,
      Nat.sum_antidiagonal_succ', qNat_zero]
    simp only [mul_zero, zero_smul, zero_add, map_sum, map_smul, coproductAction_theta,
      LinearMap.add_apply, leftFactor_tmul, rightGenerator_tmul, theta_mul_dividedPower,
      twist_dividedPower, smul_add, sum_add_distrib, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_smul]
    congr 1 <;> refine Finset.sum_congr rfl fun p _ => ?_
    · congr 3
      push_cast
      ring
    · rw [mul_left_comm, mul_comm (qNat _ _), ← Units.val_mul, ← zpow_add]
      congr 3
      push_cast
      ring

end Canon.NegativeHalf
