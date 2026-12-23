/-
Sums of powers of roots of unity.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Sums of powers of a root of unity

For a root of unity `z` whose order is prime to `ℓ` the sum `1 + z + ⋯ + z ^ (ℓ - 1)` divides `ℓ` in
the algebraic integers.

* `StatementNotions.SmallHopf.exists_sum_pow_mul_eq`
-/

namespace StatementNotions.SmallHopf

/-- **The sum of `ℓ` powers of a root of unity of order prime to `ℓ` divides `ℓ`.** -/
theorem exists_sum_pow_mul_eq {z : ℂ} {m ℓ : ℕ} (hm : 0 < m) (hz : z ^ m = 1) (hℓ : m.Coprime ℓ) :
    ∃ b : ℂ, IsIntegral ℤ b ∧ (∑ j ∈ Finset.range ℓ, z ^ j) * b = ℓ := by
  obtain rfl | h := eq_or_ne z 1
  · exact ⟨1, isIntegral_one, by simp⟩
  let ζ : integralClosure ℤ ℂ := ⟨z, .of_pow hm (hz ▸ isIntegral_one)⟩
  have hζ : ζ ^ m = 1 := Subtype.ext hz
  have h₀ := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hζ⟩)
  have h₁ : orderOf ζ ≠ 1 := fun e ↦ h (congrArg Subtype.val (orderOf_eq_one_iff.1 e))
  obtain ⟨u, hu⟩ := (IsPrimitiveRoot.orderOf ζ).geom_sum_isUnit (by lia)
    (hℓ.symm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hζ))
  refine ⟨ℓ * (u⁻¹ : (integralClosure ℤ ℂ)ˣ).1, .mul (isIntegral_natCast ℓ) u⁻¹.1.2, ?_⟩
  have e : (∑ j ∈ Finset.range ℓ, z ^ j) = (u : integralClosure ℤ ℂ) := by
    rw [hu]
    simp [ζ]
  rw [e, mul_left_comm, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, mul_one]

end StatementNotions.SmallHopf
