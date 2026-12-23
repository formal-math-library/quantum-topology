/-
Lusztig's parameter `v = q⁻¹` of the field `ℚ(q)` is not a root of unity.
-/
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# Lusztig's parameter is not a root of unity

Lusztig's algebra `f` is taken over `ℚ(q)`, and its generators correspond to those of the positive
part of the quantum group at the parameter `v = q⁻¹`.  This parameter is the inverse of an
indeterminate, so no positive power of it is `1`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

/-- Lusztig's parameter `v = q⁻¹` is not a root of unity. -/
theorem inv_mk0_X_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ ^ n ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ)) h
  simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one,
    inv_pow, inv_eq_one] at h1
  exact LusztigFree.X_pow_ne_one hn h1

end LusztigAlgebraB

end QuantumGroup
