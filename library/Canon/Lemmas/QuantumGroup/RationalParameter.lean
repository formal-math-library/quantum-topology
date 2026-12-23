/-
The rational number `2` as a generic parameter of a quantum group.
-/
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# The parameter `2` over the rationals is generic

Values of a quantum group construction are tested over `ℚ` at `s = 2`; the parameter of the
quantum group is then a nonzero integer power `v = s ^ D`.

* `QuantumGroup.rat_two_zpow_pow_ne_one`: a nonzero integer power of `2` is not a root of unity.
-/

namespace QuantumGroup

/-- Over the rationals, a nonzero integer power of `2` is not a root of unity: at `s = 2` the
parameter `v = s ^ D` of a quantum group is generic. -/
theorem rat_two_zpow_pow_ne_one {D : ℤ} (hD : D ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ((Units.mk0 (2 : ℚ) two_ne_zero) ^ D) ^ n ≠ 1 := by
  intro h
  have h1 : (2 : ℚ) ^ (D * (n : ℤ)) = 1 := by
    have := congrArg Units.val h
    rwa [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one,
      ← zpow_natCast, ← zpow_mul] at this
  have h2 := (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hD h3
  · exact hn (by exact_mod_cast h3)

end QuantumGroup
