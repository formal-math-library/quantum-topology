/-
The unit `2` of the rational numbers is not a root of unity: its powers act differently on a
nonzero vector.
-/
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# The parameter `q = 2` over `ℚ`

Tests of modules of quantum groups use the field `ℚ` with the parameter `q = 2`, which is not
a root of unity.

* `QuantumGroup.val_mk0_two_zpow`: the powers of the unit `2` of `ℚ`.
* `QuantumGroup.eq_zero_of_two_zpow_smul_eq`: a vector of a rational vector space on which two
  different powers of `2` act alike is zero.
-/

namespace QuantumGroup

/-- The integer powers of the unit `2` of `ℚ` are the powers of the number `2`. -/
theorem val_mk0_two_zpow (n : ℤ) :
    ((Units.mk0 (2 : ℚ) two_ne_zero ^ n : ℚˣ) : ℚ) = (2 : ℚ) ^ n := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- A vector of a rational vector space on which two different powers of `2` act alike is
zero. -/
theorem eq_zero_of_two_zpow_smul_eq {M : Type*} [AddCommGroup M] [Module ℚ M] {m n : ℤ}
    (h : m ≠ n) {u : M}
    (hu : ((Units.mk0 (2 : ℚ) two_ne_zero ^ m : ℚˣ) : ℚ) • u =
      ((Units.mk0 (2 : ℚ) two_ne_zero ^ n : ℚˣ) : ℚ) • u) : u = 0 := by
  by_contra hne
  rw [val_mk0_two_zpow, val_mk0_two_zpow] at hu
  exact h (zpow_right_injective₀ (by norm_num) (by norm_num) (smul_left_injective ℚ hne hu))

end QuantumGroup
