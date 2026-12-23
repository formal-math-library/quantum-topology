import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PrintedTrefoil

/-- The printed formula for the colored Jones function `J_K(n)` of the right trefoil, at a
parameter `t` standing for `q^{1/4}`: `J_K(n) = q^{1/2 - n/2} / (1 - q⁻¹) · ∑_{k=0}^{n-1} q^{-kn}
(1 - q^{-n})(1 - q^{1-n}) ⋯ (1 - q^{k-n})`, each power `q^e` written `t ^ (4 e)`.
Junk value: where `t⁴ = 1` the division by `1 - q⁻¹ = 0` gives `0` (Lean's `x / 0 = 0`); the
print has `q` an indeterminate.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §1.1, p. 1254 (pdf p. 2).

Catalogue: none; auxiliary to qt-con-the-function-j-from-the-diagonal-restriction-of-tr-q. -/
def rightTrefoil {K : Type*} [Field K] (t : K) (n : ℕ) : K :=
  t ^ (2 - 2 * (n : ℤ)) / (1 - t ^ (-4 : ℤ)) *
    ∑ k ∈ Finset.range n, t ^ (-(4 * ((k : ℤ) * n))) *
      ∏ j ∈ Finset.range (k + 1), (1 - t ^ (4 * ((j : ℤ) - n)))

/-- The printed formula at `n = 2`: `J_K(2) = (q^{1/2} + q^{-1/2}) (q⁻¹ + q⁻³ - q⁻⁴)`, in the
parameter `t = q^{1/4}`, wherever `t ≠ 0` and `t⁴ ≠ 1`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §1.1, p. 1254 (pdf p. 2).

Catalogue: none; auxiliary to qt-con-the-function-j-from-the-diagonal-restriction-of-tr-q. -/
theorem rightTrefoil_two {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (h4 : t ^ 4 ≠ 1) :
    rightTrefoil t 2 =
      (t ^ (2 : ℤ) + t ^ (-2 : ℤ)) * (t ^ (-4 : ℤ) + t ^ (-12 : ℤ) - t ^ (-16 : ℤ)) := by
  have h4' : t ^ 4 - 1 ≠ 0 := sub_ne_zero.2 h4
  simp only [rightTrefoil, Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero]
  push_cast
  norm_num [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The variable `X` of `RatFunc ℚ` has `X⁴ ≠ 1`: it is no root of unity.

Catalogue: none; auxiliary to qt-con-the-function-j-from-the-diagonal-restriction-of-tr-q. -/
theorem ratFuncX_pow_four_ne_one : (RatFunc.X : RatFunc ℚ) ^ 4 ≠ 1 := by
  intro h
  have hp : (Polynomial.X : Polynomial ℚ) ^ 4 = 1 := by
    apply RatFunc.algebraMap_injective ℚ
    simpa [RatFunc.algebraMap_X] using h
  have hd := congrArg Polynomial.natDegree hp
  simp at hd

end PrintedTrefoil

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
