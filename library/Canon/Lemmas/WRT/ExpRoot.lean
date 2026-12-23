/-
The roots of unity `exp (2 π i / r)`.
-/
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The roots of unity `exp (2 π i / r)`

For every natural number `r` the complex number `exp (2 π i / r)` has finite order: it is a
primitive `r`-th root of unity for `r ≠ 0`, and for `r = 0`, where the quotient is `0` by
convention, it is the number `1`.
-/

namespace Complex

/-- The complex number `exp (2 π i / r)` has finite order, for every natural number `r`. -/
theorem isOfFinOrder_exp_two_pi_mul_I_div (r : ℕ) :
    IsOfFinOrder (exp (2 * Real.pi * I / r)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact isOfFinOrder_iff_pow_eq_one.2
      ⟨r, hr, (isPrimitiveRoot_exp r hr.ne').pow_eq_one⟩

/-- The order of `exp (2 π i / r)` is `r`, for `r ≠ 0`. -/
theorem orderOf_exp_two_pi_mul_I_div {r : ℕ} (hr : r ≠ 0) :
    orderOf (exp (2 * Real.pi * I / r)) = r :=
  ((isPrimitiveRoot_exp r hr).eq_orderOf).symm

end Complex
