/-
Powers of a complex root of unity indexed by residue classes.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Powers of a root of unity indexed by residue classes

For a complex number `κ` with `κ ^ n = 1`, the power `κ ^ a` depends only on the class of `a`
modulo `n`.  `TensorCat.Sixteen.rootPow κ a` is this power for `a : ZMod n`; it is additive in
`a` (`rootPow_add`), so that identities between products of powers of `κ` follow from identities
between exponents in `ZMod n`, which can be decided.
-/

namespace TensorCat.Sixteen

variable {n : ℕ} {κ : ℂ}

/-- The power `κ ^ a` of a complex number for a residue class `a` modulo `n`, computed on the
representative of `a` in `0, …, n - 1`. -/
noncomputable def rootPow (κ : ℂ) (a : ZMod n) : ℂ :=
  κ ^ a.val

/-- For `κ ^ n = 1` the power `κ ^ m` depends only on `m` modulo `n`. -/
theorem pow_mod_of_pow_eq_one (h : κ ^ n = 1) (m : ℕ) : κ ^ (m % n) = κ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, h, one_pow, mul_one]

/-- The power of a root of unity at the class of a natural number. -/
theorem rootPow_natCast [NeZero n] (h : κ ^ n = 1) (m : ℕ) : rootPow κ (m : ZMod n) = κ ^ m := by
  rw [rootPow, ZMod.val_natCast, pow_mod_of_pow_eq_one h]

/-- The power of a root of unity at the class `0` is `1`. -/
theorem rootPow_zero [NeZero n] : rootPow κ (0 : ZMod n) = 1 := by
  rw [rootPow, ZMod.val_zero, pow_zero]

/-- The powers of a root of unity are additive in the exponent. -/
theorem rootPow_add [NeZero n] (h : κ ^ n = 1) (a b : ZMod n) :
    rootPow κ (a + b) = rootPow κ a * rootPow κ b := by
  rw [rootPow, rootPow, rootPow, ZMod.val_add, pow_mod_of_pow_eq_one h, pow_add]

/-- The powers of a non-zero complex number are non-zero. -/
theorem rootPow_ne_zero (h : κ ≠ 0) (a : ZMod n) : rootPow κ a ≠ 0 :=
  pow_ne_zero _ h

/-- The power of a root of unity at the opposite class is the inverse. -/
theorem rootPow_neg [NeZero n] (h : κ ^ n = 1) (a : ZMod n) :
    rootPow κ (-a) = (rootPow κ a)⁻¹ := by
  have h0 : κ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at h
    exact zero_ne_one h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rootPow_add h, neg_add_cancel, rootPow_zero]

/-- The powers of a complex number of absolute value one have absolute value one. -/
theorem norm_rootPow (h : ‖κ‖ = 1) (a : ZMod n) : ‖rootPow κ a‖ = 1 := by
  rw [rootPow, Complex.norm_pow, h, one_pow]

end TensorCat.Sixteen
