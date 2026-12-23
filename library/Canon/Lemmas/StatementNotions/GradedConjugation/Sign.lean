import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The sign character of the group of two elements
-/

namespace HigherFusion.SignCharacter

/-- The group of two elements. -/
abbrev G₂ : Type := Multiplicative (ZMod 2)

/-- The element of order two. -/
def s : G₂ := Multiplicative.ofAdd 1

/-- The sign character. -/
noncomputable def sign : G₂ →* ℂˣ where
  toFun g := (-1) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    refine Units.ext ?_
    rw [toAdd_mul, ZMod.val_add, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem sign_s_ne_one : sign s ≠ 1 := fun e => by
  have h1 := congrArg Units.val e
  norm_num [sign, s, ZMod.val_one] at h1

theorem sign_ne_one : sign ≠ 1 := fun e => sign_s_ne_one (DFunLike.congr_fun e s)

end HigherFusion.SignCharacter
