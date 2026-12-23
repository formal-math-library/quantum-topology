/-
The field with nine elements, with a square root of `-1`.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot

/-!
# The field with nine elements

The ring `Skein.F9` is `𝔽₃[i]`, the integers modulo `3` with a square root `i` of `-1` adjoined.
In it `3 = 0`, and `Skein.F9.i` is a unit with `i² = -1` and `i⁻¹ = -i`.  With `r = i` the
parameter of a skein module is `q = r² = -1`, for which `q + q⁻¹ = 1` and `-(q² + q⁻²) = 1`.
-/

namespace Skein

open Polynomial in
/-- The field with nine elements `𝔽₃[i]`: the integers modulo `3` with a square root `i` of
`-1` adjoined.  In it `3 = 0`, and `i` is a unit with `i² = -1`. -/
abbrev F9 : Type :=
  AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])

namespace F9

open Polynomial

theorem three_eq_zero : (3 : F9) = 0 := by
  have h : (3 : ZMod 3) = 0 := by decide
  have h1 := congrArg (AdjoinRoot.of (X ^ 2 + 1 : (ZMod 3)[X])) h
  rw [map_ofNat, map_zero] at h1
  exact h1

theorem root_sq : (AdjoinRoot.root (X ^ 2 + 1 : (ZMod 3)[X])) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : (ZMod 3)[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  linear_combination h

instance : Nontrivial F9 :=
  AdjoinRoot.nontrivial _ (by
    have h : (X ^ 2 + 1 : (ZMod 3)[X]).degree = 2 := by
      rw [← C_1]
      exact degree_X_pow_add_C (by norm_num) 1
    rw [h]
    norm_num)

/-- The unit `i` of the field with nine elements; its inverse is `-i`. -/
noncomputable def i : F9ˣ :=
  ⟨AdjoinRoot.root _, -AdjoinRoot.root _, by linear_combination -root_sq,
    by linear_combination -root_sq⟩

theorem i_sq : ((i : F9ˣ) : F9) ^ 2 = -1 :=
  root_sq

end F9

end Skein
