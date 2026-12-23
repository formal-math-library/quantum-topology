/-
The cyclotomic field `ℚ[A]/(φ_{2p}(A))` in which the invariants of Witten, Reshetikhin and Turaev
of the level `p = 2r` lie.
-/
import Canon.Lemmas.WRT.TracePresentation

/-!
# The cyclotomic field of the level `p = 2r`

The ring `ℚ[A]/(φ_{2p}(A))`, `p = 2r`, is `AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)`.  For
`r ≥ 1` it is a field, and the class of the variable is a primitive `4r`-th root of unity.

## Main results

* `WRT.isPrimitiveRoot_root`: the class of the variable is a primitive `4r`-th root of unity.
* `WRT.root_pow_four_three`: at `p = 6` the class `A` of the variable satisfies
  `A ^ 4 - A ^ 2 + 1 = 0`.
* `WRT.neg_sq_sub_inv_sq_three`: hence `-A ^ 2 - A ^ (-2) = -1` there.
-/

open Polynomial

namespace WRT

/-- The generator of `ℚ[A]/(φ_{2p}(A))`, `p = 2r ≥ 2`, is a primitive `4r`-th root of unity. -/
theorem isPrimitiveRoot_root {r : ℕ} (hr : 0 < r) :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  have : NeZero ((4 * r : ℕ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨Nat.cast_ne_zero.2 (by omega)⟩
  exact Polynomial.isRoot_cyclotomic_iff.1 (isRoot_cyclotomic_root r)

/-- A unit of `ℚ[A]/(φ_{2p}(A))`, `p = 2r ≥ 2`, whose value is the generator is a primitive
`4r`-th root of unity. -/
theorem isPrimitiveRoot_of_eq_root {r : ℕ} (hr : 0 < r)
    (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ)
    (hA : (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _) :
    IsPrimitiveRoot (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) := by
  rw [hA]
  exact isPrimitiveRoot_root hr

/-- In `ℚ[A]/(φ_{12}(A))` the generator satisfies `A ^ 4 - A ^ 2 + 1 = 0`. -/
theorem root_pow_four_three :
    AdjoinRoot.root (cyclotomic (2 * (2 * 3)) ℚ) ^ 4 -
      AdjoinRoot.root (cyclotomic (2 * (2 * 3)) ℚ) ^ 2 + 1 = 0 := by
  have h := isRoot_cyclotomic_root 3
  have h12 : cyclotomic (4 * 3) (AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ)) =
      expand (AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ)) 2 (X ^ 2 - X + 1) := by
    rw [← cyclotomic_six, cyclotomic_expand_eq_cyclotomic Nat.prime_two (by norm_num)]
  rw [h12, IsRoot.def] at h
  simpa [expand_eval, ← pow_mul] using h

/-- At the level `p = 6` a circle has the value `-A ^ 2 - A ^ (-2) = -1` in the field
`ℚ[A]/(φ_{12}(A))`. -/
theorem neg_sq_sub_inv_sq_three (A : (AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ))ˣ)
    (hA : (A : AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ)) = AdjoinRoot.root _) :
    -((A ^ 2 : (AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ))ˣ) :
      AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ)) -
        ((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ))ˣ) = -1 := by
  have h := root_pow_four_three
  have hinv : (((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ))ˣ) :
      AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ)) =
        1 - AdjoinRoot.root (cyclotomic (2 * (2 * 3)) ℚ) ^ 2 :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [Units.val_pow_eq_pow_val, hA]
      linear_combination (-1 : AdjoinRoot (cyclotomic (2 * (2 * 3)) ℚ)) * h)
  rw [hinv, Units.val_pow_eq_pow_val, hA]
  ring

end WRT
