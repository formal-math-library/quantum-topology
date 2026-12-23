/-
The level of the theory at a parameter, and the Kirby colour of that level.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Lemmas.WRT.ChebyshevSum

/-!
# The level read off the parameter

`QuantumRep.OperatorSpace.level A` is the order of `A ^ 4`.  This file computes it:

* `QuantumRep.level_of_isPrimitiveRoot_four_mul`: the level is `r` at a primitive `4r`-th root
  of unity;
* `QuantumRep.level_of_isPrimitiveRoot_two_mul`: it is also `r` at a primitive `2r`-th root of
  unity with `r` odd, the parameter of the SO(3) theory.

It also computes the Kirby colour `WRT.kirbyColor A (level A)`, which the surgery bracket uses,
at the level three:

* `QuantumRep.kirbyColor_level_of_isPrimitiveRoot_twelve`: the colour is `1 - X` at a primitive
  twelfth root of unity.
-/

namespace QuantumRep

open OperatorSpace (level)

/-- The fourth power of an element of order `4 n` has order `n`. -/
theorem orderOf_pow_four_of_orderOf_eq_four_mul {G : Type*} [Monoid G] {x : G} {n : ℕ}
    (h : orderOf x = 4 * n) : orderOf (x ^ 4) = n := by
  rw [orderOf_pow' x (by norm_num), h, Nat.gcd_mul_right_left,
    Nat.mul_div_cancel_left n (by norm_num)]

/-- The fourth power of an element of order `2 n`, with `n` odd, has order `n`. -/
theorem orderOf_pow_four_of_orderOf_eq_two_mul {G : Type*} [Monoid G] {x : G} {n : ℕ}
    (h : orderOf x = 2 * n) (hn : Odd n) : orderOf (x ^ 4) = n := by
  have hg : Nat.gcd (2 * n) 4 = 2 := by
    rw [show 4 = 2 * 2 from rfl, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hn.coprime_two_right]
  rw [orderOf_pow' x (by norm_num), h, hg, Nat.mul_div_cancel_left n (by norm_num)]

/-- If `A` has order `4r`, the level of `A` is `r`. -/
theorem level_of_orderOf_eq_four_mul {A : ℂˣ} {r : ℕ} (h : orderOf A = 4 * r) : level A = r :=
  orderOf_pow_four_of_orderOf_eq_four_mul h

/-- If `A` has order `2r` with `r` odd, the level of `A` is `r`. -/
theorem level_of_orderOf_eq_two_mul {A : ℂˣ} {r : ℕ} (h : orderOf A = 2 * r) (hr : Odd r) :
    level A = r :=
  orderOf_pow_four_of_orderOf_eq_two_mul h hr

/-- At a primitive `4r`-th root of unity the level is `r`. -/
theorem level_of_isPrimitiveRoot_four_mul {A : ℂˣ} {r : ℕ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r)) :
    level A = r :=
  level_of_orderOf_eq_four_mul (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm

/-- At a primitive `2r`-th root of unity with `r` odd, the parameter of the SO(3) theory, the
level is `r`. -/
theorem level_of_isPrimitiveRoot_two_mul {A : ℂˣ} {r : ℕ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) (hr : Odd r) : level A = r :=
  level_of_orderOf_eq_two_mul (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm hr

open Polynomial

/-- At a primitive twelfth root of unity `A`, the level is `3`, a loop has the value `-1` and
the Kirby colour is `1 - X`. -/
theorem kirbyColor_level_of_isPrimitiveRoot_twelve {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) 12) :
    WRT.kirbyColor A (level A) = 1 - X := by
  rw [level_of_isPrimitiveRoot_four_mul (r := 3) (by simpa using hA)]
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have h6 : (A : ℂ) ^ 6 = -1 :=
    WRT.pow_two_mul_eq_neg_one (r := 3) (by simpa using hA) (by norm_num)
  have h4 : (A : ℂ) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hcyc : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
    have hfac : ((A : ℂ) ^ 2 + 1) * ((A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exfalso
      apply h4
      have : (A : ℂ) ^ 2 = -1 := by linear_combination h
      calc (A : ℂ) ^ 4 = ((A : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [this]; norm_num
    · exact h
  have hloop : -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ) = -1 := by
    have e : -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)
        = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by simp
    rw [e]
    have hB2 : (A : ℂ) ^ 2 * ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
    linear_combination (-((A⁻¹ : ℂˣ) : ℂ) ^ 2) * hcyc + ((A : ℂ) ^ 2 - 1) * hB2
  simp only [WRT.kirbyColor, show 3 - 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, hloop]
  simp [sub_eq_add_neg]

end QuantumRep
