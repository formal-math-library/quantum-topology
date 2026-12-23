/-
The level `r = 5` of the surgery formula for a knot: the arithmetic of `exp(πi/10)` and the
coloured Jones polynomial of colour `3` of the right-handed trefoil.
-/
import Canon.Lemmas.WRT.KnotSurgeryTools

/-!
# The surgery formula for `SO(3)` at the level `5`

At `r = 5` the surgery formula for the quantum `SO(3)` invariant has the two colours `1` and
`3`, and all its ingredients are polynomials in `x = exp(πi/10)`, a root of unity of order `20`:
the variable of the Kauffman bracket is `A = -x`, the quantum integer `[3]` is `x⁴ + 1 - x⁶`, the
twist of the colour `3` is `x⁸` and `q⁻¹ = -x⁶`.  This file evaluates the coloured Jones
polynomials of colour `3` of the two trefoils at `A` and proves the identity behind the value of
the formula on the right-handed trefoil with framing `1`.

## Main results

* `WRT.exp_pi_div_ten_pow`: `x¹⁰ = -1` and `x` is a root of `z⁸ - z⁶ + z⁴ - z² + 1`.
* `WRT.coe_wittenRoot_five_zpow`: the integer powers of `A`, with the exponent reduced modulo
  `20`.
* `WRT.eval₂_wittenRoot_five_trefoil`: the values at `A` of the polynomials of colour `3` of
  the right-handed and of the left-handed trefoil.
* `WRT.so3_five_trefoil_arith`: the quotient of the formula on the right-handed trefoil is
  `1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)`, and on the left-handed trefoil it is another number.
-/

open Complex LaurentPolynomial
open scoped Real

namespace WRT

section Five

/-- The number `x = exp(πi/10)` has `x¹⁰ = -1` and is a root of the twentieth cyclotomic
polynomial `z⁸ - z⁶ + z⁴ - z² + 1`. -/
theorem exp_pi_div_ten_pow :
    cexp (π * I / (2 * (5 : ℕ))) ^ 10 = -1 ∧
      cexp (π * I / (2 * (5 : ℕ))) ^ 8 - cexp (π * I / (2 * (5 : ℕ))) ^ 6
        + cexp (π * I / (2 * (5 : ℕ))) ^ 4 - cexp (π * I / (2 * (5 : ℕ))) ^ 2 + 1 = 0 := by
  have h5 : cexp (π * I / (2 * (5 : ℕ))) ^ 5 = I := exp_pi_div_two_mul_pow 5 (by norm_num)
  have hA : IsPrimitiveRoot (-cexp (π * I / (2 * (5 : ℕ)))) (4 * 5) :=
    isPrimitiveRoot_neg_exp (r := 5) (by norm_num)
  generalize cexp (π * I / (2 * (5 : ℕ))) = x at h5 hA ⊢
  have h10 : x ^ 10 = -1 := by
    rw [show x ^ 10 = (x ^ 5) ^ 2 by ring, h5, I_sq]
  have h4 : x ^ 4 ≠ 1 := by
    have := hA.pow_ne_one_of_pos_of_lt (by norm_num : 4 ≠ 0) (by norm_num : 4 < 4 * 5)
    rwa [show (-x) ^ 4 = x ^ 4 by ring] at this
  refine ⟨h10, ?_⟩
  have hne : x ^ 2 + 1 ≠ 0 := by
    intro h
    apply h4
    linear_combination (x ^ 2 - 1) * h
  apply mul_left_cancel₀ hne
  linear_combination h10

/-- The integer powers of `A = -exp(πi/10)`, a root of unity of order `20`: the exponent may be
reduced modulo `20`. -/
theorem coe_wittenRoot_five_zpow (k : ℤ) :
    ((wittenRoot 5 ^ k : ℂˣ) : ℂ) = (-cexp (π * I / (2 * (5 : ℕ)))) ^ (k % 20).toNat := by
  have hA : IsPrimitiveRoot ((wittenRoot 5 : ℂˣ) : ℂ) (4 * 5) :=
    isPrimitiveRoot_neg_exp (r := 5) (by norm_num)
  have hA' : wittenRoot 5 ^ 20 = 1 := Units.ext (by simpa using hA.pow_eq_one)
  have h0 : 0 ≤ k % 20 := Int.emod_nonneg _ (by norm_num)
  have hk : wittenRoot 5 ^ k = wittenRoot 5 ^ (k % 20).toNat := by
    conv_lhs =>
      rw [← Int.emod_add_mul_ediv k 20, zpow_add, zpow_mul,
        show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, hA', one_zpow, mul_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, Nat.cast_ofNat]
  rw [hk, Units.val_pow_eq_pow_val]
  rfl

/-- The values at `A = -exp(πi/10)` of the coloured Jones polynomials of colour `3` of the
right-handed trefoil, `(A⁴ + 1 + A⁻⁴) (v² + v⁵ - v⁷ + v⁸ - v⁹ - v¹⁰ + v¹¹)` with `v = A⁻⁴`, and of
the left-handed trefoil, the same with `v = A⁴`: in terms of `x = exp(πi/10)` they are
`(x⁴ + 1 - x⁶) (x⁸ - x⁶ - x⁴)` and `(x⁴ + 1 - x⁶) (x⁶ + x⁴ - x²)`. -/
theorem eval₂_wittenRoot_five_trefoil :
    eval₂ (Int.castRingHom ℂ) (wittenRoot 5)
        ((T 4 + 1 + T (-4)) *
          (T (-8) + T (-20) - T (-28) + T (-32) - T (-36) - T (-40) + T (-44)))
      = (cexp (π * I / (2 * (5 : ℕ))) ^ 4 + 1 - cexp (π * I / (2 * (5 : ℕ))) ^ 6) *
        (cexp (π * I / (2 * (5 : ℕ))) ^ 8 - cexp (π * I / (2 * (5 : ℕ))) ^ 6
          - cexp (π * I / (2 * (5 : ℕ))) ^ 4) ∧
    eval₂ (Int.castRingHom ℂ) (wittenRoot 5)
        ((T 4 + 1 + T (-4)) * (T 8 + T 20 - T 28 + T 32 - T 36 - T 40 + T 44))
      = (cexp (π * I / (2 * (5 : ℕ))) ^ 4 + 1 - cexp (π * I / (2 * (5 : ℕ))) ^ 6) *
        (cexp (π * I / (2 * (5 : ℕ))) ^ 6 + cexp (π * I / (2 * (5 : ℕ))) ^ 4
          - cexp (π * I / (2 * (5 : ℕ))) ^ 2) := by
  obtain ⟨h10, -⟩ := exp_pi_div_ten_pow
  simp only [map_mul, map_add, map_sub, map_one, eval₂_T, coe_wittenRoot_five_zpow]
  generalize cexp (π * I / (2 * (5 : ℕ))) = x at h10 ⊢
  norm_num
  simp only [Int.reduceToNat]
  constructor
  · linear_combination (x ^ 22 + x ^ 14 - x ^ 12 + x ^ 6) * h10
  · linear_combination (-x ^ 22 + x ^ 18 + x ^ 12 - x ^ 8 + x ^ 2) * h10

/-- The quantum integer `[3]` at `q = exp(2πi/5)` is `x⁴ + 1 - x⁶` with `x = exp(πi/10)`. -/
theorem exp_pi_div_five_quantum_three :
    (cexp (π * I / (5 : ℕ)) ^ 3 - cexp (-(π * I / (5 : ℕ))) ^ 3) /
        (cexp (π * I / (5 : ℕ)) - cexp (-(π * I / (5 : ℕ))))
      = cexp (π * I / (2 * (5 : ℕ))) ^ 4 + 1 - cexp (π * I / (2 * (5 : ℕ))) ^ 6 := by
  obtain ⟨h10, -⟩ := exp_pi_div_ten_pow
  have hy : cexp (π * I / (5 : ℕ)) = cexp (π * I / (2 * (5 : ℕ))) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hy' : cexp (-(π * I / (5 : ℕ))) = -cexp (π * I / (2 * (5 : ℕ))) ^ 8 := by
    rw [Complex.exp_neg, hy]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -h10)
  rw [div_eq_iff (exp_sub_exp_neg_ne_zero (r := 5) (by norm_num)), hy, hy']
  generalize cexp (π * I / (2 * (5 : ℕ))) = x at h10 ⊢
  linear_combination (x ^ 14 - x ^ 2) * h10

/-- The inverse of `q = exp(2πi/5)` is `-x⁶` with `x = exp(πi/10)`. -/
theorem exp_two_pi_div_five_inv :
    (cexp (2 * π * I / 5))⁻¹ = -cexp (π * I / (2 * (5 : ℕ))) ^ 6 := by
  obtain ⟨h10, -⟩ := exp_pi_div_ten_pow
  have hq : cexp (2 * π * I / 5) = cexp (π * I / (2 * (5 : ℕ))) ^ 4 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hq]
  exact inv_eq_of_mul_eq_one_right (by linear_combination -h10)

/-- The arithmetic of the surgery formula for `SO(3)` at `r = 5` on the right-handed trefoil
with framing `1`, for a root `x` of the twentieth cyclotomic polynomial: with `[3] = x⁴ + 1 - x⁶`,
the twist `x⁸` of the colour `3` and `q⁻¹ = -x⁶`, the sum `1 + [3] x⁸ [3]` for the unknot is not
zero, the sum `1 + [3] x⁸ [3] (x⁸ - x⁶ - x⁴)` for the trefoil is
`1 + q⁻¹ (1 + q⁻¹) (1 - q⁻³)` times the sum for the unknot, and the sum
`1 + [3] x⁸ [3] (x⁶ + x⁴ - x²)` for the left-handed trefoil is not. -/
theorem so3_five_trefoil_arith {x : ℂ} (hΦ : x ^ 8 - x ^ 6 + x ^ 4 - x ^ 2 + 1 = 0) :
    1 + (x ^ 4 + 1 - x ^ 6) * (x ^ 8 * (x ^ 4 + 1 - x ^ 6)) ≠ 0 ∧
      1 + (x ^ 4 + 1 - x ^ 6) * (x ^ 8 * ((x ^ 4 + 1 - x ^ 6) * (x ^ 8 - x ^ 6 - x ^ 4))) =
        (1 + -x ^ 6 * (1 + -x ^ 6) * (1 - (-x ^ 6) ^ 3)) *
          (1 + (x ^ 4 + 1 - x ^ 6) * (x ^ 8 * (x ^ 4 + 1 - x ^ 6))) ∧
      1 + (x ^ 4 + 1 - x ^ 6) * (x ^ 8 * ((x ^ 4 + 1 - x ^ 6) * (x ^ 6 + x ^ 4 - x ^ 2))) ≠
        (1 + -x ^ 6 * (1 + -x ^ 6) * (1 - (-x ^ 6) ^ 3)) *
          (1 + (x ^ 4 + 1 - x ^ 6) * (x ^ 8 * (x ^ 4 + 1 - x ^ 6))) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · have h1 : (1 : ℂ) = 0 := by
      linear_combination (-(1 / 5) * x ^ 18 + (3 / 5) * x ^ 16 + (1 / 5) * x ^ 14
        - (4 / 5) * x ^ 12 - (3 / 5) * x ^ 10 - (2 / 5) * x ^ 8 + (1 / 5) * x ^ 6
        + (4 / 5) * x ^ 4 + (6 / 5) * x ^ 2 + (4 / 5)) * hΦ
        + ((1 / 5) * x ^ 6 - (2 / 5) * x ^ 4 - (2 / 5) * x ^ 2 + (1 / 5)) * h
    exact one_ne_zero h1
  · linear_combination (-x ^ 42 + x ^ 40 + x ^ 38 + 2 * x ^ 36 - x ^ 34 - 2 * x ^ 32
      - 3 * x ^ 30 - 2 * x ^ 28 + x ^ 24 + 3 * x ^ 22 + 4 * x ^ 20 + 2 * x ^ 18 - x ^ 16
      - 2 * x ^ 14 - 4 * x ^ 12 - x ^ 10 + x ^ 6) * hΦ
  · have h1 : (1 : ℂ) = 0 := by
      linear_combination ((2 / 5) * x ^ 48 - (4 / 5) * x ^ 46 + (1 / 5) * x ^ 44
        - (3 / 5) * x ^ 42 + x ^ 40 + (3 / 5) * x ^ 36 - (1 / 5) * x ^ 32 - (4 / 5) * x ^ 28
        - (1 / 5) * x ^ 26 - (7 / 5) * x ^ 24 + (7 / 5) * x ^ 22 + (7 / 5) * x ^ 20
        + (2 / 5) * x ^ 18 - (2 / 5) * x ^ 16 - (1 / 5) * x ^ 14 - x ^ 12 - (3 / 5) * x ^ 10
        - (1 / 5) * x ^ 8 + x ^ 2 + 1) * hΦ
        + ((2 / 5) * x ^ 6 - (2 / 5) * x ^ 4 + (1 / 5) * x ^ 2) * h
    exact one_ne_zero h1

end Five

end WRT
