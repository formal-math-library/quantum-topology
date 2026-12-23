/-
The SO(3) surgery formula on the unknot with framing `p`: lens spaces, Lickorish's formula, and
the roots of unity of order `10` and `14`.
-/
import Canon.Lemmas.WRT.SO3PairHopf
import Canon.Lemmas.WRT.PairDiagramExamples
import Canon.Lemmas.Kirby.SurgeryLensSpace
import Canon.Lemmas.Kirby.SurgeryExistence

/-!
# The `SO(3)` surgery formula on the unknot with framing `p`

Surgery on the unknot with framing `p ≠ 0` gives the lens space `L(|p|, 1)`, and the formula for
the `SO(3)` invariant gives on it the quotient `⟨(U_p, ω_N)⟩ / ⟨(U_±, ω_N)⟩` of the brackets of
two unknots coloured by the Kirby colour `ω_N = ∑_{i=0}^{(N-3)/2} ⟨e_i⟩ e_i`, the sign being that
of `p`.  This file evaluates the quotient: for every odd `N ≥ 3` at `A = exp(π i / N)`, by
Lickorish's formula, and in closed form for `p = ±2` at the roots of unity of order `10` and
`14`, the cases `N = 5` and `N = 7`.  At `N = 7` the Kirby colour has the three colours `e_0`,
`e_1`, `e_2`, with the twist factors `1`, `-ζ³` and `ζ⁸`.

## Main results

* `WRT.twistedColor_range_three`, `WRT.colouredStabilizer_range_three`: the Kirby colour with
  three terms and its bracket `1 + δ² μ_1^k + (δ² - 1)² μ_2^k` on the unknot with framing `k`.
* `WRT.colouredStabilizer_two_of_orderOf_eq_ten`: at a root of unity `ζ` of order `10` the
  unknot with framing `±2` has `[2] = ζ² + ζ⁻²` times the bracket of the unknot with framing
  `±1`, and `[2] ≠ 1`.
* `WRT.colouredStabilizer_of_orderOf_eq_fourteen`,
  `WRT.colouredStabilizer_two_of_orderOf_eq_fourteen`: at a root of unity `ζ` of order `14` the
  brackets of the unknots with framing `±1` are not zero, and the unknot with framing `±2` has
  `-[3] = -(ζ⁴ + 1 + ζ⁻⁴)` times the bracket of the unknot with framing `±1`.
* `WRT.multiBracketAt_hopf_of_orderOf_eq_fourteen`: the bracket of the Hopf diagram with `ω₇`
  twisted by `ε = ±1` on one component and the core with `k` twists on the other.
* `WRT.exists_isPairDiagram_lensSpace`: for `p ≠ 0` the round circle with the integer `p` as a
  surgery component presents a Hausdorff oriented smooth 3-manifold homeomorphic to the lens
  space `L(|p|, 1)`, with the empty link.
* `WRT.colouredStabilizer_half_div_sign`: Lickorish's formula for the quotient at
  `A = exp(π i / N)`.
-/

open Finset Complex Real Polynomial
open scoped Manifold ContDiff
open Metric Diagram

namespace WRT

section Three

variable {R : Type*} [CommRing R]

/-- The colour `∑_{i < 3} ⟨e_i⟩ μ_i^k e_i`, the Kirby colour `ω₇` with `k` full twists:
`1 + δ μ_1^k z + (δ² - 1) μ_2^k (z² - 1)` with the value `δ = -A ^ 2 - A ^ (-2)` of a circle. -/
theorem twistedColor_range_three (A : Rˣ) (k : ℤ) :
    twistedColor A (Finset.range 3) k =
      C (1 : R) + C ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        ((twistFactor A 1 ^ k : Rˣ) : R)) * X +
      C (((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 - 1) *
        ((twistFactor A 2 ^ k : Rˣ) : R)) * (X ^ 2 - 1) := by
  have h : twistedColor A (Finset.range 3) k = twistedColor A (Finset.range 2) k +
      C ((Chebyshev.S R 2).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) *
        ((twistFactor A 2 ^ k : Rˣ) : R)) * Chebyshev.S R 2 := by
    unfold twistedColor
    rw [Finset.sum_range_succ]
    rfl
  rw [h, twistedColor_range_two, neg_sq_sub_inv_sq, Chebyshev.S_two]
  simp

/-- The bracket of the unknot with framing `k` coloured by `1 + ⟨e_1⟩ e_1 + ⟨e_2⟩ e_2` is
`1 + δ² μ_1^k + (δ² - 1)² μ_2^k`, where `δ = -A² - A⁻²` is the value of a circle and `μ_1`, `μ_2`
are the twist factors of `e_1` and `e_2`. -/
theorem colouredStabilizer_range_three (A : Rˣ) (k : ℤ) :
    colouredStabilizer A (Finset.range 3) k =
      1 + (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 * ((twistFactor A 1 ^ k : Rˣ) : R) +
        ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 - 1) ^ 2 *
          ((twistFactor A 2 ^ k : Rˣ) : R) := by
  unfold colouredStabilizer
  rw [twistedColor_range_three, neg_sq_sub_inv_sq]
  simp
  ring

/-- The twist factor of the colour `e_2` is `μ_2 = A⁸`. -/
theorem coe_twistFactor_two (A : Rˣ) : ((twistFactor A 2 : Rˣ) : R) = (A : R) ^ 8 := by
  simp [twistFactor]

end Three

section Ten

variable {ζ : ℂˣ}

/-- The unknots with framing `2` and `-2` at `N = 5`: at a root of unity `ζ` of order `10` the
bracket of the unknot with framing `±2` coloured by `ω₅` is `[2] = ζ² + ζ⁻²` times the bracket of
the unknot with framing `±1` coloured by `ω₅`, and `[2]` is not `1`. -/
theorem colouredStabilizer_two_of_orderOf_eq_ten (h : orderOf ζ = 10) :
    colouredStabilizer ζ (Finset.range 2) 2 =
        ((ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) * colouredStabilizer ζ (Finset.range 2) 1 ∧
      colouredStabilizer ζ (Finset.range 2) (-2) =
        ((ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2) * colouredStabilizer ζ (Finset.range 2) (-1) ∧
      (ζ : ℂ) ^ 2 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 1 := by
  obtain ⟨e5, hΦ⟩ := pow_five_of_orderOf_eq_ten h
  obtain ⟨hδ, -, -, -⟩ := loop_of_orderOf_eq_ten h
  obtain ⟨hp, hn, -⟩ := colouredStabilizer_of_orderOf_eq_ten h
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 4 := by
    linear_combination (-(ζ : ℂ) ^ 4) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e5
  have hw2 : ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = -(ζ : ℂ) ^ 3 := by
    rw [hw]
    linear_combination ((ζ : ℂ) ^ 3) * e5
  have hμs : ((twistFactor ζ 1 ^ (2 : ℤ) : ℂˣ) : ℂ) = -(ζ : ℂ) := by
    rw [Units.val_zpow_eq_zpow_val, coe_twistFactor_one, zpow_ofNat]
    linear_combination (ζ : ℂ) * e5
  have hμsi : ((twistFactor ζ 1 ^ (-2 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 4 := by
    rw [Units.val_zpow_eq_zpow_val, coe_twistFactor_one, zpow_neg, zpow_ofNat]
    exact inv_eq_of_mul_eq_one_right (by linear_combination ((ζ : ℂ) ^ 5 - 1) * e5)
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, colouredStabilizer_range_two, hδ, hμs, hw2]
    linear_combination (-(ζ : ℂ) ^ 3 + (ζ : ℂ) + 1) * hΦ
  · rw [hn, colouredStabilizer_range_two, hδ, hμsi, hw2]
    linear_combination ((ζ : ℂ) ^ 6 - (ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 4 + (ζ : ℂ) + 1) * hΦ
  · rw [hw2]
    intro h1
    have hp10 : IsPrimitiveRoot (ζ : ℂ) 10 := isPrimitiveRoot_of_orderOf_eq h
    have hne : (ζ : ℂ) ≠ 1 := by
      have := hp10.pow_ne_one_of_pos_of_lt one_ne_zero (by norm_num : 1 < 10)
      rwa [pow_one] at this
    have h0 : ((ζ : ℂ) - 1) ^ 2 = 0 := by linear_combination (ζ : ℂ) * h1 + hΦ
    exact hne (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h0))

end Ten

section Fourteen

variable {ζ : ℂˣ}

/-- A root of unity `ζ` of order `14` has `ζ⁷ = -1` and is a root of the fourteenth cyclotomic
polynomial `z⁶ - z⁵ + z⁴ - z³ + z² - z + 1`. -/
theorem pow_seven_of_orderOf_eq_fourteen (h : orderOf ζ = 14) :
    (ζ : ℂ) ^ 7 = -1 ∧ (ζ : ℂ) ^ 6 - (ζ : ℂ) ^ 5 + (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2
      - (ζ : ℂ) + 1 = 0 := by
  have hp : IsPrimitiveRoot (ζ : ℂ) 14 := isPrimitiveRoot_of_orderOf_eq h
  have h14 : (ζ : ℂ) ^ 14 = 1 := hp.pow_eq_one
  have h7 : (ζ : ℂ) ^ 7 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : (ζ : ℂ) ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e7 : (ζ : ℂ) ^ 7 = -1 := by
    have h0 : ((ζ : ℂ) ^ 7 - 1) * ((ζ : ℂ) ^ 7 + 1) = 0 := by linear_combination h14
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h) h7
    · exact eq_neg_of_add_eq_zero_left h
  refine ⟨e7, ?_⟩
  have hne : (ζ : ℂ) + 1 ≠ 0 := by
    intro h
    apply h2
    rw [eq_neg_of_add_eq_zero_left h]
    norm_num
  apply mul_left_cancel₀ hne
  linear_combination e7

/-- At a root of unity `ζ` of order `14` the inverse of `ζ` is `-ζ⁶`, its square `-ζ⁵` and its
fourth power `-ζ³`; a circle has the value `-ζ² - ζ⁻² = ζ⁵ - ζ²`, whose square is
`ζ⁴ - ζ³ + 2`. -/
theorem loop_of_orderOf_eq_fourteen (h : orderOf ζ = 14) :
    ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 6 ∧ ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = -(ζ : ℂ) ^ 5 ∧
      ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4 = -(ζ : ℂ) ^ 3 ∧
      -(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = (ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 2 ∧
      ((ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 2) ^ 2 = (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 3 + 2 := by
  obtain ⟨e7, -⟩ := pow_seven_of_orderOf_eq_fourteen h
  have hzw : (ζ : ℂ) * ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by simp
  have hw : ((ζ⁻¹ : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 6 := by
    linear_combination (-(ζ : ℂ) ^ 6) * hzw + ((ζ⁻¹ : ℂˣ) : ℂ) * e7
  have hw2 : ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2 = -(ζ : ℂ) ^ 5 := by
    rw [hw]
    linear_combination ((ζ : ℂ) ^ 5) * e7
  refine ⟨hw, hw2, ?_, ?_, ?_⟩
  · rw [hw]
    linear_combination ((ζ : ℂ) ^ 17 - (ζ : ℂ) ^ 10 + (ζ : ℂ) ^ 3) * e7
  · rw [hw2]
    ring
  · linear_combination ((ζ : ℂ) ^ 3 - 2) * e7

/-- At a root of unity `ζ` of order `14` the twist factors of the colours `e_1` and `e_2` are
`μ_1 = -ζ³` and `μ_2 = ζ⁸ = -ζ`, with `μ_1⁻¹ = ζ⁴`, `μ_1² = ζ⁶`, `μ_1⁻² = -ζ`, `μ_2⁻¹ = ζ⁶`,
`μ_2² = ζ²` and `μ_2⁻² = -ζ⁵`. -/
theorem coe_twistFactor_zpow_of_orderOf_eq_fourteen (h : orderOf ζ = 14) :
    ((twistFactor ζ 1 ^ (-1 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 4 ∧
      ((twistFactor ζ 1 ^ (2 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 6 ∧
      ((twistFactor ζ 1 ^ (-2 : ℤ) : ℂˣ) : ℂ) = -(ζ : ℂ) ∧
      ((twistFactor ζ 2 : ℂˣ) : ℂ) = -(ζ : ℂ) ∧
      ((twistFactor ζ 2 ^ (-1 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 6 ∧
      ((twistFactor ζ 2 ^ (2 : ℤ) : ℂˣ) : ℂ) = (ζ : ℂ) ^ 2 ∧
      ((twistFactor ζ 2 ^ (-2 : ℤ) : ℂˣ) : ℂ) = -(ζ : ℂ) ^ 5 := by
  obtain ⟨e7, -⟩ := pow_seven_of_orderOf_eq_fourteen h
  have h2 : ((twistFactor ζ 2 : ℂˣ) : ℂ) = -(ζ : ℂ) := by
    rw [coe_twistFactor_two]
    linear_combination (ζ : ℂ) * e7
  refine ⟨?_, ?_, ?_, h2, ?_, ?_, ?_⟩
  · rw [zpow_neg_one, Units.val_inv_eq_inv_val, coe_twistFactor_one]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -e7)
  · rw [Units.val_zpow_eq_zpow_val, coe_twistFactor_one, zpow_ofNat]
    ring
  · rw [Units.val_zpow_eq_zpow_val, coe_twistFactor_one, zpow_neg, zpow_ofNat]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -e7)
  · rw [zpow_neg_one, Units.val_inv_eq_inv_val, h2]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -e7)
  · rw [Units.val_zpow_eq_zpow_val, h2, zpow_ofNat]
    ring
  · rw [Units.val_zpow_eq_zpow_val, h2, zpow_neg, zpow_ofNat]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -e7)

/-- At `N = 7` the Kirby colour is `ω₇ = 1 - [2] z + [3] (z² - 1)`, and at a root of unity `ζ` of
order `14` the brackets of the unknots with framing `1` and `-1` coloured by it are
`2 - 2ζ - ζ³ + ζ⁴ - ζ⁵` and `2ζ - ζ² + ζ³ - ζ⁴ + 2ζ⁵`; they are not zero. -/
theorem colouredStabilizer_of_orderOf_eq_fourteen (h : orderOf ζ = 14) :
    colouredStabilizer ζ (Finset.range 3) 1 =
        2 - 2 * (ζ : ℂ) - (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 5 ∧
      colouredStabilizer ζ (Finset.range 3) (-1) =
        2 * (ζ : ℂ) - (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 4 + 2 * (ζ : ℂ) ^ 5 ∧
      colouredStabilizer ζ (Finset.range 3) 1 ≠ 0 ∧
      colouredStabilizer ζ (Finset.range 3) (-1) ≠ 0 := by
  obtain ⟨e7, hΦ⟩ := pow_seven_of_orderOf_eq_fourteen h
  obtain ⟨-, hw2, -, hδ, hδ2⟩ := loop_of_orderOf_eq_fourteen h
  obtain ⟨hμ1i, -, -, hμ2, hμ2i, -, -⟩ := coe_twistFactor_zpow_of_orderOf_eq_fourteen h
  have hp : colouredStabilizer ζ (Finset.range 3) 1 =
      2 - 2 * (ζ : ℂ) - (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 5 := by
    rw [colouredStabilizer_range_three, hδ, hδ2, zpow_one, zpow_one, coe_twistFactor_one, hμ2]
    linear_combination (-(ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 2 - 1) * hΦ
  have hn : colouredStabilizer ζ (Finset.range 3) (-1) =
      2 * (ζ : ℂ) - (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 4 + 2 * (ζ : ℂ) ^ 5 := by
    rw [colouredStabilizer_range_three, hδ, hδ2, hμ1i, hμ2i]
    linear_combination ((ζ : ℂ) ^ 8 - (ζ : ℂ) ^ 7 - (ζ : ℂ) ^ 6 + (ζ : ℂ) ^ 5 + 2 * (ζ : ℂ) ^ 4
      - (ζ : ℂ) ^ 2 - (ζ : ℂ) + 1) * hΦ
  have hprod : (2 - 2 * (ζ : ℂ) - (ζ : ℂ) ^ 3 + (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 5) *
      (2 * (ζ : ℂ) - (ζ : ℂ) ^ 2 + (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 4 + 2 * (ζ : ℂ) ^ 5) *
      ((ζ : ℂ) ^ 2 - -(ζ : ℂ) ^ 5) ^ 2 = -7 := by
    linear_combination (-2 * (ζ : ℂ) ^ 14 + (ζ : ℂ) ^ 13 - (ζ : ℂ) ^ 12 - 5 * (ζ : ℂ) ^ 11
      - 3 * (ζ : ℂ) ^ 10 - (ζ : ℂ) ^ 9 - (ζ : ℂ) ^ 8 - 9 * (ζ : ℂ) ^ 7 - 2 * (ζ : ℂ) ^ 6
      + 4 * (ζ : ℂ) ^ 5 + 7 * (ζ : ℂ) + 7) * hΦ
  refine ⟨hp, hn, ?_, ?_⟩
  · rw [hp]
    intro h0
    rw [h0] at hprod
    norm_num at hprod
  · rw [hn]
    intro h0
    rw [h0] at hprod
    norm_num at hprod

/-- The unknots with framing `2` and `-2` at `N = 7`: at a root of unity `ζ` of order `14` the
bracket of the unknot with framing `±2` coloured by `ω₇` is `-[3] = -(ζ⁴ + 1 + ζ⁻⁴)` times the
bracket of the unknot with framing `±1` coloured by `ω₇`. -/
theorem colouredStabilizer_two_of_orderOf_eq_fourteen (h : orderOf ζ = 14) :
    colouredStabilizer ζ (Finset.range 3) 2 =
        -((ζ : ℂ) ^ 4 + 1 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4) * colouredStabilizer ζ (Finset.range 3) 1 ∧
      colouredStabilizer ζ (Finset.range 3) (-2) =
        -((ζ : ℂ) ^ 4 + 1 + ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4) *
          colouredStabilizer ζ (Finset.range 3) (-1) := by
  obtain ⟨e7, hΦ⟩ := pow_seven_of_orderOf_eq_fourteen h
  obtain ⟨-, hw2, hw4, hδ, hδ2⟩ := loop_of_orderOf_eq_fourteen h
  obtain ⟨-, hμ1s, hμ1si, -, -, hμ2s, hμ2si⟩ := coe_twistFactor_zpow_of_orderOf_eq_fourteen h
  obtain ⟨hp, hn, -, -⟩ := colouredStabilizer_of_orderOf_eq_fourteen h
  constructor
  · rw [hp, colouredStabilizer_range_three, hδ, hδ2, hμ1s, hμ2s, hw4]
    linear_combination (2 * (ζ : ℂ) ^ 4 - 2 * (ζ : ℂ) ^ 3 - (ζ : ℂ) ^ 2 + (ζ : ℂ) + 3) * hΦ
  · rw [hn, colouredStabilizer_range_three, hδ, hδ2, hμ1si, hμ2si, hw4]
    linear_combination (-(ζ : ℂ) ^ 7 + (ζ : ℂ) ^ 6 + (ζ : ℂ) ^ 5 - (ζ : ℂ) ^ 4 - (ζ : ℂ) ^ 2
      + (ζ : ℂ) + 1) * hΦ

/-- The Kirby colour `ω₇` with the twist `ε = ±1`, on a circle around a strand: at a root of unity
`ζ` of order `14` its value at `-ζ⁴ - ζ⁻⁴` is `μ_1^(-ε)` times the bracket of the unknot with
framing `ε` coloured by `ω₇`, where `μ_1 = -ζ³` is the twist factor of the core. -/
theorem eval_twistedColor_of_orderOf_eq_fourteen (h : orderOf ζ = 14) :
    (twistedColor ζ (Finset.range 3) 1).eval (-(ζ : ℂ) ^ 4 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)
        = ((twistFactor ζ 1 ^ (-1 : ℤ) : ℂˣ) : ℂ) * colouredStabilizer ζ (Finset.range 3) 1 ∧
      (twistedColor ζ (Finset.range 3) (-1)).eval (-(ζ : ℂ) ^ 4 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4)
        = ((twistFactor ζ 1 : ℂˣ) : ℂ) * colouredStabilizer ζ (Finset.range 3) (-1) := by
  obtain ⟨e7, hΦ⟩ := pow_seven_of_orderOf_eq_fourteen h
  obtain ⟨-, hw2, hw4, hδ, hδ2⟩ := loop_of_orderOf_eq_fourteen h
  obtain ⟨hμ1i, -, -, hμ2, hμ2i, -, -⟩ := coe_twistFactor_zpow_of_orderOf_eq_fourteen h
  obtain ⟨hp, hn, -, -⟩ := colouredStabilizer_of_orderOf_eq_fourteen h
  constructor
  · rw [twistedColor_range_three, hp, hμ1i, hδ, hδ2, zpow_one, zpow_one, coe_twistFactor_one,
      hμ2, hw4]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    linear_combination (-(ζ : ℂ) ^ 7 + 3 * (ζ : ℂ) ^ 6 - 3 * (ζ : ℂ) ^ 4 + (ζ : ℂ) ^ 2
      + 2 * (ζ : ℂ) + 1) * hΦ
  · rw [twistedColor_range_three, hn, hμ1i, hδ, hδ2, coe_twistFactor_one, hμ2i, hw4]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    linear_combination ((ζ : ℂ) ^ 12 - 2 * (ζ : ℂ) ^ 11 + 2 * (ζ : ℂ) ^ 9 - 2 * (ζ : ℂ) ^ 7
      - (ζ : ℂ) ^ 6 + (ζ : ℂ) ^ 5 + 2 * (ζ : ℂ) ^ 4 + (ζ : ℂ) + 1) * hΦ

/-- The bracket at a root of unity `ζ` of order `14` of the standard code of the Hopf link with
the Kirby colour `ω₇` twisted by `ε = ±1` on the component through the dart `0` of the first
crossing and the core with `k` full twists on the other component: the bracket
`⟨(U_ε, ω₇)⟩` of the unknot with framing `ε` coloured by `ω₇` times `μ_1^(k - ε) δ`, the bracket
of the unknot with framing `k - ε`. -/
theorem multiBracketAt_hopf_of_orderOf_eq_fourteen (h : orderOf ζ = 14) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (k : ℤ) (p : LinkPoly.HomflyExample.hopf.Component → ℂ[X])
    (h0 : p (LinkPoly.HomflyExample.hopf.componentOf (LinkPoly.HomflyExample.hopfCrossing 0, 0))
      = twistedColor ζ (Finset.range 3) ε)
    (h1 : p (LinkPoly.HomflyExample.hopf.componentOf (LinkPoly.HomflyExample.hopfCrossing 0, 1))
      = C (((twistFactor ζ 1 ^ k : ℂˣ) : ℂ)) * X) :
    LinkPoly.multiBracketAt ζ LinkPoly.HomflyExample.hopf p
      = colouredStabilizer ζ (Finset.range 3) ε
        * (((twistFactor ζ 1 ^ (k - ε) : ℂˣ) : ℂ) * (-(ζ : ℂ) ^ 2 - ((ζ⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  obtain ⟨hpos, hneg⟩ := eval_twistedColor_of_orderOf_eq_fourteen h
  rw [LinkPoly.multiBracketAt_hopf_of_support_subset_one ζ p (by
    rw [h1]
    exact support_C_mul_X_subset _), h0, h1, eval_mul, eval_C, eval_X]
  rcases hε with rfl | rfl
  · rw [hpos, zpow_sub, zpow_one, Units.val_mul, zpow_neg_one]
    ring
  · rw [hneg, sub_neg_eq_add, zpow_add, zpow_one, Units.val_mul]
    ring

end Fourteen

section Lens

/-- Lens spaces by surgery on the unknot.  For every integer `p ≠ 0` there is a Hausdorff oriented
smooth 3-manifold `M`, obtained by surgery on the unknot of the 3-sphere with framing `p` and
homeomorphic to the lens space `L(|p|, 1)`, which the round circle with the integer `p` as a
surgery component presents together with the empty link. -/
theorem exists_isPairDiagram_lensSpace {p : ℤ} (hp : p ≠ 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : T2Space M) (oM : Manifold.Orientation (𝓡 3) M),
      Nonempty (Manifold3.LensSpace p.natAbs 1 ≃ₜ M) ∧
        ∀ o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
          PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD).Orientation,
          IsPairDiagram (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
              PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD) o (fun _ => p)
            (fun _ => true) M oM (∅ : Skein.FramedLink (𝓡 3) M) := by
  obtain ⟨M, _, _, _, oM, hT2, hs⟩ := Kirby.exists_isSurgery_of_intFramedLink
    (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  refine ⟨M, inferInstance, inferInstance, inferInstance, hT2, oM, ?_, fun o => ?_⟩
  · rw [← Kirby.greatCircle_eq_unlink_one_toSphere] at hs
    exact Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs hp hs
  · obtain ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩ := PD.isFramedDiagramOfSphere_unknot p o
    obtain ⟨-, T, hfr, h, g, ha, hb, hc⟩ := hs
    refine ⟨1, 0, ⟨(Knot.unlink 1).toSphere, fun _ => p⟩, T, e, g, hfr,
      ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]

end Lens

section Exp

/-- **Lickorish's formula for the unknot with framing `p ≠ 0`**, with the first half of the
colours: at `A = exp(π i / N)` with `N ≥ 3` odd, the bracket of the unknot with framing `p`
coloured by `∑_{i=0}^{(N-3)/2} ⟨e_i⟩ e_i`, divided by the bracket of the unknot with framing
`sign p = ±1` coloured in the same way, is
`exp(sign(p) (3/N + (N+1)/4) π i) / (√N sin(2π/N)) ∑_n sin²(2(n+1)π/N) (-A)^(p(n²+2n))`, the sum
over `0 ≤ n ≤ N - 2`. -/
theorem colouredStabilizer_half_div_sign {N : ℕ} (hN : Odd N) (h3 : 3 ≤ N) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / N)) {p : ℤ} (hp : p ≠ 0) :
    colouredStabilizer A (range ((N - 1) / 2)) p /
        colouredStabilizer A (range ((N - 1) / 2)) (Int.sign p)
      = ((1 / (Real.sqrt N * Real.sin (2 * π / N)) : ℝ) : ℂ)
        * cexp ((Int.sign p : ℂ) * (3 / N + (N + 1) / 4) * π * I)
        * ∑ n ∈ range (N - 1), (Real.sin (2 * (n + 1) * π / N) : ℂ) ^ 2
            * (-cexp (π * I / N)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) := by
  have hL := lickorish_unknot hN h3 A hA p
  have h0 := mu_mul_colouredStabilizer_zero hN h3 A hA
  have h0ne := mu_mul_colouredStabilizer_zero_ne_zero hN h3 A hA
  have hpm := mu_mul_colouredStabilizer_one_mul_neg_one hN h3 A hA
  have half := colouredStabilizer_range_eq_two_mul_half hN h3 A hA
  obtain ⟨hp0, hn0⟩ := colouredStabilizer_half_ne_zero hN h3 A hA
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsin := sin_two_pi_div_pos h3
  have hm0 : ((Real.sin (2 * π / N) / Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hE : cexp (-(Int.sign p : ℂ) * (-3 / N - (N + 1) / 4) * π * I)
      = cexp ((Int.sign p : ℂ) * (3 / N + (N + 1) / 4) * π * I) := by
    congr 1
    ring
  have hc : ((Real.sqrt N / (2 * Real.sin (2 * π / N)) : ℝ) : ℂ) * (2 / (N : ℂ))
      = ((1 / (Real.sqrt N * Real.sin (2 * π / N)) : ℝ) : ℂ) := by
    have hr : Real.sqrt N / (2 * Real.sin (2 * π / N)) * (2 / N)
        = 1 / (Real.sqrt N * Real.sin (2 * π / N)) := by
      have hs2 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
      field_simp
      linear_combination hs2
    rw [← hr]
    push_cast
    ring
  have key : colouredStabilizer A (range ((N - 1) / 2)) p /
      colouredStabilizer A (range ((N - 1) / 2)) (Int.sign p)
      = ((Real.sin (2 * π / N) / Real.sqrt N : ℝ) : ℂ) * colouredStabilizer A (range (N - 1)) 0
        * ((((Real.sin (2 * π / N) / Real.sqrt N : ℝ) : ℂ)
            * colouredStabilizer A (range (N - 1)) 0)⁻¹
          * (((Real.sin (2 * π / N) / Real.sqrt N : ℝ) : ℂ)
            * colouredStabilizer A (range (N - 1)) (-1)) ^ Int.sign p
          * (((Real.sin (2 * π / N) / Real.sqrt N : ℝ) : ℂ)
            * colouredStabilizer A (range (N - 1)) p)) := by
    rw [mul_assoc (_)⁻¹ _ _, mul_inv_cancel_left₀ h0ne]
    rcases lt_or_gt_of_ne hp with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, zpow_neg_one, half p, half (-1)]
      field_simp
    · rw [Int.sign_eq_one_of_pos hpos, zpow_one, eq_inv_of_mul_eq_one_right hpm, half p,
        half 1]
      field_simp
  rw [key, hL, hE, h0, ← hc]
  ring

end Exp

end WRT
