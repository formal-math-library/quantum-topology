/-
The Kirby colour on framed unknots at `A = exp(π i / r)` for odd `r`.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.GaussSum.Lickorish
import Canon.Lemmas.WRT.ColourSymmetry

/-!
# The Kirby colour on framed unknots at `A = exp(π i / r)`, `r` odd

`WRT.colouredStabilizer A s ε` is the Kauffman bracket of the unknot with framing `ε` coloured by
`∑_{i ∈ s} ⟨e_i⟩ e_i`.  This file writes it as the sum `∑_{i ∈ s} ⟨e_i⟩² μ_i^ε` and evaluates it,
for all the colours `0 ≤ i ≤ r - 2`, at a unit `A` of `ℂ` equal to `exp(π i / r)` with `r ≥ 3`
odd, after multiplication by `μ = sin(2π/r) / √r`.

## Main results

* `WRT.colouredStabilizer_eq_sum`: `colouredStabilizer A s ε = ∑_{i ∈ s} ⟨e_i⟩² μ_i^ε`.
* `WRT.mu_mul_colouredStabilizer_zero`: the unknot with framing `0` gives `√r / (2 sin(2π/r))`.
* `WRT.mu_mul_colouredStabilizer_neg_one`, `WRT.mu_mul_colouredStabilizer_one`: the unknots with
  framings `-1` and `1` give `exp((3/r + (r+1)/4) π i)` and its inverse.
* `WRT.colouredStabilizer_range_eq_two_mul_even`: with all the colours the value is twice the
  value with the even colours only.
* `WRT.two_mu_mul_zpow_neg`: `2μ ⟨μω⟩_{U₊}^(-σ) = ⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^σ`.
* `WRT.lickorish_unknot`: the product `⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^(sign p) ⟨μω⟩_{U_p}` for the unknot with
  framing `p`, as a sum of sines.
-/

namespace WRT

open Finset Complex Real Polynomial

/-- The bracket of the unknot with framing `ε` coloured by `∑_{i ∈ s} ⟨e_i⟩ e_i` is the sum
`∑_{i ∈ s} ⟨e_i⟩² μ_i^ε`. -/
theorem colouredStabilizer_eq_sum {R : Type*} [CommRing R] (A : Rˣ) (s : Finset ℕ) (ε : ℤ) :
    colouredStabilizer A s ε
      = ∑ i ∈ s, (Chebyshev.S R i).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) ^ 2
          * ((twistFactor A i ^ ε : Rˣ) : R) := by
  unfold colouredStabilizer twistedColor
  rw [eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]
  ring

/-- At a unit `A` of `ℂ` equal to `exp(π i / r)`, the loop value `-A² - A⁻²` in the form used for
units is the loop value written with the exponential. -/
theorem loopValue_of_coe_eq {r : ℕ} (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / r)) :
    -((A ^ 2 : ℂˣ) : ℂ) - ((A ^ 2)⁻¹ : ℂˣ)
      = -cexp (π * I / r) ^ 2 - (cexp (π * I / r))⁻¹ ^ 2 := by
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hA, inv_pow]

/-- At a unit `A` of `ℂ` equal to `exp(π i / r)`, the twist factor of the colour `e_i` is
`(-1)^i exp(π i / r)^(i(i+2))`. -/
theorem coe_twistFactor_of_coe_eq {r : ℕ} (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / r)) (i : ℕ) :
    ((twistFactor A i : ℂˣ) : ℂ) = (-1) ^ i * cexp (π * I / r) ^ (i * (i + 2)) := by
  unfold twistFactor
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hA]
  simp

/-- At `A = exp(π i / r)` with `r ≥ 3` odd and `μ = sin(2π/r) / √r`, the Kirby colour on the
unknot with framing `0` has the value `√r / (2 sin(2π/r))`. -/
theorem mu_mul_colouredStabilizer_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) 0
      = ((Real.sqrt r / (2 * Real.sin (2 * π / r)) : ℝ) : ℂ) := by
  rw [colouredStabilizer_eq_sum, loopValue_of_coe_eq A hA, ← GaussBinomial.mu_mul_sum hr h3]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp

/-- At `A = exp(π i / r)` with `r ≥ 3` odd and `μ = sin(2π/r) / √r`, the Kirby colour on the
unknot with framing `-1` has the value `exp((3/r + (r+1)/4) π i)`. -/
theorem mu_mul_colouredStabilizer_neg_one {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) (-1)
      = cexp ((3 / r + (r + 1) / 4) * π * I) := by
  rw [colouredStabilizer_eq_sum, loopValue_of_coe_eq A hA,
    ← GaussBinomial.mu_mul_sum_inv_twist hr h3]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [zpow_neg_one, Units.val_inv_eq_inv_val, coe_twistFactor_of_coe_eq A hA]

/-- At `A = exp(π i / r)` with `r ≥ 3` odd and `μ = sin(2π/r) / √r`, the Kirby colour on the
unknot with framing `1` has the value `exp(-(3/r + (r+1)/4) π i)`. -/
theorem mu_mul_colouredStabilizer_one {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) 1
      = cexp (-((3 / r + (r + 1) / 4) * π * I)) := by
  rw [colouredStabilizer_eq_sum, loopValue_of_coe_eq A hA, ← GaussBinomial.mu_mul_sum_twist hr h3]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [zpow_one, coe_twistFactor_of_coe_eq A hA]

/-- At `A = exp(π i / r)` with `r ≥ 3` odd, the value on the unknot with framing `ε` of the colour
with all the `e_i`, `0 ≤ i ≤ r - 2`, is twice the value of the colour with the even `i` only. -/
theorem colouredStabilizer_range_eq_two_mul_even {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) (ε : ℤ) :
    colouredStabilizer A (range (r - 1)) ε
      = 2 * colouredStabilizer A ((range (r - 1)).filter Even) ε := by
  rw [colouredStabilizer_eq_sum, colouredStabilizer_eq_sum, loopValue_of_coe_eq A hA]
  refine sum_range_eq_two_mul_sum_even hr _ fun i hi => ?_
  rw [eval_chebyshevS_reflect hr h3 hi]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, coe_twistFactor_of_coe_eq A hA,
    coe_twistFactor_of_coe_eq A hA, twist_reflect hr hi]

/-- For `r ≥ 3` the number `sin(2π/r)` is positive. -/
theorem sin_two_pi_div_pos {r : ℕ} (h3 : 3 ≤ r) : 0 < Real.sin (2 * π / r) := by
  have hr : (3 : ℝ) ≤ r := by exact_mod_cast h3
  have hr0 : (0 : ℝ) < r := by linarith
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hr0]
  nlinarith [Real.pi_pos]

/-- At `A = exp(π i / r)` with `r ≥ 3` odd and `μ = sin(2π/r) / √r`, the value of the Kirby
colour on the unknot with framing `0`, times `μ`, is not zero. -/
theorem mu_mul_colouredStabilizer_zero_ne_zero {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) 0
      ≠ 0 := by
  rw [mu_mul_colouredStabilizer_zero hr h3 A hA]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h1 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have h2 := sin_two_pi_div_pos h3
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- At `A = exp(π i / r)` with `r ≥ 3` odd and `μ = sin(2π/r) / √r`, the values of the Kirby
colour on the unknots with framings `1` and `-1`, each times `μ`, are inverse to each other. -/
theorem mu_mul_colouredStabilizer_one_mul_neg_one {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) :
    ((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) 1
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) (-1)) = 1 := by
  rw [mu_mul_colouredStabilizer_one hr h3 A hA, mu_mul_colouredStabilizer_neg_one hr h3 A hA,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- At `A = exp(π i / r)` with `r ≥ 3` odd and `μ = sin(2π/r) / √r`, for every integer `σ`: the
factor `2μ ⟨μω⟩_{U₊}^(-σ)`, with the unknot of framing `1`, is Lickorish's factor
`⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^σ`, with the unknots of framings `0` and `-1`. -/
theorem two_mu_mul_zpow_neg {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) (σ : ℤ) :
    ((2 * (Real.sin (2 * π / r) / Real.sqrt r) : ℝ) : ℂ)
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) 1) ^ (-σ)
      = (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) 0)⁻¹
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) (-1)) ^ σ := by
  have h0 := mu_mul_colouredStabilizer_zero hr h3 A hA
  have hpm := mu_mul_colouredStabilizer_one_mul_neg_one hr h3 A hA
  have h2 : (2 * (Real.sin (2 * π / r) / Real.sqrt r) : ℝ)
      = 2 * Real.sin (2 * π / r) / Real.sqrt r := by ring
  rw [h0, eq_inv_of_mul_eq_one_left hpm, inv_zpow', neg_neg, ← Complex.ofReal_inv, inv_div, h2]

/-- Lickorish's formula for the unknot with framing `p`, at `A = exp(π i / r)` with `r ≥ 3` odd
and `μ = sin(2π/r) / √r`: the product `⟨μω⟩_U⁻¹ ⟨μω⟩_{U₋}^(sign p) ⟨μω⟩_{U_p}` is
`(2/r) exp(-sign(p) (-3/r - (r+1)/4) π i) ∑_n sin²(2(n+1)π/r) (-A)^(p(n²+2n))`, the sum over
`0 ≤ n ≤ r - 2`. -/
theorem lickorish_unknot {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / r)) (p : ℤ) :
    (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) 0)⁻¹
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ)
          * colouredStabilizer A (range (r - 1)) (-1)) ^ Int.sign p
        * (((Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) * colouredStabilizer A (range (r - 1)) p)
      = 2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * I)
        * ∑ n ∈ range (r - 1), (Real.sin (2 * (n + 1) * π / r) : ℂ) ^ 2
            * (-cexp (π * I / r)) ^ (p * ((n : ℤ) ^ 2 + 2 * n)) := by
  have key := GaussBinomial.lickorish_knot_sum hr h3 p fun _ => 1
  simp only [mul_one] at key
  rw [← key, mu_mul_colouredStabilizer_zero hr h3 A hA,
    mu_mul_colouredStabilizer_neg_one hr h3 A hA, GaussBinomial.mu_mul_sum hr h3,
    GaussBinomial.mu_mul_sum_inv_twist hr h3, colouredStabilizer_eq_sum,
    loopValue_of_coe_eq A hA]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, coe_twistFactor_of_coe_eq A hA]
  ring

end WRT
