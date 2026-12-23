/-
The surgery formula of the pair invariants on the unknots with framings `0` and `±1` at an odd
level.
-/
import Canon.Lemmas.WRT.AnomalyFactor

/-!
# The constants `η` and `κ` on framed unknots at `A = exp(π i / p)`, `p` odd

For odd `p ≥ 3` the Kirby colour of the theory at a root of unity of order `2p` has the even
colours `0, 2, …, p - 3`.  At `A = exp(π i / p)` the formula `η ^ (1 + n) κ ^ (-σ) ⟨ω, …, ω⟩` of
the pair invariants gives `1` on the unknot with framing `0`, a surgery diagram of `S¹ × S²`, and
`η` on the unknots with framings `1` and `-1`, surgery diagrams of the 3-sphere.

## Main results

* `WRT.eta_sq_mul_colouredStabilizer_zero_of_coe_eq`: `η² ⟨ω⟩_{U₀} = 1`.
* `WRT.eta_sq_mul_colouredStabilizer_one_mul_neg_one_of_coe_eq`: `η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} = 1`.
* `WRT.eta_sq_mul_kappa_zpow_mul_colouredStabilizer_of_coe_eq`: `η² κ ^ (-ε) ⟨ω⟩_{U_ε} = η` for
  `ε = ±1`.
-/

namespace WRT

open Finset Complex Real

/-- At `A = exp(π i / p)` with `p ≥ 3` odd, `η` times the value of the Kirby colour with the even
colours on the unknot with framing `ε` is `μ = sin(2π/p) / √p` times the value of the colour with
all the `e_i`, `0 ≤ i ≤ p - 2`. -/
theorem eta_mul_colouredStabilizer_levelColours {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / p)) (ε : ℤ) :
    eta p A * colouredStabilizer A (levelColours p) ε
      = ((Real.sin (2 * π / p) / Real.sqrt p : ℝ) : ℂ)
        * colouredStabilizer A (range (p - 1)) ε := by
  rw [eta_of_coe_eq hp A hA, levelColours_of_odd hp,
    colouredStabilizer_range_eq_two_mul_even hp h3 A hA ε]
  push_cast
  ring

/-- At `A = exp(π i / p)` with `p ≥ 3` odd the constant `η` is not zero. -/
theorem eta_ne_zero_of_coe_eq {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / p)) : eta p A ≠ 0 := by
  rw [eta_of_coe_eq hp A hA]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have h2 := sin_two_pi_div_pos h3
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- At `A = exp(π i / p)` with `p ≥ 3` odd, `η² ⟨ω⟩_{U₀} = 1` for the Kirby colour with the even
colours on the unknot with framing `0`: the formula of the pair invariants on the round circle
with framing `0`, a surgery diagram of `S¹ × S²`, gives `1`. -/
theorem eta_sq_mul_colouredStabilizer_zero_of_coe_eq {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) (A : ℂˣ)
    (hA : (A : ℂ) = cexp (π * I / p)) :
    eta p A ^ 2 * colouredStabilizer A (levelColours p) 0 = 1 := by
  rw [sq, mul_assoc, eta_mul_colouredStabilizer_levelColours hp h3 A hA 0,
    mu_mul_colouredStabilizer_zero hp h3 A hA, eta_of_coe_eq hp A hA,
    ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have h2 := sin_two_pi_div_pos h3
  field_simp

/-- At `A = exp(π i / p)` with `p ≥ 3` odd, `η² ⟨ω⟩_{U₊} ⟨ω⟩_{U₋} = 1` for the Kirby colour with
the even colours on the unknots with framings `1` and `-1`. -/
theorem eta_sq_mul_colouredStabilizer_one_mul_neg_one_of_coe_eq {p : ℕ} (hp : Odd p)
    (h3 : 3 ≤ p) (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / p)) :
    eta p A ^ 2 * colouredStabilizer A (levelColours p) 1
      * colouredStabilizer A (levelColours p) (-1) = 1 := by
  have h := mu_mul_colouredStabilizer_one_mul_neg_one hp h3 A hA
  rw [← eta_mul_colouredStabilizer_levelColours hp h3 A hA 1,
    ← eta_mul_colouredStabilizer_levelColours hp h3 A hA (-1)] at h
  linear_combination h

/-- At `A = exp(π i / p)` with `p ≥ 3` odd, for `ε = 1` and `ε = -1`:
`η² κ ^ (-ε) ⟨ω⟩_{U_ε} = η`.  The formula of the pair invariants on the round circle with framing
`±1`, a surgery diagram of the 3-sphere with one component and signature `ε`, gives the value `η`
of the empty diagram. -/
theorem eta_sq_mul_kappa_zpow_mul_colouredStabilizer_of_coe_eq {p : ℕ} (hp : Odd p)
    (h3 : 3 ≤ p) (A : ℂˣ) (hA : (A : ℂ) = cexp (π * I / p)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    eta p A ^ 2 * kappa p A ^ (-ε) * colouredStabilizer A (levelColours p) ε = eta p A := by
  have hη := eta_ne_zero_of_coe_eq hp h3 A hA
  have hκ : kappa p A ≠ 0 := by
    rw [kappa_of_coe_eq hp h3 A hA]
    exact Complex.exp_ne_zero _
  have hkey := eta_sq_mul_colouredStabilizer_one_mul_neg_one_of_coe_eq hp h3 A hA
  have hκ' : kappa p A = eta p A * colouredStabilizer A (levelColours p) 1 := rfl
  rcases hε with rfl | rfl
  · have hs : colouredStabilizer A (levelColours p) 1 ≠ 0 := by
      intro h0
      rw [hκ', h0, mul_zero] at hκ
      exact hκ rfl
    rw [hκ']
    simp only [zpow_neg, zpow_one]
    field_simp
  · rw [hκ']
    simp only [neg_neg, zpow_one]
    linear_combination eta p A * hkey

end WRT
