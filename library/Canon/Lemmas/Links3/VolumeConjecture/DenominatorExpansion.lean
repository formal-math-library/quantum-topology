import Canon.Lemmas.Links3.VolumeConjecture.MoebiusDenominator
import Mathlib.NumberTheory.Modular
import Mathlib.Topology.Instances.Rat

/-!
# Expansions of the power `3 / 2` of the denominator

The quotient of the powers `3 / 2` of the denominators of `-1 / x` and `x` is a constant multiple of
`(2 π / ħ) ^ (3 / 2)` for `ħ = 2 π i / x`, and this constant is the leading coefficient of every
expansion of the quotient.

## Main results

* `Published3.leadingCoefficient_eq`: the leading coefficient.
* `Published3.neBot_den_le_one`: the integers tend to infinity.
-/

open Filter Topology

open scoped Real MatrixGroups

namespace Published3

/-- There are arbitrarily large rational numbers with denominator `1`. -/
theorem neBot_den_le_one : (atTop ⊓ 𝓟 {x : ℚ | x.den ≤ 1}).NeBot :=
  (tendsto_inf.2 ⟨tendsto_natCast_atTop_atTop (R := ℚ),
    tendsto_principal.2 (Eventually.of_forall fun k : ℕ => (Rat.den_natCast k).le)⟩).neBot

/-- The leading coefficient of an expansion of the quotient of the powers `3 / 2` of the
denominators of `-1 / x` and `x`, in the parameter `ħ = p x`. -/
theorem leadingCoefficient_eq {F : Filter ℚ} [F.NeBot] (hF : F ≤ atTop) {p q : ℚ → ℂ}
    (hp : ∀ x, p x = 2 * π * Complex.I / x) {A s b : ℂ} {K : ℝ}
    (hq : ∀ᶠ x in F, q x = b * (((((-1 / x : ℚ).den : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) /
      (((x.den : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
    (h : ∀ᶠ x in F, ∃ e : ℂ, ‖e‖ ≤ K * ‖p x‖ ^ 1 ∧
      q x = (2 * π / p x) ^ (3 / 2 : ℂ) * Complex.exp (0 / p x) * A * (s + e)) :
    b / (-Complex.I) ^ (3 / 2 : ℂ) = A * s := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp0 : Tendsto p F (𝓝 0) := by
    have h1 : Tendsto (fun x : ℚ => ((x : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp (tendsto_ratCast_atTop_iff.2 (tendsto_id (α := ℚ))))
      simpa [Function.comp_def] using this
    have h2 := (h1.const_mul (2 * π * Complex.I)).mono_left hF
    rw [mul_zero] at h2
    exact h2.congr fun x => by rw [hp, div_eq_mul_inv, Complex.ofReal_ratCast]
  -- the quotients without the leading part
  have key : ∀ᶠ x in F, ‖b / (-Complex.I) ^ (3 / 2 : ℂ) - A * s‖ ≤ ‖A‖ * K * ‖p x‖ := by
    filter_upwards [hq, h, (eventually_gt_atTop 0).filter_mono hF] with x h1 ⟨e, he, h2⟩ hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h3 := moebius_den_rpow ModularGroup.S (by simp [ModularGroup.S]) (x := x)
      (by simpa [ModularGroup.S] using hx)
    have h4 : 2 * π / p x = ((x : ℝ) : ℂ) * -Complex.I := by
      rw [hp, Complex.ofReal_ratCast]
      field_simp
      simp
    have h5 : (2 * π / p x) ^ (3 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or, h4]
      exact .inl (mul_ne_zero (by exact_mod_cast hx.ne') (neg_ne_zero.2 Complex.I_ne_zero))
    have e1 : ((ModularGroup.S 0 0 : ℤ) * x + (ModularGroup.S 0 1 : ℤ)) /
        ((ModularGroup.S 1 0 : ℤ) * x + (ModularGroup.S 1 1 : ℤ)) = -1 / x := by
      simp [ModularGroup.S]
    have e2 : x + (ModularGroup.S 1 1 : ℤ) / (ModularGroup.S 1 0 : ℤ) = x := by
      simp [ModularGroup.S]
    have e3 : (|((ModularGroup.S 1 0 : ℤ) : ℝ)| ^ (3 / 2 : ℝ) : ℝ) = 1 := by
      simp [ModularGroup.S]
    rw [e1, e2, e3, ← h4, div_eq_iff h5, Complex.ofReal_one] at h3
    rw [h1, h3, zero_div, Complex.exp_zero, mul_one] at h2
    have h6 : b / (-Complex.I) ^ (3 / 2 : ℂ) = A * (s + e) :=
      mul_left_cancel₀ h5 (by linear_combination h2)
    rw [h6, mul_add, add_sub_cancel_left, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using he) (norm_nonneg _)
  have hlim : Tendsto (fun x => ‖A‖ * K * ‖p x‖) F (𝓝 0) := by
    simpa using hp0.norm.const_mul (‖A‖ * K)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hlim key))

end Published3
