/-
The exponent by which the standard cap bends the cylinder.
-/
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapProfile

/-!
# The deficit of the standard cap

With the cylinder coordinate `s = -log ρ / √2`, `ρ = |x|²`, the standard cap is `e^{-2f(s)}` times
the cylinder `ds² + 2 g_{S²}`. The deficit `f` vanishes for `s ≤ 0`, is non-negative and monotone,
and near `0` its second derivative dominates the first derivative and the function itself. These
are the hypotheses of `Riemannian.Bending.le_sectionalCurvature`, uniformly in small `s`.

* `Riemannian.StandardCap.deficit`, `two_mul_exp_logFactor`: the deficit and its meaning.
* `Riemannian.StandardCap.exists_dominant`: the domination near `0`.
* `Riemannian.StandardCap.exists_bending_threshold`: the hypotheses of the bending lemmas.
-/

open scoped ContDiff
open Set Filter

namespace Riemannian.StandardCap

/-- The square of the radius at the cylinder coordinate `s`. -/
noncomputable def radiusSq (s : ℝ) : ℝ := Real.exp (-(√2 * s))

/-- The deficit `f` of the cap against the cylinder. -/
noncomputable def deficit (s : ℝ) : ℝ := (√2 * s - logFactor (radiusSq s)) / 2

theorem radiusSq_pos (s : ℝ) : 0 < radiusSq s := Real.exp_pos _

/-- At negative coordinates one is outside the cap. -/
theorem one_le_radiusSq {s : ℝ} (hs : s ≤ 0) : 1 ≤ radiusSq s :=
  Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hs))

/-- At non-negative coordinates one is inside the cap. -/
theorem radiusSq_le_one {s : ℝ} (hs : 0 ≤ s) : radiusSq s ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Real.sqrt_nonneg _) hs))

/-- The conformal factor of the cap is that of the cylinder times `e^{-2f}`. -/
theorem two_mul_exp_logFactor {ρ : ℝ} (hρ : 0 < ρ) :
    2 * Real.exp (logFactor ρ) =
      Real.exp (-(2 * deficit (-(Real.log ρ / √2)))) * (2 / ρ) := by
  have h2 : √2 * (Real.log ρ / √2) = Real.log ρ := by field_simp
  have hr : radiusSq (-(Real.log ρ / √2)) = ρ := by
    rw [radiusSq, mul_neg, neg_neg, h2, Real.exp_log hρ]
  rw [deficit, hr, mul_neg, h2,
    show -(2 * ((-Real.log ρ - logFactor ρ) / 2)) = logFactor ρ + Real.log ρ by ring,
    Real.exp_add, Real.exp_log hρ]
  field_simp

/-- The deficit vanishes on the cylinder. -/
theorem deficit_of_nonpos {s : ℝ} (hs : s ≤ 0) : deficit s = 0 := by
  have h1 := one_le_radiusSq hs
  have h : logFactor (radiusSq s) = √2 * s := by
    rw [← Real.log_exp (logFactor (radiusSq s)), exp_logFactor_of_one_le h1, Real.log_inv, radiusSq,
      Real.log_exp, neg_neg]
  rw [deficit, h]
  ring

theorem hasDerivAt_radiusSq (s : ℝ) : HasDerivAt radiusSq (-(√2 * radiusSq s)) s := by
  have h := (((hasDerivAt_id' s).const_mul √2).neg).exp
  exact h.congr_deriv (by simp [radiusSq]; ring)

/-- The derivative of the deficit. -/
theorem hasDerivAt_deficit (s : ℝ) :
    HasDerivAt deficit (√2 / 2 * (1 - radiusSq s * rate (radiusSq s))) s := by
  have h := (((hasDerivAt_id' s).const_mul √2).sub
    ((hasDerivAt_logFactor (radiusSq s)).comp s (hasDerivAt_radiusSq s))).div_const 2
  exact h.congr_deriv (by ring)

theorem deriv_deficit :
    deriv deficit = fun s => √2 / 2 * (1 - radiusSq s * rate (radiusSq s)) :=
  funext fun s => (hasDerivAt_deficit s).deriv

theorem contDiff_deficit : ContDiff ℝ ∞ deficit :=
  ((contDiff_const.mul contDiff_id).sub (contDiff_logFactor.comp
    (contDiff_const.mul contDiff_id).neg.exp)).div_const 2

/-- The second derivative of the deficit. -/
theorem deriv_deriv_deficit (s : ℝ) :
    deriv (deriv deficit) s =
      radiusSq s * (rate (radiusSq s) + radiusSq s * deriv rate (radiusSq s)) := by
  have hr := (contDiff_rate.differentiable (by simp) (radiusSq s)).hasDerivAt
  have h := (((hasDerivAt_radiusSq s).mul (hr.comp s (hasDerivAt_radiusSq s))).const_sub 1).const_mul
    (√2 / 2)
  rw [deriv_deficit]
  refine (h.congr_deriv ?_).deriv
  simp only [Function.comp_apply]
  linear_combination (radiusSq s * (rate (radiusSq s) + radiusSq s * deriv rate (radiusSq s)) / 2) *
    Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem deriv_deficit_nonneg (s : ℝ) : 0 ≤ deriv deficit s := by
  rw [deriv_deficit]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (mul_rate_le_one _))

theorem deriv_deriv_deficit_nonneg (s : ℝ) : 0 ≤ deriv (deriv deficit) s := by
  rw [deriv_deriv_deficit]
  exact mul_nonneg (radiusSq_pos s).le (rate_add_mul_deriv_nonneg (radiusSq_pos s).le)

theorem monotone_deficit : Monotone deficit :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_deficit s).differentiableAt) deriv_deficit_nonneg

theorem deficit_nonneg (s : ℝ) : 0 ≤ deficit s := by
  rcases le_total s 0 with hs | hs
  · exact (deficit_of_nonpos hs).ge
  · exact (deficit_of_nonpos le_rfl).ge.trans (monotone_deficit hs)

/-- The deficit has no derivative on the cylinder. -/
theorem deriv_deficit_of_nonpos {s : ℝ} (hs : s ≤ 0) : deriv deficit s = 0 := by
  have h1 := one_le_radiusSq hs
  rw [deriv_deficit]
  simp [rate_of_one_le h1, mul_inv_cancel₀ (radiusSq_pos s).ne']

/-- The deficit is bounded by `s` times its derivative. -/
theorem deficit_le_mul_deriv {s : ℝ} (hs : 0 ≤ s) : deficit s ≤ s * deriv deficit s := by
  have hmono : Monotone (deriv deficit) := monotone_of_deriv_nonneg
    ((contDiff_infty_iff_deriv.1 contDiff_deficit).2.differentiable (by simp))
    deriv_deriv_deficit_nonneg
  rcases hs.eq_or_lt with rfl | hs'
  · simp [deficit_of_nonpos le_rfl]
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope deficit hs' contDiff_deficit.continuous.continuousOn
      (fun x _ => (hasDerivAt_deficit x).differentiableAt.differentiableWithinAt)
    rw [deficit_of_nonpos le_rfl, sub_zero, sub_zero, eq_div_iff hs'.ne'] at hd
    rw [← hd, mul_comm]
    exact mul_le_mul_of_nonneg_left (hmono hc.2.le) hs

/-- The derivative of the glue dominates the glue near `0`. -/
theorem glue_le_sq_mul_deriv {u : ℝ} (hu : 0 < u) : glue u ≤ u ^ 2 * deriv glue u := by
  have he : HasDerivAt expNegInvGlue ((u ^ 2)⁻¹ * expNegInvGlue u) u := by
    simpa [mul_comm] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (p := 1) u
  have h : HasDerivAt glue _ u := he.mul ((hasDerivAt_pow 2 u).const_add 1)
  rw [h.deriv, glue]
  have h1 : u ^ 2 * (u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have := mul_nonneg (expNegInvGlue.nonneg u) (show 0 ≤ u ^ 2 * (2 * u) by positivity)
  calc expNegInvGlue u * (1 + u ^ 2)
      = u ^ 2 * ((u ^ 2)⁻¹ * expNegInvGlue u * (1 + u ^ 2)) := by
        rw [← mul_assoc, ← mul_assoc, h1, one_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
        exact le_add_of_nonneg_right (mul_nonneg (expNegInvGlue.nonneg u) (by positivity))

/-- **Domination**: near `0` the second derivative of the deficit is any given multiple of the
first, and the first is small. -/
theorem exists_dominant (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ > 0, s₀ ≤ 1 ∧ ∀ s ≤ s₀, K * deriv deficit s ≤ deriv (deriv deficit) s ∧
      deriv deficit s ≤ ε := by
  have hcont : ContinuousAt (deriv deficit) 0 :=
    (contDiff_deficit.continuous_deriv (by simp)).continuousAt
  have hev : ∀ᶠ s in nhds (0 : ℝ), deriv deficit s ≤ ε ∧ 1 / 2 ≤ radiusSq s ∧
      (12 * |K| + 1) * (1 - radiusSq s) ^ 2 ≤ 1 := by
    have hρc : ContinuousAt radiusSq 0 := (hasDerivAt_radiusSq 0).continuousAt
    have h0 : radiusSq 0 = 1 := by simp [radiusSq]
    have hsq : ContinuousAt (fun s => (12 * |K| + 1) * (1 - radiusSq s) ^ 2) 0 :=
      continuousAt_const.mul ((continuousAt_const.sub hρc).pow 2)
    refine (hcont.tendsto.eventually_le_const ?_).and (Eventually.and ?_ ?_)
    · rwa [deriv_deficit_of_nonpos le_rfl]
    · exact hρc.tendsto.eventually_const_le (by rw [h0]; norm_num)
    · exact hsq.tendsto.eventually_le_const (by simp [h0])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun s hs => ?_⟩
  rcases le_or_gt s 0 with hs0 | hs0
  · exact ⟨by rw [deriv_deficit_of_nonpos hs0, mul_zero]; exact deriv_deriv_deficit_nonneg s,
      by rw [deriv_deficit_of_nonpos hs0]; exact hε.le⟩
  obtain ⟨h1, hρ, hK⟩ := hball (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact lt_of_le_of_lt (hs.trans (min_le_left _ _)) (by linarith))
  refine ⟨?_, h1⟩
  rw [deriv_deriv_deficit, deriv_deficit]
  set ρ := radiusSq s
  rw [rate_add_mul_deriv_eq]
  simp only [rate]
  have hρ1 : ρ < 1 := by
    refine Real.exp_lt_one_iff.2 ?_
    have := mul_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)) hs0
    linarith
  have hu : 0 < 1 - ρ := by linarith
  set F := glue (1 - ρ)
  have hF : 0 < F := glue_pos hu
  have hd : 0 ≤ deriv glue (1 - ρ) := monotone_glue.deriv_nonneg
  have hF1 : F ≤ 2 := by
    refine (mul_le_mul (show expNegInvGlue (1 - ρ) ≤ 1 from ?_) (show 1 + (1 - ρ) ^ 2 ≤ 2 by nlinarith)
      (by positivity) zero_le_one).trans (one_mul _).le
    rw [expNegInvGlue, if_neg (not_le.2 hu), Real.exp_le_one_iff]
    exact neg_nonpos.2 (inv_nonneg.2 hu.le)
  have hKF : 12 * |K| * F ≤ deriv glue (1 - ρ) := by
    have := glue_le_sq_mul_deriv hu
    nlinarith [mul_le_mul_of_nonneg_right hK hd, mul_le_mul_of_nonneg_left this
      (show (0 : ℝ) ≤ 12 * |K| + 1 by positivity)]
  have hsq : √2 / 2 ≤ 1 := by
    have : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have hsum : ρ + F ≠ 0 := by linarith
  rw [show 1 - ρ * (ρ + F)⁻¹ = F / (ρ + F) by field_simp; ring]
  calc K * (√2 / 2 * (F / (ρ + F))) ≤ |K| * (F / (ρ + F)) := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (div_nonneg hF.le (by linarith)) hsq) (abs_nonneg K)
    _ ≤ ρ * ((F + ρ * deriv glue (1 - ρ)) / (ρ + F) ^ 2) := by
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity)]
        have a1 : |K| * F * (ρ + F) ≤ 3 * (|K| * F) := by
          nlinarith [mul_nonneg (abs_nonneg K) hF.le]
        have a2 : 12 * (|K| * F) * (ρ * ρ) ≤ ρ * ρ * deriv glue (1 - ρ) := by
          nlinarith [mul_le_mul_of_nonneg_left hKF (mul_self_nonneg ρ)]
        have a3 : |K| * F * (ρ + F) ≤ ρ * (F + ρ * deriv glue (1 - ρ)) := by
          nlinarith [mul_nonneg (abs_nonneg K) hF.le, mul_nonneg (show 0 ≤ ρ by linarith) hF.le,
            mul_le_mul hρ hρ (by norm_num) (show 0 ≤ ρ by linarith)]
        calc |K| * F * (ρ + F) ^ 2 = |K| * F * (ρ + F) * (ρ + F) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right a3 (by linarith)

/-- **The hypotheses of the bending lemmas hold near the end of the cap**, for every bound `σ` of
the Hessian and every margin `m`, and for every lower curvature bound `ν ≥ -σ`. -/
theorem exists_bending_threshold {σ m : ℝ} (hσ : 0 ≤ σ) (hm : 0 < m) :
    ∃ s₀ > 0, ∀ s ≤ s₀,
      2 * σ * deriv deficit s + 2 * deriv deficit s ^ 2 ≤
          min (deriv (deriv deficit) s / 8) (m / 2) ∧
      ∀ ν, -σ ≤ ν → -(2 * deficit s * ν) ≤ min (deriv (deriv deficit) s / 8) (m / 2) := by
  have hC : 0 < 2 * σ + 2 := by positivity
  obtain ⟨s₀, hs₀, hs1, h⟩ := exists_dominant (8 * (2 * σ + 2))
    (ε := min 1 (m / 2 / (2 * σ + 2))) (lt_min one_pos (by positivity))
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  obtain ⟨h1, h2⟩ := h s hs
  set b := deriv deficit s
  have hb : 0 ≤ b := deriv_deficit_nonneg s
  have hb1 : b ≤ 1 := h2.trans (min_le_left _ _)
  have hbm : (2 * σ + 2) * b ≤ m / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).1 (h2.trans (min_le_right _ _))
  have hsum : (2 * σ + 2) * b ≤ min (deriv (deriv deficit) s / 8) (m / 2) :=
    le_min (by linarith) hbm
  refine ⟨le_trans (by nlinarith) hsum, fun ν hν => le_trans ?_ hsum⟩
  rcases le_or_gt s 0 with hs0 | hs0
  · rw [deficit_of_nonpos hs0]
    simpa using mul_nonneg hC.le hb
  · have hf : deficit s ≤ b :=
      (deficit_le_mul_deriv hs0.le).trans (mul_le_of_le_one_left hb (hs.trans hs1))
    nlinarith [deficit_nonneg s, mul_le_mul_of_nonneg_left hf hσ]

end Riemannian.StandardCap
