/-
Bounds on the covariant derivative of a vortex on the plane, and its norm at infinity.
-/
import Canon.Lemmas.Analysis.UniformIntegrable
import Canon.Lemmas.FurtherProofs.FloerNaturality.ClosedForm.SubmeanValue
import Canon.Lemmas.SeibergWitten.PlaneVortex.Laplacian

/-!
# The covariant derivative of a vortex is bounded

The squared norm of the covariant derivative, cut off on a disc, plus a multiple of the squared
norm of the vortex has a positive Laplacian where the derivative is large. So its maximum is
bounded. The norm of the vortex is then Lipschitz, and finite energy makes it tend to one.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.exists_norm_del_le`: the covariant derivative is bounded.
* `SeibergWitten.PlaneVortex.IsVortex.tendsto_norm`: the norm tends to one at infinity.
-/

open Complex InnerProductSpace Laplacian Metric StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ} {z z₀ : ℂ}

/-- The Laplacian of the squared norm of the covariant derivative, cut off on a disc. -/
theorem IsVortex.le_laplacian_cutoff (h : IsVortex κ q α) (hκ : 0 < κ) (hz : ‖z - z₀‖ ≤ 1) :
    -((12 + 10 * κ) * ‖del q α z‖ ^ 2 + 4 * κ) ≤
      Δ (fun w => ‖(1 - (w - z₀) * conj (w - z₀)) * del q α w‖ ^ 2) z := by
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  set β := del q α with hβ
  have hβs : ContDiff ℝ ∞ β := (contDiff_del hq hα).1
  set r : ℂ → ℂ := fun w => w - z₀ with hr
  have hrs : ContDiff ℝ ∞ r := contDiff_id.sub contDiff_const
  set χ : ℂ → ℂ := fun w => 1 - r w * conj (r w) with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (hrs.mul (conjCLE.contDiff.comp hrs))
  set F : ℂ → ℂ := fun w => κ * (1 - α w * conj (α w)) with hF
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_const.mul (contDiff_const.sub (hα.mul (conjCLE.contDiff.comp hα)))
  have h1 (w : ℂ) : wirtinger r w = 1 ∧ wirtingerBar r w = 0 := by
    simpa [hr] using wirtinger_of_differentiableAt (f := r) (z := w) (by fun_prop)
  have h2 (w : ℂ) : wirtinger χ w = -conj (r w) ∧ wirtingerBar χ w = -r w := by
    have hd := hrs.differentiable (by simp) w
    have hc : DifferentiableAt ℝ (fun w => conj (r w)) w := conjCLE.differentiableAt.comp w hd
    rw [show χ = fun w => 1 + -1 * (r w * conj (r w)) by funext w; rw [hχ]; ring]
    rw [(wirtinger_add (differentiableAt_const 1) ((hd.fun_mul hc).const_mul (-1))).1,
      (wirtinger_add (differentiableAt_const 1) ((hd.fun_mul hc).const_mul (-1))).2,
      (wirtinger_const_mul _ (hd.fun_mul hc)).1, (wirtinger_const_mul _ (hd.fun_mul hc)).2,
      (wirtinger_mul hd hc).1, (wirtinger_mul hd hc).2, (wirtinger_conj hd).1,
      (wirtinger_conj hd).2, (h1 w).1, (h1 w).2]
    simp [wirtinger, wirtingerBar]
  have h3 (w : ℂ) : 2 * wirtinger F w = -(κ * β w * conj (α w)) := by
    have hd := hα.differentiable (by simp) w
    have hc : DifferentiableAt ℝ (fun w => conj (α w)) w := conjCLE.differentiableAt.comp w hd
    have h4 := (wirtinger_mul_conj (q := q) hd hd).1
    rw [h.dbar_eq_zero, map_zero, mul_zero, add_zero] at h4
    rw [show F = fun w => κ + -κ * (α w * conj (α w)) by funext w; rw [hF]; ring,
      (wirtinger_add (differentiableAt_const _) ((hd.fun_mul hc).const_mul _)).1,
      (wirtinger_const_mul _ (hd.fun_mul hc)).1]
    have h5 : wirtinger (fun _ => (κ : ℂ)) w = 0 := by simp [wirtinger]
    linear_combination 2 * h5 - κ * h4
  have hFz (w : ℂ) : F w = (κ * (1 - ‖α w‖ ^ 2) : ℝ) := by
    rw [hF]; push_cast; rw [mul_conj']
  have hχz (w : ℂ) : χ w = (1 - ‖r w‖ ^ 2 : ℝ) := by
    rw [hχ]; push_cast; rw [mul_conj']
  set b : ℂ → ℂ := fun w => χ w * β w with hb
  have hbs : ContDiff ℝ ∞ b := hχs.mul hβs
  have h4 : dbar q b = fun w => -2 * r w * β w + -2 * (χ w * F w) * α w := by
    funext w
    rw [hb, (del_mul (hχs.differentiable (by simp) w) (hβs.differentiable (by simp) w)).2,
      (h2 w).2, h.dbar_del, hFz]
    push_cast
    ring
  have h5 : del q b z = -2 * conj (r z) * β z + χ z * del q β z := by
    rw [hb, (del_mul (hχs.differentiable (by simp) z) (hβs.differentiable (by simp) z)).1,
      (h2 z).1]
    ring
  have h6 : del q (dbar q b) z = -4 * β z - 2 * r z * del q β z +
      (4 * conj (r z) * F z + 2 * χ z * (κ * β z * conj (α z))) * α z - 2 * χ z * F z * β z := by
    have hd1 := (contDiff_const (c := (-2 : ℂ))).mul hrs
    have hd2 := (contDiff_const (c := (-2 : ℂ))).mul (hχs.mul hFs)
    rw [h4, del_add ((hd1.mul hβs).differentiable (by simp) z)
      ((hd2.mul hα).differentiable (by simp) z),
      (del_mul (hd1.differentiable (by simp) z) (hβs.differentiable (by simp) z)).1,
      (del_mul (hd2.differentiable (by simp) z) (hα.differentiable (by simp) z)).1,
      (wirtinger_const_mul _ (hrs.differentiable (by simp) z)).1,
      (wirtinger_const_mul _ ((hχs.mul hFs).differentiable (by simp) z)).1,
      (wirtinger_mul (hχs.differentiable (by simp) z) (hFs.differentiable (by simp) z)).1,
      (h1 z).1, (h2 z).1]
    linear_combination (-2 * χ z * α z) * h3 z
  -- real parts
  set x : ℝ := 1 - ‖r z‖ ^ 2 with hx
  set f : ℝ := κ * (1 - ‖α z‖ ^ 2) with hf
  have h7 : del q (dbar q b) z * conj (b z) =
      ((-4 + 2 * x ^ 2 * κ * ‖α z‖ ^ 2 - 2 * x ^ 2 * f) * ‖β z‖ ^ 2 : ℝ) -
        (2 : ℝ) * (r z * conj (β z) * del q b z) +
          (4 * x * f : ℝ) * (conj (r z) * α z * conj (β z)) := by
    have h8 : conj (b z) = x * conj (β z) := by
      rw [hb, map_mul, hχz, conj_ofReal]
    have h9 : (x : ℂ) = 1 - r z * conj (r z) := by rw [hx, mul_conj']; push_cast; rfl
    rw [h6, h8, hχz, ← hx, hFz, ← hf]
    rw [hχz, ← hx] at h5
    push_cast
    rw [← mul_conj' (α z), ← mul_conj' (β z)]
    linear_combination (2 * r z * conj (β z)) * h5 - 4 * β z * conj (β z) * h9
  have hr1 : ‖r z‖ ≤ 1 := hz
  have hα1 := h.norm_le_one z
  have hx0 : 0 ≤ x := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hr1)
  have hx1 : x ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hf0 : 0 ≤ f := mul_nonneg hκ.le (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hα1))
  have hf1 : f ≤ κ := mul_le_of_le_one_right hκ.le (sub_le_self _ (sq_nonneg _))
  have hbn : ‖b z‖ ^ 2 = x ^ 2 * ‖β z‖ ^ 2 := by
    rw [hb, norm_mul, hχz, Complex.norm_real, Real.norm_of_nonneg hx0, mul_pow]
  have h10 : (r z * conj (β z) * del q b z).re ≤ ‖β z‖ * ‖del q b z‖ := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_conj]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  have h11 : -‖β z‖ ≤ (conj (r z) * α z * conj (β z)).re := by
    refine (neg_le_neg ?_).trans (abs_le.1 (abs_re_le_norm _)).1
    rw [norm_mul, norm_mul, norm_conj, norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hr1 (norm_nonneg _) hα1)
  have hc := h.curvature_eq z
  rw [← hf] at hc
  change _ ≤ Δ (fun w => ‖b w‖ ^ 2) z
  rw [PlaneVortex.laplacian_norm_sq hq hbs, h7, add_re, sub_re, ofReal_re, re_ofReal_mul,
    re_ofReal_mul, hbn, show 4 * (wirtinger q z).im = 2 * f by linarith]
  have h12 : 0 ≤ (‖del q b z‖ - 2 * ‖β z‖) ^ 2 := sq_nonneg _
  have h13 : -(4 * κ * (‖β z‖ ^ 2 + 1)) ≤
      8 * (x * f) * (conj (r z) * α z * conj (β z)).re := by
    have h14 : x * f ≤ κ := (mul_le_of_le_one_left hf0 hx1).trans hf1
    have h15 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ 8 * (x * f))
    have h16 := mul_le_mul_of_nonneg_right h14 (norm_nonneg (β z))
    linarith [mul_nonneg hκ.le (sq_nonneg (‖β z‖ - 1))]
  have h17 : 6 * (x ^ 2 * f * ‖β z‖ ^ 2) ≤ 6 * κ * ‖β z‖ ^ 2 := by
    have h18 : x ^ 2 * f ≤ κ := (mul_le_of_le_one_left hf0 (pow_le_one₀ hx0 hx1)).trans hf1
    linarith [mul_le_mul_of_nonneg_right h18 (sq_nonneg ‖β z‖)]
  have h19 : 0 ≤ 4 * x ^ 2 * κ * ‖α z‖ ^ 2 * ‖β z‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖dbar q b z‖]

/-- **The covariant derivative of a vortex is bounded.** -/
theorem IsVortex.exists_norm_del_le (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ C, ∀ z, ‖del q α z‖ ≤ C := by
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  have hβ : ContDiff ℝ ∞ (del q α) := (contDiff_del hq hα).1
  set Λ : ℝ := 13 + 10 * κ with hΛ
  have hΛ0 : 0 < Λ := by positivity
  refine ⟨√((2 * Λ + 4) * κ + Λ), fun z₀ => Real.le_sqrt_of_sq_le ?_⟩
  set b : ℂ → ℂ := fun w => (1 - (w - z₀) * conj (w - z₀)) * del q α w with hb
  have hr : ContDiff ℝ ∞ fun w : ℂ => w - z₀ := contDiff_id.sub contDiff_const
  have hbs : ContDiff ℝ ∞ b :=
    (contDiff_const.sub (hr.mul (conjCLE.contDiff.comp hr))).mul hβ
  have hbn (w : ℂ) : ‖b w‖ = |1 - ‖w - z₀‖ ^ 2| * ‖del q α w‖ := by
    rw [hb, norm_mul, mul_conj', ← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  set Q : ℂ → ℝ := fun w => ‖b w‖ ^ 2 + Λ * ‖α w‖ ^ 2 with hQ
  have hQs : Continuous Q := by
    have := hbs.continuous
    have := hα.continuous
    fun_prop
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall z₀ 1).exists_isMaxOn
    (nonempty_closedBall.2 zero_le_one) hQs.continuousOn
  have h0 : ‖del q α z₀‖ ^ 2 ≤ Q z₀ := by
    have : ‖b z₀‖ = ‖del q α z₀‖ := by simp [hbn]
    rw [hQ]
    dsimp only
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  refine h0.trans ((hmax (mem_closedBall_self zero_le_one)).trans ?_)
  have hα1 : ‖α z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h.norm_le_one z)
  rcases (mem_closedBall_iff_norm.1 hz).lt_or_eq with hz1 | hz1
  swap
  · have : ‖b z‖ = 0 := by simp [hbn, hz1]
    simp only [hQ, this]
    linarith [mul_le_mul_of_nonneg_left hα1 hΛ0.le, mul_pos (by positivity : 0 < 2 * Λ + 4) hκ]
  have hmax' : IsLocalMax Q z :=
    hmax.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_iff_norm.2 hz1))
  have hb2 := (contDiff_infty.1 (hbs.norm_sq ℝ) 2).contDiffAt (x := z)
  have hα2 := (contDiff_infty.1 (hα.norm_sq ℝ) 2).contDiffAt (x := z)
  have hΔ : Δ Q z = Δ (fun w => ‖b w‖ ^ 2) z + Λ * Δ (fun w => ‖α w‖ ^ 2) z := by
    rw [← smul_eq_mul, ← laplacian_smul Λ hα2]
    exact hb2.laplacian_add (hα2.const_smul Λ)
  have h1 := hmax'.laplacian_nonpos (hb2.add (hα2.const_smul Λ))
  rw [hΔ, h.laplacian_norm_sq] at h1
  have h2 := h.le_laplacian_cutoff hκ hz1.le
  have h3 : ‖b z‖ ^ 2 ≤ ‖del q α z‖ ^ 2 := by
    rw [hbn, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
      (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz1.le)) (sub_le_self _ (sq_nonneg _)))
  have h4 : (1 - ‖α z‖ ^ 2) * ‖α z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖α z‖]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * Λ * κ)
  have h6 : Λ * ‖del q α z‖ ^ 2 = (12 + 10 * κ) * ‖del q α z‖ ^ 2 + ‖del q α z‖ ^ 2 := by
    rw [hΛ]; ring
  have h7 : ‖del q α z‖ ^ 2 ≤ (2 * Λ + 4) * κ := by linarith
  calc Q z ≤ (2 * Λ + 4) * κ + Λ * 1 := add_le_add (h3.trans h7) (by gcongr)
    _ = _ := by ring

/-- The derivative of the squared norm of a vortex. -/
theorem IsVortex.fderiv_norm_sq (h : IsVortex κ q α) (z v : ℂ) :
    fderiv ℝ (fun w => ‖α w‖ ^ 2) z v = (del q α z * conj (α z) * v).re := by
  have hα := h.contDiff_section.differentiable (by simp) z
  have hρ : HasFDerivAt (fun w => ((‖α w‖ ^ 2 : ℝ) : ℂ))
      (ofRealCLM.comp (fderiv ℝ (fun w => ‖α w‖ ^ 2) z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hα.norm_sq ℝ).hasFDerivAt
  obtain ⟨h1, h2⟩ := wirtinger_mul_conj (q := q) hα hα
  rw [h.dbar_eq_zero] at h1 h2
  apply ofReal_injective
  rw [← ofRealCLM_apply, ← ContinuousLinearMap.comp_apply, ← hρ.fderiv]
  simp_rw [ofReal_pow, ← mul_conj']
  rw [fderiv_apply_eq, re_eq_add_conj]
  simp only [map_mul, conj_conj, map_zero, mul_zero, zero_mul, add_zero, zero_add] at h1 h2 ⊢
  linear_combination v / 2 * h1 + conj v / 2 * h2

theorem IsVortex.norm_fderiv_norm_sq (h : IsVortex κ q α) (z : ℂ) :
    ‖fderiv ℝ (fun w => ‖α w‖ ^ 2) z‖ = ‖del q α z‖ * ‖α z‖ := by
  have hn : ‖del q α z * conj (α z)‖ = ‖del q α z‖ * ‖α z‖ := by rw [norm_mul, norm_conj]
  rw [← hn]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) ?_
  · rw [h.fderiv_norm_sq, ← norm_mul]
    exact abs_re_le_norm _
  · have h1 := (fderiv ℝ (fun w => ‖α w‖ ^ 2) z).le_opNorm (conj (del q α z * conj (α z)))
    rw [h.fderiv_norm_sq, mul_conj', norm_conj, ← ofReal_pow, ofReal_re, norm_pow, norm_norm,
      sq] at h1
    rcases (norm_nonneg (del q α z * conj (α z))).eq_or_lt with h2 | h2
    · exact h2 ▸ norm_nonneg _
    · exact le_of_mul_le_mul_right h1 h2

/-- **The norm of a vortex tends to one at infinity.** -/
theorem IsVortex.tendsto_norm (h : IsVortex κ q α) (hκ : 0 < κ) :
    Filter.Tendsto (fun z => ‖α z‖) (Filter.cocompact ℂ) (nhds 1) := by
  obtain ⟨C, hC⟩ := h.exists_norm_del_le hκ
  have hs : ContDiff ℝ ∞ fun z => 1 - ‖α z‖ ^ 2 :=
    contDiff_const.sub (h.contDiff_section.norm_sq ℝ)
  have hl : LipschitzWith C.toNNReal fun z => 1 - ‖α z‖ ^ 2 := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hs.differentiable (by simp)) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_const_sub, norm_neg, h.norm_fderiv_norm_sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.norm_le_one z)).trans
      ((hC z).trans (Real.le_coe_toNNReal C))
  have h0 := hl.uniformContinuous.tendsto_zero_of_integrable h.integrable
  have h1 := (h0.const_sub 1).sqrt
  simpa using h1

end SeibergWitten.PlaneVortex
