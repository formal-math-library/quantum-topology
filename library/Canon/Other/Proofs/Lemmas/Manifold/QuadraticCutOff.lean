import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cutting a function off to its second order part at a non-degenerate critical point

A smooth function with a non-degenerate critical point at the origin can be changed inside an
arbitrarily small ball so that it is exactly its second order part near the origin and has no
other critical point in that ball: the remainder is of higher order, so multiplying it with a
cut-off function disturbs the derivative by less than the size of the linear part.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The derivative of half a symmetric bilinear form on the diagonal. -/
theorem hasFDerivAt_half_bilinear (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) (y : E) :
    HasFDerivAt (fun y => (1 / 2 : ℝ) * B y y) (B y) y := by
  refine ((B.hasFDerivAt.clm_apply (hasFDerivAt_id y)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp [hB v y]
  ring

/-- A smooth function with a non-degenerate critical point of value zero at the origin agrees
outside a small ball with a smooth function which is half its second derivative near the origin
and has no other critical point in the ball. -/
theorem exists_quadratic_cutOff {g : E → ℝ} {V : Set E} (hV : IsOpen V) (h0V : (0 : E) ∈ V)
    (hg : ContDiffOn ℝ ∞ g V) (h0 : g 0 = 0) (h1 : fderiv ℝ g 0 = 0)
    (h2 : Injective (fderiv ℝ (fderiv ℝ g) 0)) :
    ∃ r > 0, closedBall (0 : E) r ⊆ V ∧ ∃ G : E → ℝ, ContDiffOn ℝ ∞ G V ∧
      (∀ y, r ≤ ‖y‖ → G y = g y) ∧
      (∀ᶠ y in 𝓝 0, G y = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ g) 0 y y) ∧
      ∀ y, ‖y‖ ≤ r → y ≠ 0 → fderiv ℝ G y ≠ 0 := by
  set B := fderiv ℝ (fderiv ℝ g) 0 with hBdef
  have hg0 : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt (hV.mem_nhds h0V)
  have hB : ∀ u v, B u v = B v u := fun u v => hg0.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) u v
  have hd : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg0.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ y, ‖y‖ ≤ K * ‖B y‖ := by
    obtain ⟨K, hKpos, hK⟩ := B.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 h2)
    exact ⟨K, hKpos, fun y => by simpa using hK.le_mul_dist y 0⟩
  let χ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.contDiff.continuous_fderiv (n := 1)
    (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ε : ℝ := 1 / (2 * K * (1 + C)) with hε
  have hεpos : 0 < ε := by positivity
  -- the derivative of the remainder is small
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ y, ‖y‖ < δ → y ∈ V ∧ ‖fderiv ℝ g y - B y‖ ≤ ε * ‖y‖ := by
    have h := hd.hasFDerivAt.isLittleO.def hεpos
    simp only [h1, sub_zero] at h
    obtain ⟨δ, hδ, h'⟩ := Metric.eventually_nhds_iff.1 ((hV.eventually_mem h0V).and h)
    exact ⟨δ, hδ, fun y hy => h' (by simpa using hy)⟩
  set R : E → ℝ := fun y => g y - (1 / 2 : ℝ) * B y y with hR
  have hdR : ∀ y, ‖y‖ < δ → HasFDerivAt R (fderiv ℝ g y - B y) y := fun y hy =>
    ((hg.contDiffAt (hV.mem_nhds (hδ y hy).1)).differentiableAt (by simp)).hasFDerivAt.sub
      (hasFDerivAt_half_bilinear B hB y)
  have hRle : ∀ y, ‖y‖ < δ → |R y| ≤ ε * ‖y‖ * ‖y‖ := fun y hy => by
    have h := (convex_closedBall (0 : E) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := R) (C := ε * ‖y‖)
        (fun z hz => (hdR z (lt_of_le_of_lt (by simpa using hz) hy)).hasFDerivWithinAt)
      (fun z hz => ((hδ z (lt_of_le_of_lt (by simpa using hz) hy)).2).trans
        (mul_le_mul_of_nonneg_left (by simpa using hz) hεpos.le))
      (mem_closedBall_self (norm_nonneg y)) (by simp : y ∈ closedBall (0 : E) ‖y‖)
    simpa [hR, h0] using h
  set r : ℝ := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  set ψ : E → ℝ := fun y => χ (r⁻¹ • y) with hψ
  have hψd : ∀ y,
    HasFDerivAt ψ ((fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) y :=
    fun y => ((χ.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul r⁻¹)
  refine ⟨r, hr0, fun y hy => (hδ y ?_).1,
    fun y => (1 / 2 : ℝ) * B y y + (1 - ψ y) * R y, ?_, ?_, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right] at hy
    linarith
  · have hq : ContDiff ℝ ∞ fun y => (1 / 2 : ℝ) * B y y :=
      contDiff_const.mul (B.contDiff.clm_apply contDiff_id)
    exact hq.contDiffOn.add ((contDiffOn_const.sub
      (χ.contDiff.comp (contDiff_id.const_smul r⁻¹)).contDiffOn).mul (hg.sub hq.contDiffOn))
  · intro y hy
    have : ψ y = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
      exact (le_inv_mul_iff₀ hr0).2 (by simpa [χ] using hy))
    simp [this, hR]
  · filter_upwards [closedBall_mem_nhds (0 : E) (by positivity : (0 : ℝ) < r / 2)] with y hy
    have : ψ y = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
      rw [mem_closedBall, dist_zero_right] at hy
      exact (inv_mul_le_iff₀ hr0).2 (by simpa [χ] using by linarith))
    simp [this]
  · intro y hy hy0 hzero
    have hyδ : ‖y‖ < δ := by linarith
    have hG := (hasFDerivAt_half_bilinear B hB y).add (((hψd y).const_sub 1).mul (hdR y hyδ))
    replace hzero := hG.fderiv.symm.trans hzero
    rw [add_eq_zero_iff_eq_neg] at hzero
    have hψ01 : |1 - ψ y| ≤ 1 := abs_le.2
      ⟨by linarith [χ.le_one (x := r⁻¹ • y)], by linarith [χ.nonneg (x := r⁻¹ • y)]⟩
    have hψn : ‖(fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤ C * r⁻¹ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <| mul_le_mul (hC _) (by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
          exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)
        (norm_nonneg _) hC0
    have key : ‖B y‖ ≤ ε * (1 + C) * ‖y‖ := by
      rw [hzero, norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |1 - ψ y| * ‖fderiv ℝ g y - B y‖ + |R y| *
            ‖(fderiv ℝ χ (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖
          ≤ 1 * (ε * ‖y‖) + (ε * ‖y‖ * ‖y‖) * (C * r⁻¹) :=
            add_le_add (mul_le_mul hψ01 (hδ y hyδ).2 (norm_nonneg _) one_pos.le)
              (mul_le_mul (hRle y hyδ) hψn (norm_nonneg _) (by positivity))
        _ ≤ ε * (1 + C) * ‖y‖ := by
            have : ‖y‖ * r⁻¹ ≤ 1 := (mul_inv_le_iff₀ hr0).2 (by linarith)
            nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ ε * ‖y‖ * C)]
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have : ‖y‖ ≤ K * (ε * (1 + C) * ‖y‖) :=
      (hK y).trans (mul_le_mul_of_nonneg_left key hK0.le)
    have hKε : K * (ε * (1 + C)) = 1 / 2 := by rw [hε]; field_simp
    nlinarith

end Canon
