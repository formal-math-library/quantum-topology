/-
Vortices with the same zeros differ by a change of gauge.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Gradient
import Canon.Lemmas.StatementNotions.ChernForm.TwistedDifferential.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Uniqueness of vortices

For a vortex `P exp u` with a polynomial `P` the Laplacian of the real part of `u` is determined by
the norm of the vortex. So the difference of the real parts for two vortices with the same `P` is
subharmonic where it is positive, and it vanishes at infinity.

## Main results

* `SeibergWitten.PlaneVortex.nonpos_of_laplacian_nonneg`: the maximum principle on the plane.
* `SeibergWitten.PlaneVortex.IsVortex.exists_gauge`: vortices with the same zeros differ by a change
  of gauge.
-/

open Complex Filter InnerProductSpace Laplacian Metric Set StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ}

/-- At a local maximum the Laplacian is not positive. -/
theorem laplacian_nonpos_of_isLocalMax {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (h : IsLocalMax f z) : Δ f z ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  exact add_nonpos (StatementNotions.fderiv_fderiv_nonpos_of_isLocalMax hf h 1)
    (StatementNotions.fderiv_fderiv_nonpos_of_isLocalMax hf h I)

/-- The Laplacian of the squared distance from zero. -/
theorem laplacian_norm_sq_self (z : ℂ) : Δ (fun w : ℂ => ‖w‖ ^ 2) z = 4 := by
  have h0 : dbar (fun _ => 0) (fun w => w) = fun _ => 0 := funext fun w => by
    simp [dbar, (wirtinger_of_differentiableAt (z := w) differentiableAt_fun_id).2]
  have h1 : del (fun _ => 0) (fun w => w) z = 2 := by
    simp [del, (wirtinger_of_differentiableAt (z := z) differentiableAt_fun_id).1]
  have h2 : wirtinger (fun _ => 0) z = 0 := by simp [wirtinger]
  rw [laplacian_norm_sq (q := fun _ => 0) contDiff_const contDiff_fun_id, h0, h1, h2, del, h2]
  norm_num

/-- **Maximum principle**: a function that vanishes at infinity and is subharmonic where it is
positive is nowhere positive. -/
theorem nonpos_of_laplacian_nonneg {d : ℂ → ℝ} (hd : ContDiff ℝ 2 d)
    (h0 : Tendsto d (cocompact ℂ) (𝓝 0)) (h : ∀ z, 0 < d z → 0 ≤ Δ d z) (z : ℂ) : d z ≤ 0 := by
  by_contra hz
  have hM : 0 < d z := not_le.1 hz
  obtain ⟨R, hR0, hR⟩ : ∃ R, ‖z‖ < R ∧ ∀ w, R ≤ ‖w‖ → d w < d z / 2 := by
    obtain ⟨r, hr⟩ := closedBall_compl_subset_of_mem_cocompact
      (h0.eventually (gt_mem_nhds (half_pos hM))) 0
    refine ⟨max r ‖z‖ + 1, by linarith [le_max_right r ‖z‖], fun w hw => hr fun hw' => ?_⟩
    linarith [mem_closedBall_zero_iff.1 hw', le_max_left r ‖z‖]
  have hRp : 0 < R := (norm_nonneg z).trans_lt hR0
  set c := d z / (4 * R ^ 2) with hc
  have hc0 : 0 < c := by positivity
  have hcR : c * R ^ 2 = d z / 4 := by rw [hc]; field_simp
  have he : ContDiff ℝ 2 fun w : ℂ => d w + c * ‖w‖ ^ 2 :=
    hd.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨z, mem_closedBall_zero_iff.2 hR0.le⟩ he.continuous.continuousOn
  have hzw : d z ≤ d w + c * ‖w‖ ^ 2 :=
    (le_add_of_nonneg_right (by positivity)).trans (hmax (mem_closedBall_zero_iff.2 hR0.le))
  have hwR : c * ‖w‖ ^ 2 ≤ d z / 4 := by
    rw [← hcR]
    have := mem_closedBall_zero_iff.1 hw
    gcongr
  have hwR' : ‖w‖ < R := by
    by_contra hw'
    linarith [hR w (not_lt.1 hw')]
  have h1 := laplacian_nonpos_of_isLocalMax he.contDiffAt
    (hmax.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hwR')))
  have h2 : Δ (fun w : ℂ => d w + c * ‖w‖ ^ 2) w = Δ d w + c * 4 := by
    refine (hd.contDiffAt.laplacian_add (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt).trans
      (congrArg (Δ d w + ·) ?_)
    exact (laplacian_smul c (contDiff_norm_sq ℝ).contDiffAt).trans
      (congrArg (c * ·) (laplacian_norm_sq_self w))
  linarith [h w (by linarith)]

section Polynomial

variable {P : Polynomial ℂ} {u : ℂ → ℂ}

/-- The connection of a vortex `P exp u` is determined by `u`. -/
theorem IsVortex.two_mul_wirtingerBar (h : IsVortex κ q α) (hP : P ≠ 0) (hu : ContDiff ℝ ∞ u)
    (hα : ∀ z, α z = P.eval z * exp (u z)) (z : ℂ) : 2 * wirtingerBar u z = I * q z := by
  have hd : Dense {z : ℂ | P.eval z = 0}ᶜ :=
    ((P.rootSet_finite ℂ).subset fun z (hz : P.eval z = 0) =>
      (Polynomial.mem_rootSet_of_ne hP).2 (by simpa using hz)).countable.dense_compl ℝ
  have hc : Continuous (wirtingerBar u) := (contDiff_wirtinger hu).2.continuous
  refine congrFun (Continuous.ext_on hd (continuous_const.mul hc)
    (continuous_const.mul h.contDiff_connection.continuous) fun w hw => ?_) z
  have hu' := hu.differentiable (by simp) w
  have hPw : DifferentiableAt ℂ (fun z => P.eval z) w := P.differentiableAt
  have h1 := (wirtinger_comp (f := exp) (g := u) (z := w)
    ((differentiable_exp (𝕜 := ℂ)).differentiableAt.restrictScalars ℝ) hu').2
  have he := wirtinger_of_differentiableAt (f := exp) (z := u w) differentiable_exp.differentiableAt
  rw [he.1, he.2, zero_mul, add_zero, Complex.deriv_exp] at h1
  have h2 := (wirtinger_mul (hPw.restrictScalars ℝ) hu'.cexp).2
  rw [(wirtinger_of_differentiableAt hPw).2, zero_mul, zero_add] at h2
  have h3 := h.dbar_eq_zero w
  rw [dbar, show α = fun z => P.eval z * exp (u z) from funext hα, h2] at h3
  refine mul_left_cancel₀ (mul_ne_zero hw (exp_ne_zero (u w))) ?_
  change P.eval w * exp (u w) * (2 * wirtingerBar u w) = P.eval w * exp (u w) * (I * q w)
  dsimp only at h3
  have h4 : wirtingerBar (fun z => exp (u z)) w = exp (u w) * wirtingerBar u w := h1
  rw [h4] at h3
  linear_combination h3

/-- The Laplacian of the real part of `u` for a vortex `P exp u`. -/
theorem IsVortex.laplacian_re (h : IsVortex κ q α) (hP : P ≠ 0) (hu : ContDiff ℝ ∞ u)
    (hα : ∀ z, α z = P.eval z * exp (u z)) (z : ℂ) :
    Δ (fun w => (u w).re) z = -(κ * (1 - ‖α z‖ ^ 2)) := by
  have h1 : Δ (fun w => (u w).re) z = (Δ u z).re :=
    (contDiff_infty.1 hu 2).contDiffAt.laplacian_CLM_comp_left (l := reCLM)
  have h2 : wirtingerBar u = fun w => I / 2 * q w := funext fun w => by
    linear_combination (h.two_mul_wirtingerBar hP hu hα w) / 2
  rw [h1, laplacian_eq_wirtinger (contDiff_infty.1 hu 2).contDiffAt,
    ← LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 hu 2), h2,
    (wirtinger_const_mul _ (h.contDiff_connection.differentiable (by simp) z)).1, ← h.curvature_eq]
  simp only [mul_re, mul_im, I_re, I_im, re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im]
  ring

/-- For two vortices `P exp u` and `P exp u'` the real part of `u'` is not greater than that of `u`.
-/
private theorem re_le (hκ : 0 < κ) {q' α' : ℂ → ℂ} (h : IsVortex κ q α) (h' : IsVortex κ q' α')
    {u' : ℂ → ℂ} (hP : P ≠ 0) (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    (hα : ∀ z, α z = P.eval z * exp (u z)) (hα' : ∀ z, α' z = P.eval z * exp (u' z)) (z : ℂ) :
    (u' z).re ≤ (u z).re := by
  have hn (w : ℂ) : ‖α' w‖ = ‖α w‖ * Real.exp ((u' w).re - (u w).re) := by
    rw [hα, hα', norm_mul, norm_mul, norm_exp, norm_exp, mul_assoc, ← Real.exp_add,
      add_sub_cancel]
  have hr {u : ℂ → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ 2 fun w => (u w).re :=
    reCLM.contDiff.comp (contDiff_infty.1 hu 2)
  refine sub_nonpos.1 (nonpos_of_laplacian_nonneg (d := fun w => (u' w).re - (u w).re)
    ((hr hu').sub (hr hu)) ?_ (fun w hw => ?_) z)
  · have hl := ((h'.tendsto_norm hκ).div (h.tendsto_norm hκ) one_ne_zero).log (by norm_num)
    rw [div_one, Real.log_one] at hl
    refine hl.congr' ?_
    filter_upwards [(h.tendsto_norm hκ).eventually_ne one_ne_zero] with w hw
    rw [Pi.div_apply, hn, mul_div_cancel_left₀ _ hw, Real.log_exp]
  · have h1 : Δ (fun w => (u' w).re - (u w).re) w =
        Δ (fun w => (u' w).re) w - Δ (fun w => (u w).re) w :=
      (hr hu').contDiffAt.laplacian_sub (hr hu).contDiffAt
    rw [h1, h.laplacian_re hP hu hα, h'.laplacian_re hP hu' hα']
    have h2 : ‖α w‖ ≤ ‖α' w‖ := by
      rw [hn]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hw.le)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hκ.le
    linarith

end Polynomial

/-- **Vortices with the same zeros differ by a change of gauge.** -/
theorem IsVortex.exists_gauge (hκ : 0 < κ) {q' α' : ℂ → ℂ} (h : IsVortex κ q α)
    (h' : IsVortex κ q' α') {P : Polynomial ℂ} {u u' : ℂ → ℂ} (hP : P ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hu' : ContDiff ℝ ∞ u')
    (hα : ∀ z, α z = P.eval z * exp (u z)) (hα' : ∀ z, α' z = P.eval z * exp (u' z)) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, α' z = exp (I * f z) * α z) ∧
      ∀ z, q' z = q z + 2 * wirtingerBar (fun w => (f w : ℂ)) z := by
  obtain ⟨f, hf, hfu⟩ : ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ ∀ z, u' z = u z + I * f z := by
    refine ⟨fun z => (u' z).im - (u z).im, (imCLM.contDiff.comp hu').sub (imCLM.contDiff.comp hu),
      fun z => ?_⟩
    have h1 := le_antisymm (re_le hκ h h' hP hu hu' hα hα' z) (re_le hκ h' h hP hu' hu hα' hα z)
    apply Complex.ext <;> simp [h1]
  refine ⟨f, hf, fun z => ?_, fun z => ?_⟩
  · rw [hα, hα', hfu, exp_add]
    ring
  · have hf' : DifferentiableAt ℝ (fun w => (f w : ℂ)) z :=
      ofRealCLM.differentiableAt.comp z (hf.differentiable (by simp) z)
    have h1 := h'.two_mul_wirtingerBar hP hu' hα' z
    rw [show u' = fun z => u z + I * f z from funext hfu,
      (wirtinger_add (hu.differentiable (by simp) z) (hf'.const_mul I)).2,
      (wirtinger_const_mul I hf').2] at h1
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination h.two_mul_wirtingerBar hP hu hα z - h1

end SeibergWitten.PlaneVortex
