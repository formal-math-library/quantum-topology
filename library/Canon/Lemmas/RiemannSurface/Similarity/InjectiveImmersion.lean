/-
An injective curve is immersed.
-/
import Canon.Lemmas.RiemannSurface.Similarity.Coincidence

/-!
# Injective curves

A critical point of a curve that is not constant is a zero of positive order of its derivative in
the frame of the structure.  The difference quotients are near the derivative and have no zero
where the curve is injective, and a zero of positive order winds, so a critical point is no point
of injectivity.

## Main results

* `CauchyTransform.fderiv_ne_zero_of_injOn`.
-/

open Set Filter Complex Metric
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace CauchyTransform

/-- The difference quotients along the real axis converge to the derivative, jointly in the
point. -/
theorem tendsto_differenceQuotient {f : ℂ → ℂ} {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hf : HasStrictFDerivAt f L z) :
    Tendsto (fun a : ℝ × ℂ => (f (a.2 + a.1) - f a.2) / (a.1 : ℂ)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 z)
      (𝓝 (L 1)) := by
  have h1 : Tendsto (fun a : ℝ × ℂ => (a.2 + (a.1 : ℂ), a.2)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 z)
      (𝓝 (z, z)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_snd
    simpa using tendsto_snd.add
      (((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).comp tendsto_fst)
  have h2 := hf.isLittleO.comp_tendsto h1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h2.bound (half_pos hε),
    tendsto_fst.eventually (eventually_nhdsWithin_of_forall fun (h : ℝ) (hh : h ∈ ({0}ᶜ : Set ℝ)) =>
      (mem_compl_singleton_iff.1 hh))] with a ha hne
  simp only [Function.comp_apply, add_sub_cancel_left] at ha
  have hL : L (a.1 : ℂ) = (a.1 : ℂ) * L 1 := by
    rw [show ((a.1 : ℂ)) = a.1 • (1 : ℂ) by simp [Complex.real_smul], map_smul]
    simp [Complex.real_smul]
  have hne' : (a.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hne
  rw [dist_eq_norm, show (f (a.2 + a.1) - f a.2) / (a.1 : ℂ) - L 1 =
    (f (a.2 + a.1) - f a.2 - L (a.1 : ℂ)) / (a.1 : ℂ) by rw [hL]; field_simp, norm_div]
  calc _ ≤ ε / 2 * ‖(a.1 : ℂ)‖ / ‖(a.1 : ℂ)‖ :=
        div_le_div_of_nonneg_right ha (norm_nonneg _)
    _ < ε := by rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hne')]; linarith

/-- **An injective curve is immersed.** -/
theorem fderiv_ne_zero_of_injOn {J : ℂ × ℂ → ℂ →L[ℝ] ℂ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h : IsCurveAt J f z₀) {U : Set ℂ} (hU : U ∈ 𝓝 z₀) (hinj : InjOn f U) :
    fderiv ℝ f z₀ 1 ≠ 0 := by
  intro h0
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, f z = f z₀ := fun hc => by
    obtain ⟨z, ⟨hz, hzU⟩, hzne⟩ := (((hc.and (eventually_mem_set.2 hU)).filter_mono
      (nhdsWithin_le_nhds (s := {z₀}ᶜ))).and self_mem_nhdsWithin).exists
    exact hzne (hinj hzU (mem_of_mem_nhds hU) hz)
  obtain ⟨c, hc⟩ := exists_equation_fderiv h
  have hv : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (fun z => fderiv ℝ f z 1) z := by
    filter_upwards [h.smooth.eventually (by simp)] with z hz
    exact (hz.fderiv_right (m := 2) le_rfl).clm_apply contDiffAt_const
  rcases eventually_eq_zero_or_exists_pow_of_field h.contDiffAt_field h.sq_field h.positive hv hc
    with hz | ⟨m, q, hq, hqc, hqm⟩
  · obtain ⟨z, hz1, hz2⟩ :=
      ((eventually_regular h hne).and (hz.filter_mono nhdsWithin_le_nhds)).exists
    exact one_ne_zero (hz1.1 (by rw [hz2, map_zero]))
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => by
    have := hqm.self_of_nhds
    rw [h0, map_zero, hm, pow_zero, one_mul] at this
    exact hq this.symm
  set G : ℂ → ℂ →L[ℝ] ℂ := fun z => J (z, f z)
  obtain ⟨K, hK, hKev⟩ := exists_le_norm_frame (j := G) h.contDiffAt_field.continuousAt h.positive
  have hGc : ∀ᶠ z in 𝓝 z₀, ContinuousAt G z :=
    (h.contDiffAt_field.eventually (by simp)).mono fun z hz => hz.continuousAt
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hqm.and (hqc.and
    ((hqc.self_of_nhds.eventually_ne hq).and (hKev.and (hGc.and
      ((eventually_mem_set.2 hU).and (h.smooth.eventually (by simp))))))))
  choose hqz hqc' hq0 hKz hjc hbU hsm using hball
  set r := R / 3
  have hr : 0 < r := by positivity
  have hRr : 2 * r < R := by linarith [show r = R / 3 from rfl]
  have hsph : sphere z₀ r ⊆ ball z₀ R := fun z hz => by
    rw [mem_sphere] at hz
    rw [mem_ball, hz]
    linarith
  set d : ℝ → ℂ → ℂ := fun s z => frame (G z) ((f (z + s) - f z) / (s : ℂ))
  set d₀ : ℂ → ℂ := fun z => (z - z₀) ^ m * q z
  have hd₀ne : ∀ z ∈ sphere z₀ r, d₀ z ≠ 0 := fun z hz =>
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_sphere hz hr.ne'))) (hq0 z (hsph hz))
  have hframe : Continuous fun T : ℂ →L[ℝ] ℂ => frame T := by
    unfold frame
    fun_prop
  have hall : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z ∈ sphere z₀ r, ‖d s z / d₀ z - 1‖ < 1 := by
    refine (isCompact_sphere z₀ r).induction_on (p := fun A => ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ z ∈ A,
      z ∈ sphere z₀ r → ‖d s z / d₀ z - 1‖ < 1) ?_ ?_ ?_ ?_ |>.mono fun n hn z hz => hn z hz hz
    · exact Eventually.of_forall fun n z hz => hz.elim
    · exact fun A B hAB hB => hB.mono fun n hn z hz => hn z (hAB hz)
    · exact fun A B hA hB => (hA.and hB).mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z)
    intro z hz
    have hzR := hsph hz
    have t1 := tendsto_differenceQuotient ((hsm z hzR).hasStrictFDerivAt (by norm_num))
    have t2 : Tendsto (fun a : ℝ × ℂ => frame (G a.2)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 z)
        (𝓝 (frame (G z))) :=
      ((hframe.continuousAt.tendsto).comp (hjc z hzR).tendsto).comp tendsto_snd
    have t3 : Tendsto (fun a : ℝ × ℂ => d₀ a.2) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 z) (𝓝 (d₀ z)) :=
      ((((continuousAt_id.sub continuousAt_const).pow m).mul (hqc' z hzR)).tendsto).comp tendsto_snd
    have t12 := (isBoundedBilinearMap_apply.continuous.tendsto
      (frame (G z), fderiv ℝ f z 1)).comp (t2.prodMk_nhds t1)
    have hlt : ‖(frame (G z) (fderiv ℝ f z 1)) / d₀ z - 1‖ < 1 := by
      rw [show frame (G z) (fderiv ℝ f z 1) = d₀ z from hqz z hzR, div_self (hd₀ne z hz)]
      simp
    obtain ⟨qa, hqa, qb, hqb, hqab⟩ := eventually_prod_iff.1
      ((((t12.div t3 (hd₀ne z hz)).sub_const 1).norm).eventually (gt_mem_nhds hlt))
    exact ⟨{y | qb y}, mem_nhdsWithin_of_mem_nhds hqb,
      hqa.mono fun n hn y hy _ => hqab hn hy⟩
  obtain ⟨s, ⟨hs, hsne⟩, hsmall⟩ := ((hall.and self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_norm_sub_lt (0 : ℝ) hr))).exists
  rw [sub_zero, Real.norm_eq_abs] at hsmall
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hsne
  -- on the disc the quotient has no zero
  have hshift : ∀ z ∈ ball z₀ (2 * r), z + (s : ℂ) ∈ ball z₀ R ∧ z ∈ ball z₀ R := fun z hz => by
    rw [mem_ball] at hz
    refine ⟨mem_ball.2 ((dist_triangle (z + s) z z₀).trans_lt ?_), mem_ball.2 (hz.trans hRr)⟩
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    linarith [show r = R / 3 from rfl]
  have hdne : ∀ z ∈ ball z₀ (2 * r), d s z ≠ 0 := fun z hz h' => by
    obtain ⟨hz1, hz2⟩ := hshift z hz
    have h2 := hKz z hz2 ((f (z + s) - f z) / (s : ℂ))
    rw [show frame (G z) ((f (z + s) - f z) / (s : ℂ)) = 0 from h', norm_zero, mul_zero,
      norm_le_zero_iff, div_eq_zero_iff, sub_eq_zero] at h2
    have := hinj (hbU _ hz1) (hbU _ hz2) (h2.resolve_right hs0)
    simp only [add_eq_left] at this
    exact hs0 this
  have hfc : ∀ z ∈ ball z₀ R, ContinuousAt f z := fun z hz => (hsm z hz).continuousAt
  have hdc : ContinuousOn (d s) (ball z₀ (2 * r)) := fun z hz => by
    obtain ⟨hz1, hz2⟩ := hshift z hz
    refine ((hframe.continuousAt.comp (hjc z hz2)).clm_apply ?_).continuousWithinAt
    exact (((hfc _ hz1).comp (f := fun a : ℂ => a + (s : ℂ)) (by fun_prop)).sub
      (hfc z hz2)).div_const _
  have hsph2 : sphere z₀ r ⊆ ball z₀ (2 * r) := fun z hz => by
    rw [mem_sphere] at hz
    rw [mem_ball, hz]
    linarith
  have hsimple : IsSimplyConnected (ball z₀ (2 * r)) := by
    have := (convex_ball z₀ (2 * r)).contractibleSpace ⟨z₀, mem_ball_self (by positivity)⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLc, hL⟩ := exists_continuousOn_eqOn_exp_comp hsimple isOpen_ball hdc
    (by rintro ⟨z, hz, h'⟩; exact hdne z hz h')
  obtain ⟨Lq, hLqc, hLq⟩ := exists_continuousOn_eqOn_exp_comp hsimple isOpen_ball
    (g := q) (fun z hz => (hqc' z (hshift z hz).2).continuousWithinAt)
    (by rintro ⟨z, hz, h'⟩; exact hq0 z (hshift z hz).2 h')
  refine not_exists_log_pow (z₀ := z₀) hr hm
    (g := fun z => L z - log (d s z / d₀ z) - Lq z) ?_ fun (z : ℂ) (hz : z ∈ sphere z₀ r) => ?_
  · refine ((hLc.mono hsph2).sub (ContinuousOn.clog ?_ fun z hz => ?_)).sub (hLqc.mono hsph2)
    · exact (hdc.mono hsph2).div (fun z hz => (((continuousAt_id.sub continuousAt_const).pow m).mul
        (hqc' z (hsph hz))).continuousWithinAt) hd₀ne
    · have h' := mem_slitPlane_of_norm_lt_one (hs z hz)
      rwa [add_sub_cancel] at h'
  · have h1 : d s z / d₀ z ≠ 0 := div_ne_zero (hdne z (hsph2 hz)) (hd₀ne z hz)
    have e1 : exp (L z) = d s z := hL (hsph2 hz)
    have e2 : exp (Lq z) = q z := hLq (hsph2 hz)
    rw [exp_sub, exp_sub, exp_log h1, e1, e2]
    have := hdne z (hsph2 hz)
    have := hq0 z (hsph hz)
    have := hd₀ne z hz
    simp only [d₀] at *
    field_simp

end CauchyTransform
