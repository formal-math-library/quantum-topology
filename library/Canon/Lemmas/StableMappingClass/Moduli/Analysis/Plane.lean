/-
The Wirtinger derivatives, the Cauchy transform and Weyl's lemma in the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The operator `∂̄` in the plane

The facts about the Wirtinger derivative `∂̄` on which the analysis on a compact Riemann surface
rests: integration by parts in polar coordinates, the Cauchy transform as a right
inverse of `∂̄`, the energy identity and Weyl's lemma.

## Main results

* `integral_wirtingerBar_mul_of_punctured`: a cut-off function against a function holomorphic in
  a punctured disc gives the circle integral.
* `exists_wirtingerBar_eq`: the Cauchy transform.
* `exists_differentiableOn_ae_eq`: Weyl's lemma.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter Metric
open scoped Real Topology ContDiff ComplexConjugate Manifold

noncomputable section

/-- The chain rule for a holomorphic change of variable. -/
theorem wirtinger_comp_holomorphic {u w : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u (w z))
    (hw : DifferentiableAt ℂ w z) :
    wirtinger (u ∘ w) z = wirtinger u (w z) * deriv w z ∧
      wirtingerBar (u ∘ w) z = wirtingerBar u (w z) * conj (deriv w z) := by
  simp [wirtinger_comp hu (hw.restrictScalars ℝ), wirtinger_of_differentiableAt hw]

/-- The derivatives of a smooth function are smooth. -/
theorem contDiffOn_wirtinger {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (wirtinger f) U ∧ ContDiffOn ℝ ∞ (wirtingerBar f) U := by
  have hd : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U := fun v =>
    (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
  exact ⟨((hd 1).sub (contDiffOn_const.mul (hd I))).div_const 2,
    ((hd 1).add (contDiffOn_const.mul (hd I))).div_const 2⟩

/-- The derivatives of a smooth function are smooth. -/
theorem contDiff_wirtinger {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (wirtinger f) ∧ ContDiff ℝ ∞ (wirtingerBar f) := by
  simpa [contDiffOn_univ] using contDiffOn_wirtinger isOpen_univ (contDiffOn_univ.2 hf)

/-- The derivatives keep compact support. -/
theorem hasCompactSupport_wirtinger {f : ℂ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (wirtinger f) ∧ HasCompactSupport (wirtingerBar f) :=
  ⟨hf.mono' fun _ hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).1,
    hf.mono' fun _ hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).2⟩

/-- A derivative of a function with compact support has integral zero. -/
theorem integral_fderiv_apply_eq_zero {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : ℂ) : ∫ z, fderiv ℝ f z v = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℂ)) (g := f) (v := v) (by simp)
    (by simpa using ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _)
    fun z _ => (hf.differentiable one_ne_zero).differentiableAt
  simpa using h

/-- The two derivatives of a function with compact support have integral zero. -/
theorem integral_wirtinger_eq_zero {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ z, wirtinger f z = 0 ∧ ∫ z, wirtingerBar f z = 0 := by
  have hi : ∀ v, Integrable fun z => fderiv ℝ f z v := fun v =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  constructor
  · simp only [wirtinger, integral_div, integral_sub (hi 1) ((hi I).const_mul I),
      integral_const_mul, integral_fderiv_apply_eq_zero hf hc, mul_zero, sub_zero, zero_div]
  · simp only [wirtingerBar, integral_div, integral_add (hi 1) ((hi I).const_mul I),
      integral_const_mul, integral_fderiv_apply_eq_zero hf hc, mul_zero, add_zero, zero_div]

/-- Integration by parts in polar coordinates, outside a disc. -/
theorem setIntegral_wirtingerBar_div {F : ℂ → ℂ} (hF : ContDiffOn ℝ 1 F {0}ᶜ)
    (hc : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∫ z in {z : ℂ | ε < ‖z‖}, wirtingerBar F z / z =
      -(1 / 2 : ℂ) * ∫ θ in Ioo (-π) π, F (circleMap 0 ε θ) := by
  classical
  obtain ⟨R, hR, hsupp⟩ := hc.isBounded.subset_ball_lt ε 0
  set Φ : ℝ × ℝ → ℂ := fun p => circleMap 0 p.1 p.2 with hΦ
  have hΦc : Continuous Φ := by simp only [hΦ, circleMap]; fun_prop
  set dr : ℝ × ℝ → ℂ := fun p => fderiv ℝ F (Φ p) (Complex.exp (p.2 * I)) with hdr
  set dθ : ℝ × ℝ → ℂ := fun p => fderiv ℝ F (Φ p) (I * Complex.exp (p.2 * I)) with hdθ
  set S : Set (ℝ × ℝ) := Icc ε R ×ˢ Icc (-π) π with hS
  set T : Set (ℝ × ℝ) := Ioc ε R ×ˢ Ioo (-π) π with hT
  have hne : ∀ p ∈ S, Φ p ∈ ({0}ᶜ : Set ℂ) := fun p hp => by
    simp only [hΦ, mem_compl_iff, mem_singleton_iff]
    exact circleMap_ne_center (ne_of_gt (hε.trans_le (mem_prod.1 hp).1.1))
  have hcd : ∀ v : ℝ × ℝ → ℂ, Continuous v →
      ContinuousOn (fun p => fderiv ℝ F (Φ p) (v p)) S := fun v hv =>
    ((hF.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).comp hΦc.continuousOn
      hne).clm_apply hv.continuousOn
  have hTS : T ⊆ S := prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have hint : ∀ v : ℝ × ℝ → ℂ, Continuous v →
      IntegrableOn (fun p => fderiv ℝ F (Φ p) (v p)) T := fun v hv =>
    ((hcd v hv).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hTS
  -- the integrand in polar coordinates
  have hpolar : ∀ p : ℝ × ℝ, 0 < p.1 →
      (p.1 : ℂ) * (wirtingerBar F (Φ p) / Φ p) = 1 / 2 * dr p + I / 2 * dθ p := by
    intro p hp
    have he : Complex.exp (p.2 * I) ≠ 0 := Complex.exp_ne_zero _
    have hcj : conj (Complex.exp (p.2 * I)) = (Complex.exp (p.2 * I))⁻¹ := by
      rw [← Complex.exp_conj, ← Complex.exp_neg]; simp
    have hp' : (p.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [hdr, hdθ, fderiv_apply_eq F, map_mul, conj_I, hcj, hΦ, circleMap, zero_add]
    field_simp
    linear_combination (wirtinger F ((p.1 : ℂ) * Complex.exp (p.2 * I)) *
      Complex.exp (p.2 * I) ^ 2 -
      wirtingerBar F ((p.1 : ℂ) * Complex.exp (p.2 * I))) * (-1 : ℂ) * I_sq
  have hmeas : MeasurableSet {z : ℂ | ε < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integral_indicator hmeas, ← Complex.integral_comp_polarCoord_symm]
  have hsymm : ∀ p, Complex.polarCoord.symm p = Φ p := fun p => by
    simp [hΦ, circleMap, Complex.exp_mul_I]
  have hstep : ∫ p in polarCoord.target, p.1 • ({z : ℂ | ε < ‖z‖}.indicator
      (fun z => wirtingerBar F z / z) (Complex.polarCoord.symm p)) =
      ∫ p in T, (1 / 2 * dr p + I / 2 * dθ p) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := T)
      polarCoord.open_target.measurableSet (fun p hp => ?_) fun p hp => ?_]
    · refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) fun p hp => ?_
      have hp1 : ε < p.1 := (mem_prod.1 hp).1.1
      have hp0 : 0 < p.1 := hε.trans hp1
      rw [hsymm, indicator_of_mem, Complex.real_smul, hpolar p hp0]
      simpa [hΦ, abs_of_pos hp0] using hp1
    · exact mk_mem_prod (hε.trans (mem_prod.1 hp).1.1) (mem_prod.1 hp).2
    · obtain ⟨⟨hp0 : 0 < p.1, hp2⟩, hpT⟩ := hp
      rw [hsymm]
      by_cases hp1 : ε < p.1
      · have hR' : R < p.1 := lt_of_not_ge fun h => hpT ⟨⟨hp1, h⟩, hp2⟩
        have hz : Φ p ∉ tsupport F := fun h => by
          have := mem_ball_zero_iff.1 (hsupp h)
          simp only [hΦ, norm_circleMap_zero, abs_of_pos hp0] at this
          linarith
        simp [indicator, (wirtinger_of_notMem_tsupport hz).2]
      · rw [indicator_of_notMem (by simpa [hΦ, abs_of_pos hp0] using hp1), smul_zero]
  rw [hstep, integral_add ((hint (fun p => Complex.exp (p.2 * I)) (by fun_prop)).const_mul _)
    ((hint (fun p => I * Complex.exp (p.2 * I)) (by fun_prop)).const_mul _),
    integral_const_mul, integral_const_mul]
  -- along rays
  have hray : ∫ p in T, dr p = -∫ θ in Ioo (-π) π, F (circleMap 0 ε θ) := by
    have hI := hint (fun p => Complex.exp (p.2 * I)) (by fun_prop)
    rw [hT, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    rw [hT, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hI,
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    change ∫ r in Ioc ε R, dr (r, θ) = _
    rw [← intervalIntegral.integral_of_le hR.le]
    have hd : ∀ r ∈ uIcc ε R, HasDerivAt (fun r : ℝ => F (circleMap 0 r θ)) (dr (r, θ)) r := by
      intro r hr
      rw [uIcc_of_le hR.le] at hr
      have hz := hne (r, θ) (mk_mem_prod hr (Ioo_subset_Icc_self hθ))
      have hFd := (hF.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz)
      have hcm : HasDerivAt (fun r : ℝ => circleMap 0 r θ) (Complex.exp (θ * I)) r := by
        simpa [circleMap] using
          ((hasDerivAt_id r).ofReal_comp).mul_const (Complex.exp (θ * I))
      exact hFd.hasFDerivAt.comp_hasDerivAt r hcm
    have hcont : ContinuousOn (fun r => dr (r, θ)) (uIcc ε R) := by
      rw [uIcc_of_le hR.le]
      exact (hcd (fun p => Complex.exp (p.2 * I)) (by fun_prop)).comp
        (f := fun r : ℝ => (r, θ)) (by fun_prop) fun r hr => mk_mem_prod hr (Ioo_subset_Icc_self hθ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have hzR : circleMap 0 R θ ∉ tsupport F := fun h => by
      have := mem_ball_zero_iff.1 (hsupp h)
      rw [norm_circleMap_zero, abs_of_pos (hε.trans hR)] at this
      exact lt_irrefl _ this
    rw [image_eq_zero_of_notMem_tsupport hzR, zero_sub]
  -- along circles
  have hcircle : ∫ p in T, dθ p = 0 := by
    have hI := hint (fun p => I * Complex.exp (p.2 * I)) (by fun_prop)
    rw [hT, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    rw [hT, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hI]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (hε.trans hr.1).ne'
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hd : ∀ θ ∈ uIcc (-π) π,
        HasDerivAt (fun θ : ℝ => F (circleMap 0 r θ) / r) (dθ (r, θ)) θ := by
      intro θ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hz := hne (r, θ) (mk_mem_prod (Ioc_subset_Icc_self hr) hθ)
      have hFd := (hF.differentiableOn one_ne_zero).differentiableAt
        (isOpen_compl_singleton.mem_nhds hz)
      have h := (hFd.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)).div_const (r : ℂ)
      have hv : circleMap 0 r θ * I = (r : ℝ) • (I * Complex.exp (θ * I)) := by
        simp [circleMap, Complex.real_smul]; ring
      rw [hv, map_smul, Complex.real_smul, mul_div_cancel_left₀ _ hr0] at h
      exact h
    have hcont : ContinuousOn (fun θ => dθ (r, θ)) (uIcc (-π) π) := by
      rw [uIcc_of_le (by linarith [Real.pi_pos])]
      exact (hcd (fun p => I * Complex.exp (p.2 * I)) (by fun_prop)).comp
        (f := fun θ : ℝ => (r, θ)) (by fun_prop) fun θ hθ => mk_mem_prod (Ioc_subset_Icc_self hr) hθ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable, sub_eq_zero]
    congr 2
    rw [show π = -π + 2 * π by ring, periodic_circleMap 0 r (-π)]
    ring_nf
  rw [hray, hcircle]
  ring

/-- The function `1/z` is locally integrable in the plane. -/
theorem locallyIntegrable_inv : LocallyIntegrable fun z : ℂ => z⁻¹ :=
  locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp [Complex.finrank_real_complex])
    (by simp [Complex.finrank_real_complex])
    (ae_of_all _ fun z => by simp [Real.rpow_neg_one]) measurable_inv.aestronglyMeasurable

/-- The Cauchy–Pompeiu formula at the origin. -/
theorem integral_wirtingerBar_div {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z, wirtingerBar φ z / z = -π * φ 0 := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : Continuous (wirtingerBar φ) := by
    have := fun v : ℂ => (hφ.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
    exact ((this 1).add (continuous_const.mul (this I))).div_const 2
  have hint : Integrable fun z => wirtingerBar φ z / z := by
    have h := locallyIntegrable_inv.integrable_smul_left_of_hasCompactSupport hcont
      (hasCompactSupport_wirtinger hc).2
    simpa [smul_eq_mul, div_eq_mul_inv] using h
  have hmeas : ∀ n, MeasurableSet {z : ℂ | ε n < ‖z‖} := fun n =>
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have h1 : Tendsto (fun n => ∫ z, {z : ℂ | ε n < ‖z‖}.indicator
      (fun z => wirtingerBar φ z / z) z) atTop (𝓝 (∫ z, wirtingerBar φ z / z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖wirtingerBar φ z / z‖)
      (fun n => hint.aestronglyMeasurable.indicator (hmeas n)) hint.norm
      (fun n => ae_of_all _ fun z => norm_indicator_le_norm_self _ z) (ae_of_all _ fun z => ?_)
    rcases eq_or_ne z 0 with rfl | hz
    · simp [indicator]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε0.eventually (gt_mem_nhds (norm_pos_iff.2 hz))] with n hn
      exact (indicator_of_mem (s := {z : ℂ | ε n < ‖z‖}) hn (fun z => wirtingerBar φ z / z)).symm
  have h2 : Tendsto (fun n => ∫ θ in Ioo (-π) π, φ (circleMap 0 (ε n) θ)) atTop
      (𝓝 (∫ _θ in Ioo (-π) π, φ 0)) := by
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hφ.continuous.comp (continuous_circleMap 0 (ε n))).aestronglyMeasurable)
      (integrableOn_const (by simp)) (fun n => ae_of_all _ fun θ => hC _) (ae_of_all _ fun θ => ?_)
    refine hφ.continuous.continuousAt.tendsto.comp ?_
    have hc' : Continuous fun r : ℝ => circleMap 0 r θ := by simp only [circleMap]; fun_prop
    have := (hc'.tendsto 0).comp hε0
    simpa [Function.comp_def] using this
  have h3 : Tendsto (fun n => ∫ z, {z : ℂ | ε n < ‖z‖}.indicator
      (fun z => wirtingerBar φ z / z) z) atTop (𝓝 (-(1 / 2 : ℂ) * ∫ _θ in Ioo (-π) π, φ 0)) := by
    refine (h2.const_mul _).congr fun n => ?_
    rw [integral_indicator (hmeas n),
      setIntegral_wirtingerBar_div hφ.contDiffOn hc (hεpos n)]
  rw [tendsto_nhds_unique h1 h3, setIntegral_const]
  simp only [Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π - -π),
    Complex.real_smul]
  push_cast
  ring

/-- A cut-off function against a function holomorphic in a punctured disc: the circle integral. -/
theorem integral_wirtingerBar_mul_of_punctured {χ g : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr : 0 < r)
    (hχ : ContDiff ℝ 1 χ) (hsupp : tsupport χ ⊆ ball c R)
    (hχ1 : ∀ z ∈ closedBall c r, χ =ᶠ[𝓝 z] fun _ => 1)
    (hg : DifferentiableOn ℂ g (ball c R \ {c})) :
    2 * I * ∫ z, wirtingerBar χ z * g z = -∮ z in C(c, r), g z := by
  classical
  set U : Set ℂ := ball c R \ {c} with hU
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  -- the function `χ g (z - c)`, moved to the origin
  set F : ℂ → ℂ := fun z => χ (c + z) * g (c + z) * z with hF
  have hFsupp : HasCompactSupport F := by
    have hc : HasCompactSupport fun z => χ (c + z) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) ?_
      intro z hz
      have := hsupp (subset_tsupport _ hz)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at this
      exact mem_closedBall_zero_iff.2 this.le
    exact hc.mono fun z hz h => hz (by simp [hF, Function.notMem_support.1 (by simpa using h)])
  have hFd : ContDiffOn ℝ 1 F {0}ᶜ := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h : c + z ∈ tsupport χ
    · have hzU : c + z ∈ U := ⟨hsupp h, by simpa using hz⟩
      have hg' : ContDiffAt ℝ 1 g (c + z) :=
        ((hg.contDiffOn hUo (n := 1)).contDiffAt (hUo.mem_nhds hzU)).restrict_scalars ℝ
      exact ((hχ.contDiffAt.comp z (by fun_prop)).mul (hg'.comp z (by fun_prop))).mul
        contDiffAt_id
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage
        (continuous_const_add c)).mem_nhds h] with w hw
      simp [hF, image_eq_zero_of_notMem_tsupport hw]
  have hmain := setIntegral_wirtingerBar_div hFd hFsupp hr
  have hint : ∀ z : ℂ, z ≠ 0 →
      wirtingerBar F z / z = wirtingerBar χ (c + z) * g (c + z) := by
    intro z hz
    by_cases h : c + z ∈ tsupport χ
    · have hzU : c + z ∈ U := ⟨hsupp h, by simpa using hz⟩
      have hgz : DifferentiableAt ℂ g (c + z) := hg.differentiableAt (hUo.mem_nhds hzU)
      have hG : DifferentiableAt ℂ (fun w => g (c + w) * w) z :=
        (hgz.comp z (differentiableAt_id.const_add c)).mul differentiableAt_id
      have hχd : DifferentiableAt ℝ (fun w => χ (c + w)) z :=
        ((hχ.differentiable one_ne_zero).differentiableAt).comp z
          (differentiableAt_id.const_add c)
      have hcomp := (wirtinger_comp_holomorphic (u := χ) (w := fun w => c + w) (z := z)
        (hχ.differentiable one_ne_zero).differentiableAt (differentiableAt_id.const_add c)).2
      simp only [(show HasDerivAt (fun w : ℂ => c + w) 1 z from
          (hasDerivAt_id z).const_add c).deriv,
        map_one, mul_one] at hcomp
      rw [show F = fun w => χ (c + w) * (g (c + w) * w) by funext w; simp [hF, mul_assoc],
        (wirtinger_mul hχd (hG.restrictScalars ℝ)).2, (wirtinger_of_differentiableAt hG).2,
        mul_zero, add_zero, show wirtingerBar (fun w => χ (c + w)) z = wirtingerBar χ (c + z) from
          hcomp]
      field_simp
    · have hev : F =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage
          (continuous_const_add c)).mem_nhds h] with w hw
        simp [hF, image_eq_zero_of_notMem_tsupport hw]
      rw [(wirtinger_congr hev).2, (wirtinger_of_notMem_tsupport h).2]
      simp [(wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]
  have hlhs : ∫ z, wirtingerBar χ z * g z =
      ∫ z in {z : ℂ | r < ‖z‖}, wirtingerBar F z / z := by
    rw [← integral_add_left_eq_self _ c,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z : ℂ | r < ‖z‖}) fun z hz => ?_]
    · refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_norm).measurableSet
        fun z hz => (hint z ?_).symm
      rintro rfl
      simp only [mem_ofPred_eq, norm_zero] at hz
      linarith
    · have hz' : c + z ∈ closedBall c r := by
        simpa [mem_closedBall, dist_eq_norm] using le_of_not_gt hz
      rw [(wirtinger_congr (hχ1 _ hz')).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2, zero_mul]
  rw [hlhs, hmain]
  have hcirc : ∮ z in C(c, r), g z = I * ∫ θ in Ioo (-π) π, F (circleMap 0 r θ) := by
    have hper : Function.Periodic
        (fun θ => deriv (circleMap c r) θ • g (circleMap c r θ)) (2 * π) := by
      intro θ
      simp only [deriv_circleMap, periodic_circleMap c r θ, periodic_circleMap 0 r θ]
    rw [circleIntegral]
    have := hper.intervalIntegral_add_eq 0 (-π)
    rw [zero_add, show -π + 2 * π = π by ring] at this
    rw [this, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have hcm : c + circleMap 0 r θ = circleMap c r θ := by simp [circleMap]
    have h1 : χ (circleMap c r θ) = 1 :=
      (hχ1 _ (circleMap_mem_closedBall c hr.le θ)).self_of_nhds
    simp only [hF, hcm, h1, deriv_circleMap, smul_eq_mul]
    ring
  rw [hcirc]
  ring

/-- **The Cauchy transform.** Every smooth function with compact support is `∂̄` of a smooth
function. -/
theorem exists_wirtingerBar_eq {σ : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hc : HasCompactSupport σ) :
    ∃ u : ℂ → ℂ, ContDiff ℝ ∞ u ∧ (∀ z, wirtingerBar u z = σ z) ∧
      ∀ z, u z = (π : ℂ)⁻¹ * ∫ w, σ (z - w) / w := by
  have hk : LocallyIntegrable fun w : ℂ => (π : ℂ)⁻¹ * w⁻¹ := locallyIntegrable_inv.smul (π : ℂ)⁻¹
  set L := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨MeasureTheory.convolution (fun w : ℂ => (π : ℂ)⁻¹ * w⁻¹) σ L volume,
    hc.contDiff_convolution_right L hk hσ, fun z => ?_, fun z => ?_⟩
  · have hσ1 : ContDiff ℝ 1 σ := hσ.of_le (by norm_num)
    have hd := hc.hasFDerivAt_convolution_right L hk hσ1 z
    have happ : ∀ v, fderiv ℝ (MeasureTheory.convolution (fun w : ℂ => (π : ℂ)⁻¹ * w⁻¹) σ L volume)
        z v = ∫ w, (π : ℂ)⁻¹ * w⁻¹ * fderiv ℝ σ (z - w) v := fun v => by
      rw [hd.fderiv, convolution_precompR_apply L hk (hc.fderiv ℝ)
        (hσ1.continuous_fderiv one_ne_zero)]
      rfl
    have hint : ∀ v, Integrable fun w => (π : ℂ)⁻¹ * w⁻¹ * fderiv ℝ σ (z - w) v := fun v => by
      have hcv : HasCompactSupport fun w => fderiv ℝ σ (z - w) v :=
        (hc.fderiv_apply ℝ v).comp_homeomorph (Homeomorph.subLeft z)
      simpa [smul_eq_mul] using hk.integrable_smul_right_of_hasCompactSupport
        (((hσ1.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
          continuous_const) hcv
    set φ : ℂ → ℂ := fun w => σ (z - w) with hφ
    have hφd : ∀ w, wirtingerBar φ w = -wirtingerBar σ (z - w) := fun w => by
      have h := (wirtinger_comp_holomorphic (u := σ) (w := fun w => z - w) (z := w)
        (hσ1.differentiable one_ne_zero).differentiableAt (differentiableAt_id.const_sub z)).2
      simp only [(show HasDerivAt (fun w : ℂ => z - w) (-1) w from
          (hasDerivAt_id w).const_sub z).deriv,
        map_neg, map_one, mul_neg, mul_one] at h
      exact h
    have hP := integral_wirtingerBar_div (φ := φ) (hσ1.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft z))
    simp only [hφd, neg_div, integral_neg] at hP
    simp only [hφ, sub_zero] at hP
    rw [wirtingerBar, happ, happ, ← integral_const_mul,
      ← integral_add (hint 1) ((hint I).const_mul I), ← integral_div]
    have : (fun w => ((π : ℂ)⁻¹ * w⁻¹ * fderiv ℝ σ (z - w) 1 +
        I * ((π : ℂ)⁻¹ * w⁻¹ * fderiv ℝ σ (z - w) I)) / 2) =
        fun w => (π : ℂ)⁻¹ * (wirtingerBar σ (z - w) / w) := by
      funext w; simp only [wirtingerBar]; ring
    rw [this, integral_const_mul]
    rw [neg_mul, neg_inj] at hP
    rw [hP]
    field_simp
  · rw [MeasureTheory.convolution_def, ← integral_const_mul]
    congr 1
    funext w
    simp [L]
    ring

/-- Weyl's lemma on a small disc. -/
private theorem exists_differentiableOn_ae_eq_ball {f : ℂ → ℂ} {U : Set ℂ}
    (hf : LocallyIntegrableOn f U)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, f z * wirtingerBar φ z = 0) {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall c (3 * ρ) ⊆ U) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball c ρ) ∧ f =ᵐ[volume.restrict (ball c ρ)] k := by
  let b : ContDiffBump c := ⟨2 * ρ, 3 * ρ, by linarith, by linarith⟩
  set χ : ℂ → ℂ := fun z => (b z : ℂ) with hχ
  have hχd : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp b.contDiff
  have hχts : tsupport χ = closedBall c (3 * ρ) := by
    have : tsupport χ = tsupport b := by
      simp only [tsupport, hχ, Function.support, ne_eq, ofReal_eq_zero]
    rw [this, b.tsupport_eq]
  have hχc : HasCompactSupport χ := by rw [HasCompactSupport, hχts]; exact isCompact_closedBall c _
  set q : ℂ → ℂ := fun z => f z * wirtingerBar χ z with hq
  have hfi : IntegrableOn f (closedBall c (3 * ρ)) :=
    hf.integrableOn_compact_subset hsub (isCompact_closedBall c _)
  have hqs : ∀ z, z ∉ closedBall c (3 * ρ) → wirtingerBar χ z = 0 := fun z hz =>
    (wirtinger_of_notMem_tsupport (hχts ▸ hz)).2
  have hqi : Integrable q := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall c (3 * ρ))
      fun z hz => by_contra fun hn => hz (by simp [hq, hqs z hn])]
    exact hfi.mul_continuousOn (contDiff_wirtinger hχd).2.continuous.continuousOn
      (isCompact_closedBall c _)
  -- away from this disc the function `q` vanishes
  have hq0 : ∀ z, z ∈ ball c (2 * ρ) → q z = 0 := fun z hz => by
    have hev : χ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [hχ, b.one_of_mem_closedBall (ball_subset_closedBall hw)]
    simp [hq, (wirtinger_congr hev).2,
      (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2]
  set k : ℂ → ℂ := fun w => -(π : ℂ)⁻¹ * ∫ z, q z / (z - w) with hk
  have hsep : ∀ z w, q z ≠ 0 → w ∈ ball c ρ → ρ ≤ ‖z - w‖ := fun z w hz hw => by
    have h1 : 2 * ρ ≤ dist z c := not_lt.1 fun h' => hz (hq0 z h')
    have h2 : dist w c < ρ := hw
    have := dist_triangle z w c
    rw [← dist_eq_norm]
    linarith
  have hkd : DifferentiableOn ℂ k (ball c ρ) := by
    refine DifferentiableOn.const_mul (fun w hw => ?_) _
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w z => q z / (z - w))
      (F' := fun w z => q z / (z - w) ^ 2) (bound := fun z => ρ⁻¹ ^ 2 * ‖q z‖)
      (isOpen_ball.mem_nhds hw) (Eventually.of_forall fun v => ?_) ?_ ?_ ?_
      (hqi.norm.const_mul _) ?_).2.differentiableAt
    · exact hqi.aestronglyMeasurable.div₀
        ((continuous_id.sub continuous_const).aestronglyMeasurable)
    · refine (hqi.norm.const_mul ρ⁻¹).mono'
        (hqi.aestronglyMeasurable.div₀ ((continuous_id.sub continuous_const).aestronglyMeasurable))
        (ae_of_all _ fun z => ?_)
      rcases eq_or_ne (q z) 0 with h0 | h0
      · simp [h0]
      · rw [norm_div, div_eq_inv_mul]
        gcongr
        exact hsep z w h0 hw
    · exact hqi.aestronglyMeasurable.div₀
        (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable)
    · refine ae_of_all _ fun z v hv => ?_
      rcases eq_or_ne (q z) 0 with h0 | h0
      · simp [h0]
      · rw [norm_div, norm_pow, div_eq_inv_mul, inv_pow]
        gcongr
        exact hsep z v h0 hv
    · refine ae_of_all _ fun z v hv => ?_
      rcases eq_or_ne (q z) 0 with h0 | h0
      · simpa [h0] using hasDerivAt_const v (0 : ℂ)
      · have hne : z - v ≠ 0 := fun e => by
          have := hsep z v h0 hv
          rw [e, norm_zero] at this
          linarith
        simpa [div_eq_mul_inv] using
          (((hasDerivAt_id v).const_sub z).inv hne).const_mul (q z)
  have hVU : ball c ρ ⊆ U :=
    ((ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith))).trans hsub
  refine ⟨k, hkd, ?_⟩
  have hloc : LocallyIntegrableOn (fun w => f w - k w) (ball c ρ) :=
    (hf.mono_set hVU).sub (hkd.continuousOn.locallyIntegrableOn measurableSet_ball)
  have hzero := isOpen_ball.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, ℂ) hloc
    fun t htd htc hts => ?_
  · refine (ae_restrict_iff' measurableSet_ball).2 (hzero.mono fun w hw hmem => ?_)
    exact sub_eq_zero.1 (hw hmem)
  set ψ : ℂ → ℂ := fun z => (t z : ℂ) with hψ
  have hψd : ContDiff ℝ ∞ ψ := ofRealCLM.contDiff.comp htd.contDiff
  have hψc : HasCompactSupport ψ := htc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hψs : ∀ z, z ∉ ball c ρ → ψ z = 0 := fun z hz => by
    simp [hψ, image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)]
  obtain ⟨u, hud, hu, huf⟩ := exists_wirtingerBar_eq hψd hψc
  have hrule : ∀ z, f z * wirtingerBar (fun w => χ w * u w) z = q z * u z + ψ z * f z := fun z => by
    rw [(wirtinger_mul (hχd.differentiable (by simp)).differentiableAt
      (hud.differentiable (by simp)).differentiableAt).2, hu]
    rcases eq_or_ne (ψ z) 0 with h0 | h0
    · simp only [h0, hq]; ring
    · have hz : z ∈ closedBall c (2 * ρ) := by
        have := not_not.1 fun hn => h0 (hψs z hn)
        exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) this
      have h1 : χ z = 1 := by simp [hχ, b.one_of_mem_closedBall hz]
      simp only [hq, h1]; ring
  have hsupp : tsupport (fun w => χ w * u w) ⊆ closedBall c (3 * ρ) :=
    (tsupport_mul_subset_left).trans hχts.le
  have h0 := h (fun w => χ w * u w) (hχd.mul hud) hχc.mul_right (hsupp.trans hsub)
  have hqu : Integrable fun z => q z * u z := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall c (3 * ρ))
      fun z hz => by_contra fun hn => hz (by simp [hq, hqs z hn])]
    exact hqi.integrableOn.mul_continuousOn hud.continuous.continuousOn (isCompact_closedBall c _)
  have hψf : Integrable fun z => ψ z * f z := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall c (3 * ρ))
      fun z hz => by_contra fun hn => hz ?_]
    · exact hfi.continuousOn_mul hψd.continuous.continuousOn (isCompact_closedBall c _)
    · simp [hψs z fun hm => hn ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) hm)]
  simp only [hrule, integral_add hqu hψf] at h0
  -- exchange the integrals
  set K : ℂ × ℂ → ℂ := fun p => q p.1 * (ψ p.2 / (p.1 - p.2)) with hK
  have hKi : Integrable K (volume.prod volume) := by
    refine Integrable.mono' (g := fun p : ℂ × ℂ => ‖q p.1‖ * (ρ⁻¹ * ‖ψ p.2‖)) ?_ ?_
      (ae_of_all _ fun p => ?_)
    · exact hqi.norm.mul_prod
        ((hψd.continuous.integrable_of_hasCompactSupport hψc).norm.const_mul _)
    · exact hqi.aestronglyMeasurable.comp_fst.mul
        ((hψd.continuous.comp continuous_snd).aestronglyMeasurable.div₀
          (continuous_fst.sub continuous_snd).aestronglyMeasurable)
    · simp only [hK, norm_mul, norm_div]
      rcases eq_or_ne (q p.1) 0 with h1 | h1
      · simp [h1]
      rcases eq_or_ne (ψ p.2) 0 with h2 | h2
      · simp [h2]
      gcongr
      rw [div_eq_inv_mul]
      gcongr
      exact hsep p.1 p.2 h1 (not_not.1 fun hn => h2 (hψs _ hn))
  have hswap : ∫ z, q z * u z = -∫ w, ψ w * k w := by
    have e1 : ∀ z, q z * u z = (π : ℂ)⁻¹ * ∫ w, K (z, w) := fun z => by
      rw [huf, ← integral_sub_left_eq_self (fun w => ψ (z - w) / w) volume z]
      simp only [sub_sub_cancel, hK]
      rw [integral_const_mul]
      ring
    have e2 : ∀ w, ψ w * k w = -(π : ℂ)⁻¹ * ∫ z, K (z, w) := fun w => by
      rw [hk, mul_left_comm, ← integral_const_mul]
      congr 2
      funext z
      simp only [hK]
      ring
    simp only [e1, e2, integral_const_mul, neg_mul, neg_neg, integral_neg]
    rw [integral_integral_swap hKi]
  rw [hswap] at h0
  have hψk : Integrable fun z => ψ z * k z := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)
      fun z hz => subset_tsupport _ fun hn => hz (by simp [hn])]
    refine (hψd.continuous.continuousOn.mul ?_).integrableOn_compact hψc
    exact hkd.continuousOn.mono fun z hz => hts (tsupport_comp_subset ofReal_zero t hz)
  have hsplit : (fun x => t x • (f x - k x)) = fun x => ψ x * f x - ψ x * k x := by
    funext x; simp [hψ, Complex.real_smul, mul_sub]
  rw [hsplit, integral_sub hψf hψk]
  linear_combination h0

/-- **Weyl's lemma.** A locally integrable function on an open set which is orthogonal to `∂̄` of
all test functions there agrees almost everywhere with a holomorphic function. -/
theorem exists_differentiableOn_ae_eq {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : LocallyIntegrableOn f U)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, f z * wirtingerBar φ z = 0) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k U ∧ f =ᵐ[volume.restrict U] k := by
  have hr : ∀ c ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ closedBall c (3 * ρ) ⊆ U := fun c hc => by
    obtain ⟨ε, hε, hsub⟩ := isOpen_iff.1 hU c hc
    exact ⟨ε / 4, by linarith, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose! ρ hρ hsub using hr
  choose! kc hkc hae using fun c (hc : c ∈ U) =>
    exists_differentiableOn_ae_eq_ball hf h (hρ c hc) (hsub c hc)
  have hagree : ∀ c ∈ U, ∀ w ∈ ball c (ρ c), w ∈ U → kc w w = kc c w := by
    intro c hc w hw hwU
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      (U := ball c (ρ c) ∩ ball w (ρ w)) ?_ (isOpen_ball.inter isOpen_ball)
      ((hkc w hwU).continuousOn.mono inter_subset_right)
      ((hkc c hc).continuousOn.mono inter_subset_left) ⟨hw, mem_ball_self (hρ w hwU)⟩
    have e1 := ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae w hwU)
      (s := ball c (ρ c) ∩ ball w (ρ w))
    have e2 := ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae c hc)
      (s := ball c (ρ c) ∩ ball w (ρ w))
    filter_upwards [e1, e2] with z h1 h2
    exact h1.symm.trans h2
  have hin : ∀ c ∈ U, ball c (ρ c) ⊆ U := fun c hc =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hρ c hc]))).trans
      (hsub c hc)
  refine ⟨fun w => kc w w, fun w hw => ?_, ?_⟩
  · refine (((hkc w hw).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hρ w hw))))
      |>.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hρ w hw))] with v hv
    exact hagree w hw v hv (hin w hw hv)
  · obtain ⟨S, hSU, hS, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U)
      (f := fun c => ball c (ρ c))
      fun c hc => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c (hρ c hc))
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    have hall : ∀ᵐ z, ∀ c ∈ S, z ∈ ball c (ρ c) → f z = kc c z := (ae_ball_iff hS).2 fun c hc =>
      (ae_restrict_iff' measurableSet_ball).1 (hae c (hSU hc))
    filter_upwards [hall] with z hz hzU
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov hzU)
    rw [hz c hc hzc, hagree c (hSU hc) z hzc hzU]

end

end StableMappingClass.Moduli
