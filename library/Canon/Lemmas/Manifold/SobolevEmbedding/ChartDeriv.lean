/-
Weak derivatives along a frame, read in a chart, give weak partial derivatives.
-/
import Canon.Manifold.FrameSobolev
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Weak derivatives in a chart

In a chart a constant vector `v` is a combination `∑ i, c i • X i` with smooth coefficients of the
fields `X i` of the frame read in the chart.  If a function that vanishes outside a compact set of
the domain of the chart has the weak derivatives `g i` along the frame, its reading has the weak
derivative `∑ i, c i • g i` along `v`: the Lebesgue divergence of `∑ i, φ • c i • X i` is the
derivative of `φ` along `v`.

## Main results

* `Manifold.SobolevEmbedding.exists_coordinates`: the coefficients.
* `Manifold.SobolevEmbedding.integral_fderiv_mul_chartExtend`: the weak partial derivative.
-/

open MeasureTheory Set Module Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A constant vector has smooth coefficients in a frame read in a chart. -/
theorem exists_coordinates (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) (v : E) :
    ∃ c : ι → E → ℝ, (∀ i, ContDiffOn ℝ ∞ (c i) (extChartAt I x₀).target) ∧
      ∀ y ∈ (extChartAt I x₀).target, ∑ i, c i y • chartVectorField (e i) x₀ y = v := by
  classical
  set L : E → (ι → ℝ) →L[ℝ] E := fun y =>
    ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (chartVectorField (e i) x₀ y)
  have hLs : ContDiffOn ℝ ∞ L (extChartAt I x₀).target :=
    ContDiffOn.sum fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E (ContinuousLinearMap.proj i)).contDiff.comp_contDiffOn
        (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀)
  have hLapp : ∀ y a, L y a = ∑ i, a i • chartVectorField (e i) x₀ y := fun y a => by
    simp [L]
  have hinv : ∀ y ∈ (extChartAt I x₀).target,
      ∃ Φ : (ι → ℝ) ≃L[ℝ] E, (Φ : (ι → ℝ) →L[ℝ] E) = L y := by
    intro y hy
    obtain ⟨B, hB, -⟩ := exists_basis_chartVectorField he x₀ hy
    refine ⟨B.equivFun.symm.toContinuousLinearEquiv, ?_⟩
    ext a
    simp [hLapp, hB, B.equivFun_symm_apply]
  refine ⟨fun i y => (L y).inverse v i, fun i y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := hinv y hy
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (L y) :=
      hΦ ▸ contDiffAt_map_inverse Φ
    have h2 := (h1.comp_contDiffWithinAt y (hLs y hy)).clm_apply (contDiffWithinAt_const (c := v))
    exact (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp_contDiffWithinAt
      y h2
  · obtain ⟨Φ, hΦ⟩ := hinv y hy
    rw [← hLapp]
    exact ContinuousLinearMap.IsInvertible.self_apply_inverse ⟨Φ, hΦ⟩ v

variable [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An integrable function that vanishes outside the domain of a chart, read in the chart with the
density of the volume of the frame, is integrable there with the same integral. -/
theorem integral_eq_integral_chart (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {q : M → V}
    (hq : Integrable q (frameVolume e)) (hq0 : ∀ x ∉ (chartAt H x₀).source, q x = 0) :
    IntegrableOn (fun y => (chartDensity e x₀ y).toReal • q ((extChartAt I x₀).symm y))
        (extChartAt I x₀).target (finBasis ℝ E).addHaar ∧
      ∫ x, q x ∂frameVolume e = ∫ y in (extChartAt I x₀).target,
        (chartDensity e x₀ y).toReal • q ((extChartAt I x₀).symm y) ∂(finBasis ℝ E).addHaar := by
  have hT := measurableSet_extChartAt_target I x₀
  have hc : Integrable q (chartVolume e x₀) := by
    rw [← frameVolume_restrict_chartAt_source e x₀]
    exact hq.restrict
  have hρ : AEMeasurable (chartDensity e x₀)
      (((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target) := by
    have h := ENNReal.continuous_ofReal.comp_continuousOn
      (contDiffOn_toReal_chartDensity he x₀).continuousOn
    exact (h.congr fun y hy =>
      (ENNReal.ofReal_toReal (chartDensity_ne_top he x₀ hy)).symm).aemeasurable hT
  have hfin : ∀ᵐ y ∂(((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target),
      chartDensity e x₀ y < ⊤ :=
    (ae_restrict_iff' hT).2 (ae_of_all _ fun y hy => (chartDensity_ne_top he x₀ hy).lt_top)
  refine ⟨?_, ?_⟩
  · have h1 : Integrable (q ∘ (extChartAt I x₀).symm)
        ((((finBasis ℝ E).addHaar).restrict (extChartAt I x₀).target).withDensity
          (chartDensity e x₀)) :=
      (integrable_map_measure hc.1 (aemeasurable_extChartAt_symm x₀ _ _)).1 hc
    exact (integrable_withDensity_iff_integrable_smul₀' hρ hfin).1 h1
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hq0,
      frameVolume_restrict_chartAt_source e x₀, integral_chartVolume he x₀ hc.1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A smooth function with compact support in the image of a chart, carried to the manifold. -/
theorem exists_test_function [T2Space M] (x₀ : M) {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ (extChartAt I x₀).target) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ (extChartAt I x₀).source ∧
      ∀ y ∈ (extChartAt I x₀).target, w ((extChartAt I x₀).symm y) = h y := by
  classical
  set K := (extChartAt I x₀).symm '' tsupport h
  have hK : IsCompact K :=
    hc.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hs)
  have hKs : K ⊆ (extChartAt I x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I x₀).map_target (hs hy)
  set w : M → ℝ := (extChartAt I x₀).source.indicator (h ∘ extChartAt I x₀)
  have hw0 : support w ⊆ K := by
    intro x hx
    have hxs : x ∈ (extChartAt I x₀).source := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    rw [mem_support, show w x = h (extChartAt I x₀ x) from indicator_of_mem hxs _] at hx
    exact ⟨_, subset_tsupport h hx, (extChartAt I x₀).left_inv hxs⟩
  have hts : tsupport w ⊆ K := closure_minimal hw0 hK.isClosed
  refine ⟨w, fun x => ?_, hK.of_isClosed_subset (isClosed_tsupport w) hts, hts.trans hKs,
    fun y hy => ?_⟩
  · by_cases hx : x ∈ (extChartAt I x₀).source
    · have hx' : x ∈ (chartAt H x₀).source := by rwa [← extChartAt_source I]
      refine (hh.contMDiff.contMDiffAt.comp x
        (contMDiffAt_extChartAt' (n := ∞) hx')).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
      exact indicator_of_mem hz _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact notMem_tsupport_iff_eventuallyEq.1 fun h' => hx (hKs (hts h'))
  · rw [show w _ = _ from indicator_of_mem ((extChartAt I x₀).map_target hy) _,
      Function.comp_apply, (extChartAt I x₀).right_inv hy]

/-- **Weak derivatives in a chart.**  A function with weak derivatives `g i` along a frame, all
vanishing outside a compact set in the domain of a chart, has in the chart the weak derivative
`∑ i, c i • g i` along `v`, the `c i` being the coefficients of `v` in the frame. -/
theorem integral_fderiv_mul_chartExtend [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M)
    {S : Set M} (hS : IsCompact S) (hsub : S ⊆ (chartAt H x₀).source) {f : M → ℝ}
    {g : ι → M → ℝ} (hf : ∀ x ∉ S, f x = 0) (hg : ∀ i, ∀ x ∉ S, g i x = 0)
    (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) {v : E} {c : ι → E → ℝ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (extChartAt I x₀).target)
    (hcv : ∀ y ∈ (extChartAt I x₀).target, ∑ i, c i y • chartVectorField (e i) x₀ y = v)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∫ y, fderiv ℝ ψ y v * chartExtend I x₀ f y ∂(finBasis ℝ E).addHaar =
      -∫ y, ψ y * ∑ i, c i y * chartExtend I x₀ (g i) y ∂(finBasis ℝ E).addHaar := by
  classical
  set μ := (finBasis ℝ E).addHaar
  set T := (extChartAt I x₀).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  have hTm : MeasurableSet T := hTo.measurableSet
  have hsub' : S ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set K := extChartAt I x₀ '' S
  have hK : IsCompact K := hS.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsub')
  have hKT : K ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hsub' hx)
  obtain ⟨θ, hθ, hθc, hθT, -, W, hW, hKW, hθW⟩ := DiracSystem.exists_cutoff hK hTo hKT
  set r : E → ℝ := fun y => (chartDensity e x₀ y).toReal
  have hr : ContDiffOn ℝ ∞ r T := contDiffOn_toReal_chartDensity he x₀
  have hr0 : ∀ y ∈ T, r y ≠ 0 := fun y hy => (toReal_chartDensity_pos he x₀ hy).ne'
  -- the test functions
  set h : ι → E → ℝ := fun i y => θ y • (ψ y * c i y / r y) with hh
  have hhs : ∀ i, ContDiff ℝ ∞ (h i) := fun i =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT (((hψ.contDiffOn).mul (hc i)).div hr hr0)
  choose w hw hwc hws hwh using fun i => exists_test_function x₀ (hhs i) hθc.smul_right
    ((tsupport_smul_subset_left _ _).trans hθT)
  have hws' : ∀ i, ∀ x ∉ (chartAt H x₀).source, w i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (extChartAt_source I x₀ ▸ hws i h')
  have hwd : ∀ i, ∀ x ∉ (chartAt H x₀).source, frameDeriv e i (w i) x = 0 := fun i x hx =>
    frameDeriv_eq_zero_of_notMem_tsupport e i fun h' => hx (extChartAt_source I x₀ ▸ hws i h')
  -- the derivative of a test function, read in the chart
  have hdw : ∀ i, ∀ y ∈ T, frameDeriv e i (w i) ((extChartAt I x₀).symm y) =
      fderiv ℝ (h i) y (chartVectorField (e i) x₀ y) := by
    intro i y hy
    have hev : w i ∘ (extChartAt I x₀).symm =ᶠ[𝓝 y] h i := by
      filter_upwards [hTo.mem_nhds hy] with z hz using hwh i z hz
    rw [← hev.fderiv_eq, fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy
      ((hw i).mdifferentiableAt (by simp))]
    rfl
  -- the fields multiplied by the density
  set Y : ι → E → E := fun i y => r y • chartVectorField (e i) x₀ y
  have hY : ∀ i, ∀ y ∈ T, DifferentiableAt ℝ (Y i) y := fun i y hy =>
    ((contDiffOn_toReal_chartDensity_smul_chartVectorField he i x₀).contDiffAt
      (hTo.mem_nhds hy)).differentiableAt (by simp)
  -- the divergence of `∑ i, h i • Y i = (θ * ψ) • v`
  have hkey : ∀ y ∈ T, ∑ i, r y * (fderiv ℝ (h i) y (chartVectorField (e i) x₀ y) +
      frameDivergence he i ((extChartAt I x₀).symm y) * h i y) =
      fderiv ℝ (fun z => θ z * ψ z) y v := by
    intro y hy
    have hsum : (fun z => ∑ i, h i z • Y i z) =ᶠ[𝓝 y] fun z => (θ z * ψ z) • v := by
      filter_upwards [hTo.mem_nhds hy] with z hz
      have := hr0 z hz
      rw [← hcv z hz, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hh, Y, smul_eq_mul, smul_smul]
      congr 1
      field_simp
    have hd := hsum.fderiv_eq (𝕜 := ℝ)
    have hθψ : DifferentiableAt ℝ (fun z => θ z * ψ z) y :=
      ((hθ.mul hψ).differentiable (by simp)) y
    rw [fderiv_fun_sum fun i _ => (((hhs i).differentiable (by simp)) y).fun_smul (hY i y hy),
      fderiv_smul_const hθψ] at hd
    have htr := congrArg (fun A : E →L[ℝ] E => LinearMap.trace ℝ E (A : E →ₗ[ℝ] E)) hd
    simp only [ContinuousLinearMap.toLinearMap_sum, map_sum,
      ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight] at htr
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) htr
    rw [fderiv_fun_smul (((hhs i).differentiable (by simp)) y) (hY i y hy),
      ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul,
      ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight,
      trace_fderiv_toReal_chartDensity_smul_chartVectorField he i x₀ hy]
    simp only [Y, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
    ring
  -- both sides in the chart
  have hA : ∀ i, IntegrableOn (fun y => r y • (w i ((extChartAt I x₀).symm y) *
        g i ((extChartAt I x₀).symm y))) T μ ∧
      IntegrableOn (fun y => r y • ((frameDeriv e i (w i) ((extChartAt I x₀).symm y) +
        frameDivergence he i ((extChartAt I x₀).symm y) * w i ((extChartAt I x₀).symm y)) *
          f ((extChartAt I x₀).symm y))) T μ ∧
      ∫ y in T, r y • (w i ((extChartAt I x₀).symm y) * g i ((extChartAt I x₀).symm y)) ∂μ =
        -∫ y in T, r y • ((frameDeriv e i (w i) ((extChartAt I x₀).symm y) +
          frameDivergence he i ((extChartAt I x₀).symm y) * w i ((extChartAt I x₀).symm y)) *
            f ((extChartAt I x₀).symm y)) ∂μ := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hfg i (w i) (hw i) (hwc i)
    have e1 := integral_eq_integral_chart he x₀ h1 fun x hx => by simp [hws' i x hx]
    have e2 := integral_eq_integral_chart he x₀ h2 fun x hx => by
      simp [hws' i x hx, hwd i x hx]
    simp only [smul_eq_mul] at e1 e2 h3 ⊢
    exact ⟨e1.1, e2.1, by rw [← e1.2, h3, e2.2]⟩
  have hL : ∫ y in T, fderiv ℝ ψ y v * chartExtend I x₀ f y ∂μ = ∫ y in T, ∑ i, r y •
      ((frameDeriv e i (w i) ((extChartAt I x₀).symm y) +
        frameDivergence he i ((extChartAt I x₀).symm y) * w i ((extChartAt I x₀).symm y)) *
          f ((extChartAt I x₀).symm y)) ∂μ := by
    refine setIntegral_congr_fun hTm fun y hy => ?_
    simp only [smul_eq_mul, hwh _ y hy, hdw _ y hy, ← mul_assoc, ← Finset.sum_mul, hkey y hy,
      chartExtend_apply x₀ f hy]
    by_cases hyK : y ∈ K
    · have : (fun z => θ z * ψ z) =ᶠ[𝓝 y] ψ := by
        filter_upwards [hW.mem_nhds (hKW hyK)] with z hz
        rw [hθW z hz, one_mul]
      rw [this.fderiv_eq]
    · have : f ((extChartAt I x₀).symm y) = 0 :=
        hf _ fun hS' => hyK ⟨_, hS', (extChartAt I x₀).right_inv hy⟩
      rw [this, mul_zero, mul_zero]
  have hR : ∫ y in T, ψ y * ∑ i, c i y * chartExtend I x₀ (g i) y ∂μ = ∫ y in T, ∑ i, r y •
      (w i ((extChartAt I x₀).symm y) * g i ((extChartAt I x₀).symm y)) ∂μ := by
    refine setIntegral_congr_fun hTm fun y hy => ?_
    simp only [smul_eq_mul, hwh _ y hy, hh, Finset.mul_sum, chartExtend_apply x₀ _ hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hyK : y ∈ K
    · rw [hθW y (hKW hyK)]
      field_simp [hr0 y hy]
    · rw [hg i _ fun hS' => hyK ⟨_, hS', (extChartAt I x₀).right_inv hy⟩]
      ring
  have hz : ∀ q : M → ℝ, ∀ y ∉ T, chartExtend I x₀ q y = 0 := fun q y hy =>
    indicator_of_notMem hy _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => by simp [hz f y hy],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := T)
      (f := fun y => ψ y * ∑ i, c i y * chartExtend I x₀ (g i) y)
      fun y hy => by simp [hz _ y hy],
    hL, hR, integral_finsetSum _ fun i _ => (hA i).2.1, integral_finsetSum _ fun i _ => (hA i).1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(hA i).2.2, neg_neg]

end Manifold.SobolevEmbedding
