/-
Weak derivatives along a frame from weak derivatives in a chart.
-/
import Mathlib.LinearAlgebra.Trace
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Canon.Lemmas.Manifold.SobolevEmbedding.Reading
import Canon.Lemmas.Manifold.Divergence.WeakDerivative

/-!
# Weak derivatives along a frame from those in a chart

Let `f` vanish outside a compact set in the domain of a chart, and let its reading there have
square integrable weak partial derivatives.  Contracted with the coordinates of the fields of the
frame and cut off in the chart, these are square integrable weak derivatives of `f` along the
frame.  This is the converse of `Manifold.SobolevEmbedding.integral_fderiv_mul_chartExtend`.

## Main result

* `Manifold.FrameDiracType.exists_isWeakFrameDeriv_of_chart`.
-/

open Set Module MeasureTheory Filter Topology Function
open Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Manifold.FrameDiracType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- A measurable function of the coordinates of a chart, carried to the manifold. -/
theorem aestronglyMeasurable_indicator_comp_chart (x₀ : M) {G : E → ℝ} (hG : StronglyMeasurable G)
    (ν : Measure M) :
    AEStronglyMeasurable ((extChartAt I x₀).source.indicator (G ∘ extChartAt I x₀)) ν := by
  classical
  have hs : MeasurableSet (extChartAt I x₀).source := (isOpen_extChartAt_source x₀).measurableSet
  have hp : Measurable ((extChartAt I x₀).source.piecewise (extChartAt I x₀) fun _ => (0 : E)) :=
    (continuousOn_extChartAt x₀).measurable_piecewise continuousOn_const hs
  have heq : (extChartAt I x₀).source.indicator (G ∘ extChartAt I x₀) =
      (extChartAt I x₀).source.indicator
        (G ∘ (extChartAt I x₀).source.piecewise (extChartAt I x₀) fun _ => (0 : E)) := by
    refine funext fun x => ?_
    by_cases hx : x ∈ (extChartAt I x₀).source
    · rw [indicator_of_mem hx, indicator_of_mem hx, comp_apply, comp_apply,
        piecewise_eq_of_mem _ _ _ hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  rw [heq]
  exact ((hG.comp_measurable hp).indicator hs).aestronglyMeasurable

/-- **Weak derivatives along a frame from a chart.**  If a square integrable function that
vanishes outside a compact set in the domain of a chart has square integrable weak partial
derivatives in the chart, it has square integrable weak derivatives along the frame. -/
theorem exists_isWeakFrameDeriv_of_chart [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M)
    {S : Set M} (hS : IsCompact S) (hsub : S ⊆ (chartAt H x₀).source) {f : M → ℝ}
    (hf : ∀ x ∉ S, f x = 0) (hf2 : MemLp f 2 (frameVolume e))
    (hg : ∀ l, ∃ g : E → ℝ, MemLp g 2 (finBasis ℝ E).addHaar ∧ ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ →
        ∫ y, fderiv ℝ ψ y (finBasis ℝ E l) * chartExtend I x₀ f y ∂(finBasis ℝ E).addHaar =
          -∫ y, ψ y * g y ∂(finBasis ℝ E).addHaar)
    (i : ι) : ∃ G : M → ℝ, MemLp G 2 (frameVolume e) ∧ IsWeakFrameDeriv he i f G := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set b := finBasis ℝ E with hb
  set μ := b.addHaar
  set T := (extChartAt I x₀).target
  have hTo : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  have hTm : MeasurableSet T := hTo.measurableSet
  have hsub' : S ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set K := extChartAt I x₀ '' S
  have hK : IsCompact K := hS.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsub')
  have hKT : K ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hsub' hx)
  obtain ⟨θ, hθ, hθc, hθT, -, W, hW, hKW, hθW⟩ := DiracSystem.exists_cutoff hK hTo hKT
  set X := chartVectorField (E := E) (e i) x₀
  have hX : ContDiffOn ℝ ∞ X T :=
    contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀
  set c : Fin (finrank ℝ E) → E → ℝ := fun l y => b.coord l (X y)
  have hc : ∀ l, ContDiffOn ℝ ∞ (c l) T := fun l =>
    (LinearMap.toContinuousLinearMap (b.coord l)).contDiff.comp_contDiffOn hX
  set r : E → ℝ := fun y => (chartDensity e x₀ y).toReal
  have hr : ContDiffOn ℝ ∞ r T := contDiffOn_toReal_chartDensity he x₀
  choose g hg2 hgw using hg
  set g' : Fin (finrank ℝ E) → E → ℝ := fun l => (hg2 l).1.mk (g l)
  have hgg : ∀ l, g l =ᵐ[μ] g' l := fun l => (hg2 l).1.ae_eq_mk
  have hθc' : ∀ l, ContDiff ℝ ∞ fun y => θ y • c l y := fun l =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT (hc l)
  set Gc : E → ℝ := fun y => ∑ l, (θ y • c l y) * g' l y with hGc
  have hGcm : StronglyMeasurable Gc :=
    Finset.stronglyMeasurable_fun_sum _ fun l _ =>
      (hθc' l).continuous.stronglyMeasurable.mul (hg2 l).1.stronglyMeasurable_mk
  set G := (extChartAt I x₀).source.indicator (Gc ∘ extChartAt I x₀) with hG
  have hGm : AEStronglyMeasurable G (frameVolume e) :=
    aestronglyMeasurable_indicator_comp_chart x₀ hGcm _
  set S' := (extChartAt I x₀).symm '' tsupport θ
  have hS' : IsCompact S' :=
    hθc.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hθT)
  have hS's : S' ⊆ (chartAt H x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target (hθT hy)
  have hG0 : ∀ x ∉ S', G x = 0 := by
    intro x hx
    by_cases hxs : x ∈ (extChartAt I x₀).source
    · have h0 : θ (extChartAt I x₀ x) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        hx ⟨_, h', (extChartAt I x₀).left_inv hxs⟩
      rw [hG, indicator_of_mem hxs]
      simp only [comp_apply, hGc, h0, zero_smul, zero_mul, Finset.sum_const_zero]
    · rw [hG, indicator_of_notMem hxs]
  have hGT : ∀ y ∈ T, G ((extChartAt I x₀).symm y) = Gc y := fun y hy => by
    rw [hG, indicator_of_mem ((extChartAt I x₀).map_target hy), comp_apply,
      (extChartAt I x₀).right_inv hy]
  have hGext : chartExtend I x₀ G = Gc := by
    funext y
    by_cases hy : y ∈ T
    · rw [chartExtend_apply x₀ G hy, hGT y hy]
    · rw [show chartExtend I x₀ G y = 0 from indicator_of_notMem hy _]
      simp [hGc, image_eq_zero_of_notMem_tsupport fun h' => hy (hθT h')]
  have hG2 : MemLp G 2 (frameVolume e) := by
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS' hS's (p := 2)
      ENNReal.ofNat_ne_top
    refine ⟨hGm, (hC G hGm hG0).2.2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_)⟩
    rw [hGext]
    have hsum : MemLp Gc 2 μ := by
      refine memLp_finsetSum _ fun l _ => ?_
      obtain ⟨C', hC'⟩ := exists_eLpNorm_mul_le μ (hθc' l).continuous hθc.smul_right 2
      obtain ⟨hm, hn⟩ := hC' (g' l) (hg2 l).1.stronglyMeasurable_mk.aestronglyMeasurable
      exact ⟨hm, hn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((hg2 l).ae_eq (hgg l)).eLpNorm_lt_top)⟩
    exact hsum.eLpNorm_lt_top
  refine ⟨G, hG2, fun w hw hwc => ?_⟩
  have hdiv : Continuous (frameDivergence he i) := continuous_frameDivergence he i
  have hdw : Continuous (frameDeriv e i w) :=
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)
  set d : M → ℝ := fun x => frameDeriv e i w x + frameDivergence he i x * w x
  have hdc : Continuous d := hdw.add (hdiv.mul hw.continuous)
  have hds : HasCompactSupport d :=
    (hasCompactSupport_frameDeriv e i hwc).add (hwc.mul_left)
  have h1 : Integrable (fun x => w x • G x) (frameVolume e) :=
    hG2.locallyIntegrable one_le_two |>.integrable_smul_left_of_hasCompactSupport hw.continuous hwc
  have h2 : Integrable (fun x => d x • f x) (frameVolume e) :=
    hf2.locallyIntegrable one_le_two |>.integrable_smul_left_of_hasCompactSupport hdc hds
  refine ⟨h1, h2, ?_⟩
  have hsrc : S ⊆ (chartAt H x₀).source := hsub
  rw [(integral_eq_integral_chart he x₀ h1 fun x hx => by
      simp [hG0 x fun h' => hx (hS's h')]).2,
    (integral_eq_integral_chart he x₀ h2 fun x hx => by simp [hf x fun h' => hx (hsrc h')]).2]
  set wc : E → ℝ := w ∘ (extChartAt I x₀).symm
  have hwcs : ContDiffOn ℝ ∞ wc T :=
    (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀)).contDiffOn
  set ψ : Fin (finrank ℝ E) → E → ℝ := fun l y => θ y • (r y * c l y * wc y)
  have hψ : ∀ l, ContDiff ℝ ∞ (ψ l) := fun l =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT ((hr.mul (hc l)).mul hwcs)
  have hkey : ∀ y ∈ T, y ∈ K → ∑ l, fderiv ℝ (ψ l) y (b l) =
      r y * (frameDeriv e i w ((extChartAt I x₀).symm y) +
        frameDivergence he i ((extChartAt I x₀).symm y) * wc y) := by
    intro y hy hyK
    have hrX : DifferentiableAt ℝ (fun z => r z • X z) y :=
      ((hr.smul hX).contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
    have hwd : DifferentiableAt ℝ wc y :=
      (hwcs.contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
    have hev : ∀ l, ψ l =ᶠ[𝓝 y]
        fun z => LinearMap.toContinuousLinearMap (b.coord l) (wc z • (r z • X z)) := fun l => by
      filter_upwards [hW.mem_nhds (hKW hyK)] with z hz
      simp only [ψ, c, hθW z hz, LinearMap.coe_toContinuousLinearMap', map_smul, smul_eq_mul]
      ring
    have hd : ∀ l, fderiv ℝ (ψ l) y (b l) =
        b.coord l (fderiv ℝ (fun z => wc z • (r z • X z)) y (b l)) := fun l => by
      rw [(hev l).fderiv_eq]
      exact congrArg (fun A : E →L[ℝ] ℝ => A (b l))
        ((LinearMap.toContinuousLinearMap (b.coord l)).hasFDerivAt.comp y
          (hwd.fun_smul hrX).hasFDerivAt).fderiv
    simp only [hd]
    have htr : LinearMap.trace ℝ E (fderiv ℝ (fun z => wc z • (r z • X z)) y : E →ₗ[ℝ] E) =
        ∑ l, b.coord l (fderiv ℝ (fun z => wc z • (r z • X z)) y (b l)) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
      simp [LinearMap.toMatrix_apply]
    rw [← htr, fderiv_fun_smul hwd hrX, ContinuousLinearMap.toLinearMap_add, map_add,
      ContinuousLinearMap.toLinearMap_smul, map_smul, ContinuousLinearMap.coe_smulRight,
      LinearMap.trace_smulRight,
      trace_fderiv_toReal_chartDensity_smul_chartVectorField he i x₀ hy]
    have hD : fderiv ℝ wc y (X y) = frameDeriv e i w ((extChartAt I x₀).symm y) :=
      fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy (hw.mdifferentiableAt (by simp))
    simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, hD, r]
    ring
  have hL : ∫ y in T, r y • (w ((extChartAt I x₀).symm y) • G ((extChartAt I x₀).symm y)) ∂μ =
      ∑ l, ∫ y, ψ l y * g l y ∂μ := by
    rw [← integral_finsetSum _ fun l _ => ?_]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => ?_)
    · refine setIntegral_congr_ae hTm ?_
      filter_upwards [eventually_all.mpr hgg] with y hy hyT
      simp only [hGT y hyT, hGc, smul_eq_mul, Finset.mul_sum, ψ, wc, Function.comp_apply, hy]
      exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_eq_zero fun l _ => by
        simp [ψ, image_eq_zero_of_notMem_tsupport fun h' => hy (hθT h')]
    · exact ((hψ l).continuous.memLp_of_hasCompactSupport (p := 2) hθc.smul_right).integrable_mul
        (hg2 l)
  have hR : ∫ y in T, r y • (d ((extChartAt I x₀).symm y) • f ((extChartAt I x₀).symm y)) ∂μ =
      ∑ l, ∫ y, fderiv ℝ (ψ l) y (b l) * chartExtend I x₀ f y ∂μ := by
    have hF : MemLp (chartExtend I x₀ f) 2 μ := by
      obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS hsub (p := 2)
        ENNReal.ofNat_ne_top
      obtain ⟨hm, hn, -⟩ := hC f hf2.1 hf
      exact ⟨hm, hn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf2.eLpNorm_lt_top)⟩
    rw [← integral_finsetSum _ fun l _ => ?_]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => ?_)
    · refine setIntegral_congr_fun hTm fun y hy => ?_
      simp only [← Finset.sum_mul, chartExtend_apply x₀ f hy, smul_eq_mul]
      by_cases hyK : y ∈ K
      · simp only [hkey y hy hyK, d, wc, Function.comp_apply]
        ring
      · rw [hf _ fun hS'' => hyK ⟨_, hS'', (extChartAt I x₀).right_inv hy⟩]
        ring
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [show chartExtend I x₀ f y = 0 from indicator_of_notMem hy _, mul_zero]
    · exact (((DiracSystem.contDiff_fderiv_apply (hψ l) (b l)).continuous).memLp_of_hasCompactSupport
        (p := 2) ((hθc.smul_right.fderiv_apply (𝕜 := ℝ)) (b l))).integrable_mul hF
  rw [hL, hR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [hgw l (ψ l) (hψ l) hθc.smul_right, neg_neg]

end Manifold.FrameDiracType
