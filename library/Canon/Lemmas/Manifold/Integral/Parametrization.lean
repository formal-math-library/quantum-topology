/-
Integrals of densities on a manifold through a parametrization of almost all of the manifold.
-/
import Canon.Lemmas.Manifold.Integral.Partition
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Integration through a parametrization

Let `g` be a map from the model vector space `E` to the manifold `M`, differentiable and
injective on a measurable set `U`, whose image `g '' U` fills `M` up to a set which is negligible
in every chart.  Then the sum over a partition of unity of the chart integrals of a continuous
density of compact support is the integral over `U` of the density pulled back by `g`
(`Manifold.finsum_chartIntegral_eq_setIntegral`).
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a map `g` from the model vector space to the manifold, read in the preferred
chart at `c`: it is the derivative of `g` followed by the derivative of the change of coordinates
from the preferred chart at `g z` to the chart at `c`. -/
theorem hasFDerivAt_extChartAt_comp {g : E → M} {z : E} (hg : MDifferentiableAt 𝓘(ℝ, E) I g z)
    {c : M} (hz : g z ∈ (extChartAt I c).source) :
    HasFDerivAt (extChartAt I c ∘ g)
      ((tangentCoordChange I (g z) c (g z)).comp (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)) z := by
  have h1 := hg.hasMFDerivAt
  have h2 : HasFDerivAt (extChartAt I (g z) ∘ g) (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E) z := by
    have := h1.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id, ModelWithCorners.range_eq_univ] at this
    exact this.hasFDerivAt Filter.univ_mem
  have h3 := hasFDerivWithinAt_tangentCoordChange (I := I) (x := g z) (y := c) (z := g z)
    ⟨mem_extChartAt_source (I := I) (g z), hz⟩
  have h4 : HasFDerivWithinAt ((extChartAt I c ∘ (extChartAt I (g z)).symm) ∘
      (extChartAt I (g z) ∘ g))
      ((tangentCoordChange I (g z) c (g z)).comp (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)) univ z :=
    h3.comp z h2.hasFDerivWithinAt
      (fun y _ => ⟨chartAt H (g z) (g y), rfl⟩ : MapsTo (extChartAt I (g z) ∘ g) univ (range I))
  refine (h4.hasFDerivAt Filter.univ_mem).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in 𝓝 z, g y ∈ (extChartAt I (g z)).source :=
    hg.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) (g z)).mem_nhds (mem_extChartAt_source (I := I) (g z)))
  filter_upwards [hev] with y hy
  simp only [Function.comp_apply]
  rw [(extChartAt I (g z)).left_inv hy]

/-- The Jacobian factor of the chart at `c` at the point `x` is inverse to the Jacobian of the
change of coordinates from the preferred chart at `x` to the chart at `c`. -/
theorem abs_det_tangentCoordChange_mul_chartJac {c x : M} (hx : x ∈ (extChartAt I c).source) :
    |(tangentCoordChange I x c x).det| * chartJac I c x = 1 := by
  have h : (tangentCoordChange I x c x).comp (tangentCoordChange I c x x) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [tangentCoordChange_comp (I := I) ⟨⟨hx, mem_extChartAt_source (I := I) x⟩, hx⟩,
      tangentCoordChange_self (I := I) hx]
  have h2 := congrArg ContinuousLinearMap.det h
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
  unfold chartJac
  rw [← abs_mul, ContinuousLinearMap.det, ContinuousLinearMap.det, h2]
  simp [ContinuousLinearMap.det]

variable [MeasurableSpace E] [BorelSpace E]

omit [IsManifold I ∞ M] in
/-- The part of a measurable set `U` which a map `g`, continuous on `U`, sends into the domain of
a chart is measurable. -/
theorem measurableSet_inter_preimage_source {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ContinuousOn g U) (c : M) : MeasurableSet (U ∩ g ⁻¹' (extChartAt I c).source) := by
  obtain ⟨V, hV, h⟩ := (continuousOn_iff'.1 hg) _ (isOpen_extChartAt_source (I := I) c)
  rw [inter_comm, h]
  exact hV.measurableSet.inter hU

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] in
/-- The image, in the chart at `c`, of the part of `U` sent by `g` into the domain of the
chart. -/
theorem image_extChartAt_comp {g : E → M} {U : Set E} (c : M) :
    (extChartAt I c ∘ g) '' (U ∩ g ⁻¹' (extChartAt I c).source) =
      (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g '' U) := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzU, hz⟩, rfl⟩
    refine ⟨(extChartAt I c).map_source hz, ?_⟩
    simp only [mem_preimage, Function.comp_apply]
    rw [(extChartAt I c).left_inv hz]
    exact ⟨z, hzU, rfl⟩
  · rintro ⟨hy, z, hzU, hz⟩
    have hsrc : g z ∈ (extChartAt I c).source := by
      rw [hz]
      exact (extChartAt I c).map_target hy
    refine ⟨z, ⟨hzU, hsrc⟩, ?_⟩
    simp only [Function.comp_apply]
    rw [hz, (extChartAt I c).right_inv hy]

variable [FiniteDimensional ℝ E]

/-- **Change of variables between a chart and a parametrization**, integrability: a function on
the image of the chart at `c` is integrable on the part covered by `g '' U` exactly when its
pull-back by `g`, multiplied by the Jacobian, is integrable on the part of `U` sent into the
domain of the chart. -/
theorem integrableOn_chart_iff_parametrization (μ : Measure E) [μ.IsAddHaarMeasure] (c : M)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U) (G : E → F) :
    IntegrableOn G ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g '' U)) μ ↔
      IntegrableOn (fun z => |((tangentCoordChange I (g z) c (g z)).comp
          (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)).det| • G (extChartAt I c (g z)))
        (U ∩ g ⁻¹' (extChartAt I c).source) μ := by
  have hs := measurableSet_inter_preimage_source I hU
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt) c
  rw [← image_extChartAt_comp I c]
  refine integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs
    (fun z hz => (hasFDerivAt_extChartAt_comp I (hg z hz.1) hz.2).hasFDerivWithinAt) ?_ G
  intro z hz z' hz' h
  exact hinj hz.1 hz'.1 ((extChartAt I c).injOn hz.2 hz'.2 h)

/-- **Change of variables between a chart and a parametrization**: the integral of a function
over the part of the image of the chart at `c` covered by `g '' U` is the integral of its
pull-back by `g`, multiplied by the Jacobian, over the part of `U` sent into the domain of the
chart. -/
theorem setIntegral_chart_eq_parametrization (μ : Measure E) [μ.IsAddHaarMeasure] (c : M)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U) (G : E → F) :
    ∫ y in (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' (g '' U), G y ∂μ =
      ∫ z in U ∩ g ⁻¹' (extChartAt I c).source,
        |((tangentCoordChange I (g z) c (g z)).comp
          (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)).det| • G (extChartAt I c (g z)) ∂μ := by
  have hs := measurableSet_inter_preimage_source I hU
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt) c
  rw [← image_extChartAt_comp I c]
  refine integral_image_eq_integral_abs_det_fderiv_smul μ hs
    (fun z hz => (hasFDerivAt_extChartAt_comp I (hg z hz.1) hz.2).hasFDerivWithinAt) ?_ G
  intro z hz z' hz' h
  exact hinj hz.1 hz'.1 ((extChartAt I c).injOn hz.2 hz'.2 h)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The integrand of a chart integral, pulled back by a parametrization `g` and multiplied by the
Jacobian, is the density pulled back by `g` times the Jacobian of `g`. -/
theorem abs_det_smul_chart_integrand (D : M → F) (c : M) (f : M → ℝ) {g : E → M} {z : E}
    (hz : g z ∈ (extChartAt I c).source) :
    |((tangentCoordChange I (g z) c (g z)).comp (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)).det| •
        ((f ((extChartAt I c).symm (extChartAt I c (g z))) *
          chartJac I c ((extChartAt I c).symm (extChartAt I c (g z)))) •
            D ((extChartAt I c).symm (extChartAt I c (g z)))) =
      (f (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) • D (g z) := by
  rw [(extChartAt I c).left_inv hz, smul_smul]
  congr 1
  have hcomp : ((tangentCoordChange I (g z) c (g z)).comp
      (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E)).det =
      (tangentCoordChange I (g z) c (g z)).det * (mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det :=
    LinearMap.det_comp _ _
  rw [hcomp, abs_mul]
  have h := abs_det_tangentCoordChange_mul_chartJac I hz
  calc |(tangentCoordChange I (g z) c (g z)).det| *
        |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| * (f (g z) * chartJac I c (g z))
      = (|(tangentCoordChange I (g z) c (g z)).det| * chartJac I c (g z)) *
        (f (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) := by ring
    _ = _ := by rw [h, one_mul]

/-- **Integration through a parametrization.**  Let `D` be a continuous density of compact
support on `M`, and let `g` be a map from the model vector space to `M` which is differentiable
and injective on a measurable set `U`, and such that in every chart the points not in `g '' U`
form a set of measure zero.  Then the sum, over a partition of unity subordinate to chart
domains, of the integrals of `D` in these charts is the integral over `U` of `D ∘ g` times the
absolute value of the Jacobian determinant of `g`. -/
theorem finsum_chartIntegral_eq_setIntegral (μ : Measure E) [μ.IsAddHaarMeasure] {D : M → F}
    (hD : HasCompactSupport D) (hDc : IsContinuousDensity I D) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M, μ ((extChartAt I x).target \ (extChartAt I x).symm ⁻¹' (g '' U)) = 0) :
    ∑ᶠ i, chartIntegral I μ D (c i) (ρ i) =
      ∫ z in U, |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det| • D (g z) ∂μ := by
  classical
  have hfin : {i | (support (ρ i) ∩ tsupport D).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hD
  set S := hfin.toFinset with hS
  have hSmem : ∀ i, (support (ρ i) ∩ tsupport D).Nonempty → i ∈ S := fun i hi => by
    simpa [hS] using hi
  have hzero : ∀ i, i ∉ S → chartIntegral I μ D (c i) (ρ i) = 0 := fun i hi => by
    refine chartIntegral_eq_zero I μ D (c i) (ρ i) fun x => ?_
    by_contra hne
    push Not at hne
    exact hi (hSmem i ⟨x, hne.1, subset_tsupport D hne.2⟩)
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun i hi => by
      by_contra h; exact hi (hzero i h)]
  -- the pull-back of the `i`-th piece
  set G : ι → E → F := fun i z =>
    (ρ i (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) • D (g z) with hG
  have hcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hvanish : ∀ i, ∀ z ∈ U \ (U ∩ g ⁻¹' (extChartAt I (c i)).source), G i z = 0 := by
    intro i z hz
    have : ρ i (g z) = 0 := by
      by_contra hne
      exact hz.2 ⟨hz.1, hρ i (subset_tsupport _ hne)⟩
    simp only [hG, this, zero_mul, zero_smul]
  have hint : ∀ i, IntegrableOn (G i) U μ := by
    intro i
    have h1 := integrableOn_chart I μ hD hDc (c i) (ρ i).continuous (hρ i)
    have h2 := (integrableOn_chart_iff_parametrization I μ (c i) hU hg hinj _).1
      (h1.mono_set inter_subset_left)
    have h3 : IntegrableOn (G i) (U ∩ g ⁻¹' (extChartAt I (c i)).source) μ := by
      refine h2.congr_fun (fun z hz => ?_) (measurableSet_inter_preimage_source I hU hcont (c i))
      exact abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2
    exact h3.of_forall_sdiff_eq_zero hU (hvanish i)
  have hpiece : ∀ i ∈ S, chartIntegral I μ D (c i) (ρ i) = ∫ z in U, G i z ∂μ := by
    intro i _
    unfold chartIntegral
    have hae : ((extChartAt I (c i)).target ∩ (extChartAt I (c i)).symm ⁻¹' (g '' U) : Set E)
        =ᵐ[μ] (extChartAt I (c i)).target := by
      refine ae_eq_set.2 ⟨?_, ?_⟩
      · rw [sdiff_eq_empty.2 inter_subset_left]
        exact measure_empty
      · rw [sdiff_self_inter]
        exact hnull (c i)
    rw [← setIntegral_congr_set hae, setIntegral_chart_eq_parametrization I μ (c i) hU hg hinj]
    rw [setIntegral_congr_fun (measurableSet_inter_preimage_source I hU hcont (c i))
      fun z hz => abs_det_smul_chart_integrand I D (c i) (ρ i) hz.2]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left (hvanish i)).symm
  rw [Finset.sum_congr rfl hpiece, ← integral_finsetSum _ fun i _ => hint i]
  refine setIntegral_congr_fun hU fun z _ => ?_
  show ∑ i ∈ S, (ρ i (g z) * |(mfderiv 𝓘(ℝ, E) I g z : E →L[ℝ] E).det|) • D (g z) = _
  by_cases hD0 : D (g z) = 0
  · rw [hD0, smul_zero]
    exact Finset.sum_eq_zero fun i _ => smul_zero _
  have hsum : ∑ i ∈ S, ρ i (g z) = 1 := by
    rw [← ρ.sum_eq_one (mem_univ (g z))]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact hSmem i ⟨g z, hi, subset_tsupport D hD0⟩
  rw [← Finset.sum_smul, ← Finset.sum_mul, hsum, one_mul]

end Manifold
