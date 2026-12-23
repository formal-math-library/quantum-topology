/-
Basic properties of the integral of a differential form over an oriented manifold.
-/
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Integral.Parametrization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sums of chart integrals of a differential form of top degree

`Manifold.chartSum` is the expression which defines the integral of a differential form
(`Manifold.integral` in `Canon/Manifold/Integral.lean`), written for a general partition of unity,
family of charts, basis of the model space and measure.  For a form of top degree which is
continuous in charts and has compact support:

* `Manifold.chartSum_eq_of_partition`: the sum does not depend on the partition of unity nor on
  the charts;
* `Manifold.chartSum_basis`: it does not depend on the basis of the model space;
* `Manifold.chartSum_eq_setIntegral_of_parametrization`: it is the integral of the pull-back of
  the form by any parametrization of almost all of the manifold.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The sign of a family of vectors is unchanged when the vector space, the orientation and the
family are transported by a linear isomorphism. -/
theorem frameSign_map {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [Fintype ι] [DecidableEq ι] (A : V ≃ₗ[ℝ] W) (o : _root_.Orientation ℝ V ι) (v : ι → V) :
    frameSign (_root_.Orientation.map ι A o) (⇑A ∘ v) = frameSign o v := by
  unfold frameSign
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨b', hb', ho'⟩
    refine ⟨b'.map A.symm, ?_, ?_⟩
    · rw [Basis.coe_map, hb']
      funext i
      simp
    · rw [Basis.orientation_map, ho', ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
  · rintro ⟨b, hb, ho⟩
    exact ⟨b.map A, by rw [Basis.coe_map, hb], by rw [Basis.orientation_map, ho]⟩

omit [FiniteDimensional ℝ E] in
/-- The change of coordinates between two preferred charts has invertible derivative at every
point of both domains. -/
theorem det_tangentCoordChange_ne_zero' {c c' x : M} (hx : x ∈ (extChartAt I c).source)
    (hx' : x ∈ (extChartAt I c').source) : (tangentCoordChange I c c' x).det ≠ 0 := by
  have h : (tangentCoordChange I c' c x).comp (tangentCoordChange I c c' x) =
      ContinuousLinearMap.id ℝ E := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [tangentCoordChange_comp (I := I) ⟨⟨hx, hx'⟩, hx⟩, tangentCoordChange_self (I := I) hx]
  have h2 := congrArg ContinuousLinearMap.det h
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
  intro h0
  rw [ContinuousLinearMap.det] at h0
  rw [h0, mul_zero] at h2
  simp [ContinuousLinearMap.det] at h2

/-- The sign of the coordinate frame of a chart for an orientation of the manifold is locally
constant on the domain of the chart. -/
theorem frameSign_chartFrame_eventuallyEq (o : Orientation I M) {c x₀ : M}
    (hx₀ : x₀ ∈ (extChartAt I c).source) :
    ∀ᶠ x in 𝓝 x₀, frameSign (o.toFun x) (chartFrame I c x) =
      frameSign (o.toFun x₀) (chartFrame I c x₀) := by
  have hopen : IsOpen ((extChartAt I c).source ∩ (extChartAt I x₀).source) :=
    (isOpen_extChartAt_source (I := I) c).inter (isOpen_extChartAt_source (I := I) x₀)
  have hmem : x₀ ∈ (extChartAt I c).source ∩ (extChartAt I x₀).source :=
    ⟨hx₀, mem_extChartAt_source (I := I) x₀⟩
  -- the key formula, valid at every point of both chart domains where the orientation is
  -- the one read from the chart at `x₀`
  have key : ∀ x, x ∈ (extChartAt I c).source ∩ (extChartAt I x₀).source →
      (∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x₀,
        (∀ v, A v = tangentCoordChange I x x₀ x v) ∧
          _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x) = o.toFun x₀) →
      frameSign (o.toFun x) (chartFrame I c x) =
        SignType.sign (tangentCoordChange I c x₀ x).det *
          frameSign (o.toFun x₀) (fun i => (finBasis ℝ E i : TangentSpace I x₀)) := by
    rintro x ⟨hxc, hxx₀⟩ ⟨A, hA, hAo⟩
    have : FiniteDimensional ℝ (TangentSpace I x₀) := inferInstanceAs (FiniteDimensional ℝ E)
    let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) := finBasis ℝ E
    rw [← frameSign_map A, hAo]
    have hframe : ⇑A ∘ chartFrame I c x =
        ⇑((tangentCoordChange I c x₀ x : E →L[ℝ] E) : E →ₗ[ℝ] E) ∘ ⇑b := by
      funext i
      exact (hA _).trans
        (tangentCoordChange_comp (I := I) ⟨⟨hxc, mem_extChartAt_source (I := I) x⟩, hxx₀⟩)
    rw [hframe]
    exact frameSign_comp_basis (V := TangentSpace I x₀) (o.toFun x₀) b _
      (det_tangentCoordChange_ne_zero' I hxc hxx₀)
  -- the Jacobian determinant keeps its sign near `x₀`
  have hcont : ContinuousAt (fun x => (tangentCoordChange I c x₀ x).det) x₀ :=
    (ContinuousLinearMap.continuous_det.continuousAt).comp
      ((continuousOn_tangentCoordChange (I := I) c x₀).continuousAt (hopen.mem_nhds hmem))
  have hne : (tangentCoordChange I c x₀ x₀).det ≠ 0 :=
    det_tangentCoordChange_ne_zero' I hx₀ (mem_extChartAt_source (I := I) x₀)
  have hsign : ∀ᶠ x in 𝓝 x₀, SignType.sign (tangentCoordChange I c x₀ x).det =
      SignType.sign (tangentCoordChange I c x₀ x₀).det := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [hcont.eventually_lt continuousAt_const hneg] with x hx
      rw [sign_neg hx, sign_neg hneg]
    · filter_upwards [continuousAt_const.eventually_lt hcont hpos] with x hx
      rw [sign_pos hx, sign_pos hpos]
  have hx₀' := key x₀ hmem (o.locally_const x₀).self_of_nhds
  filter_upwards [hopen.mem_nhds hmem, o.locally_const x₀, hsign] with x hx hA hs
  rw [key x hx hA, hs, hx₀']

/-- The density of a form of top degree which is continuous in charts is a continuous density. -/
theorem isContinuousDensity_formDensity (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    IsContinuousDensity I (formDensity I o α h b) := by
  intro c
  have h1 : ContinuousOn (fun x => frameSign (o.toFun x) (chartFrame I c x))
      (extChartAt I c).source := fun x₀ hx₀ =>
    (continuousAt_const.congr
      (Filter.EventuallyEq.symm (frameSign_chartFrame_eventuallyEq I o hx₀))).continuousWithinAt
  have h2 := hα c (fun i => finBasis ℝ E (Fin.cast h i))
  refine ((h1.smul h2).const_smul |(finBasis ℝ E).det b|).congr fun x _ => ?_
  show chartJac I c x • formDensity I o α h b x = _
  rw [formDensity_basis I o α h (finBasis ℝ E) b x, smul_comm,
    ← frameSign_smul_apply_chartFrame I o α h c x]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The density of a form vanishes where the form does. -/
theorem formDensity_eq_zero (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {x : M} (hx : α x = 0) : formDensity I o α h b x = 0 := by
  rw [formDensity, hx]
  exact smul_zero _

omit [FiniteDimensional ℝ E] in
/-- The density of a form which vanishes outside a compact set has compact support. -/
theorem hasCompactSupport_formDensity (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hc : IsCompact (closure {x | α x ≠ 0}))
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    HasCompactSupport (formDensity I o α h b) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun x hx => ?_)
  intro h0
  exact hx (formDensity_eq_zero I o α h b h0)

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ F] in
/-- The Lebesgue measures attached to two bases of the model space are proportional, the factor
being the absolute value of the determinant of one basis with respect to the other. -/
theorem addHaar_basis_eq_smul (b b' : Basis (Fin (finrank ℝ E)) ℝ E) :
    b.addHaar = ENNReal.ofReal |b.det b'| • b'.addHaar := by
  have h := Measure.addHaarMeasure_unique b.addHaar b'.parallelepiped
  rw [← b'.addHaar_def] at h
  have h2 : b.addHaar (b'.parallelepiped : Set E) = ENNReal.ofReal |b.det b'| :=
    Measure.addHaar_parallelepiped b b'
  rw [h2] at h
  exact h

/-- Chart integrals of the density of a form do not depend on the basis of the model space: the
density and the Lebesgue measure change by inverse factors. -/
theorem chartIntegral_formDensity_basis (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) (c : M) (f : M → ℝ) :
    chartIntegral I b'.addHaar (formDensity I o α h b') c f =
      chartIntegral I b.addHaar (formDensity I o α h b) c f := by
  unfold chartIntegral
  rw [addHaar_basis_eq_smul b b', Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show _ • formDensity I o α h b' _ = _ • _ • formDensity I o α h b _
  rw [formDensity_basis I o α h b b', smul_comm]

/-- The sum of chart integrals which defines the integral of a differential form `α` of top
degree, written for a general family of weights `ρ i`, a family of chart centres `c i`, a basis
`b` of the model space and a measure `μ` on it: the sum over `i` of the integrals, over the image
of the preferred chart at `c i`, of `(ρ i * ε) • α (∂₁, …, ∂ₙ)`, where `∂₁, …, ∂ₙ` are the tangent
vectors with coordinates `b 1, …, b n` in that chart and `ε` is the sign of this frame for the
orientation `o`. -/
def chartSum (o : Orientation I M) {k : ℕ} (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F)
    (h : k = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*}
    (ρ : ι → M → ℝ) (c : ι → M) : F :=
  ∑ᶠ i, ∫ y in (extChartAt I (c i)).target,
    (ρ i ((extChartAt I (c i)).symm y) *
        frameSign (o.toFun ((extChartAt I (c i)).symm y)) (fun j =>
          tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
            ((extChartAt I (c i)).symm y) (b j))) •
      α ((extChartAt I (c i)).symm y) (fun j =>
        tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
          ((extChartAt I (c i)).symm y) (b (Fin.cast h j))) ∂μ

omit [BorelSpace E] in
/-- A sum of chart integrals of a form is the sum of the chart integrals of its density. -/
theorem chartSum_eq_finsum_chartIntegral (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) (μ : Measure E) {ι : Type*} (ρ : ι → M → ℝ)
    (c : ι → M) :
    chartSum I o α h b μ ρ c = ∑ᶠ i, chartIntegral I μ (formDensity I o α h b) (c i) (ρ i) := by
  unfold chartSum chartIntegral
  refine finsum_congr fun i => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (_ * _) • _ = (_ * _) • _
  rw [mul_smul, mul_smul]
  congr 1
  exact frameSign_smul_apply_comp I o α h b _
    ((tangentCoordChange I (c i) _ _ : E →L[ℝ] E) : E →ₗ[ℝ] E)

/-- **Independence of the basis.**  A sum of chart integrals of a form does not depend on the
basis of the model space, when the measure is the Lebesgue measure of the basis. -/
theorem chartSum_basis (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F) (h : k = finrank ℝ E)
    (b b' : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*} (ρ : ι → M → ℝ) (c : ι → M) :
    chartSum I o α h b' b'.addHaar ρ c = chartSum I o α h b b.addHaar ρ c := by
  rw [chartSum_eq_finsum_chartIntegral, chartSum_eq_finsum_chartIntegral]
  exact finsum_congr fun i => chartIntegral_formDensity_basis I o α h b b' (c i) (ρ i)

/-- **Independence of the partition of unity.**  Let `α` be a differential form of top degree
which is continuous in charts and vanishes outside a compact set.  The sum of its chart integrals
is the same for any two partitions of unity subordinate to chart domains. -/
theorem chartSum_eq_of_partition (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {ι ι' : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    (ρ' : PartitionOfUnity ι' M) (c' : ι' → M)
    (hρ' : ρ'.IsSubordinate fun i => (extChartAt I (c' i)).source) :
    chartSum I o α h b b.addHaar (fun i => ⇑(ρ i)) c =
      chartSum I o α h b b.addHaar (fun i => ⇑(ρ' i)) c' := by
  rw [chartSum_eq_finsum_chartIntegral, chartSum_eq_finsum_chartIntegral]
  exact finsum_chartIntegral_eq I b.addHaar (hasCompactSupport_formDensity I o hc h b)
    (isContinuousDensity_formDensity I o hα h b) ρ c hρ ρ' c' hρ'

/-- **Integration through a parametrization.**  Let `α` be a differential form of top degree on
`M` which is continuous in charts and vanishes outside a compact set, and let `g` be a map from
the model vector space to `M` which is differentiable and injective on a measurable set `U`, and
such that in every chart the points not in `g '' U` form a set of measure zero.  Then the sum of
the chart integrals of `α` over a partition of unity subordinate to chart domains is the integral
over `U` of the pull-back of `α` by `g` evaluated on the basis `b`, with the sign of the image of
this basis for the orientation. -/
theorem chartSum_eq_setIntegral_of_parametrization (o : Orientation I M) {k : ℕ}
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F} (hα : ContinuousInCharts I α)
    (hc : IsCompact (closure {x | α x ≠ 0})) (h : k = finrank ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {ι : Type*}
    (ρ : PartitionOfUnity ι M) (c : ι → M)
    (hρ : ρ.IsSubordinate fun i => (extChartAt I (c i)).source)
    {g : E → M} {U : Set E} (hU : MeasurableSet U)
    (hg : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, E) I g z) (hinj : InjOn g U)
    (hnull : ∀ x : M,
      b.addHaar ((extChartAt I x).target \ (extChartAt I x).symm ⁻¹' (g '' U)) = 0) :
    chartSum I o α h b b.addHaar (fun i => ⇑(ρ i)) c = ∫ z in U,
      frameSign (o.toFun (g z)) (fun i => mfderiv 𝓘(ℝ, E) I g z (b i)) •
        α (g z) (fun i => mfderiv 𝓘(ℝ, E) I g z (b (Fin.cast h i))) ∂b.addHaar := by
  rw [chartSum_eq_finsum_chartIntegral]
  have := finsum_chartIntegral_eq_setIntegral I b.addHaar
    (hasCompactSupport_formDensity I o hc h b) (isContinuousDensity_formDensity I o hα h b)
    ρ c hρ hU hg hinj hnull
  refine this.trans (setIntegral_congr_fun hU fun z _ => ?_)
  exact (frameSign_smul_apply_comp I o α h b (g z)
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I g z) : E →ₗ[ℝ] E)).symm

variable [T2Space M] [SigmaCompactSpace M]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The chosen partition of unity is subordinate to the domains of the extended charts. -/
theorem chartPartition_isSubordinate :
    (chartPartition I M).1.toPartitionOfUnity.IsSubordinate
      fun c : M => (extChartAt I c).source := by
  intro c
  show tsupport _ ⊆ (extChartAt I c).source
  rw [extChartAt_source]
  exact (chartPartition I M).2 c

end Manifold
