/-
Continuous dependence on a parameter of the integral of a form over a compact manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.Fubini
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Integrals of forms depending on a parameter

* `Manifold.continuous_integral_of_forall_continuousOn`: if the values on the coordinate frames
  depend continuously on the parameter and the point, the integral depends continuously on the
  parameter.
* `Manifold.continuous_integral_pullback_slice`: the integrals of the vertical slices of a smooth
  form on a product are continuous.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Filter

noncomputable section

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]

/-- The integral over a compact manifold of a family of forms of top degree whose values on the
coordinate frames are continuous in the parameter and the point is continuous in the parameter. -/
theorem continuous_integral_of_forall_continuousOn (o : Orientation J N)
    {β : X → (y : N) → TangentSpace J y [⋀^Fin (finrank ℝ F)]→L[ℝ] V}
    (hβ : ∀ c : N, ContinuousOn (fun p : X × N => β p.1 p.2 (chartFrame J c p.2))
      (univ ×ˢ (extChartAt J c).source)) :
    Continuous fun x => integral J o (β x) := by
  simp only [integral_eq_sum_chartTerm]
  refine continuous_finsetSum _ fun c _ => ?_
  set e := extChartAt J c
  set ρ := (chartPartition J N).1
  set K : Set F := e '' tsupport (ρ c)
  have hsub : tsupport (ρ c) ⊆ e.source := chartPartition_isSubordinate J c
  have hK : IsCompact K := ((isClosed_tsupport _).isCompact).image_of_continuousOn
    ((continuousOn_extChartAt c).mono hsub)
  have hKt : K ⊆ e.target := by rintro _ ⟨y, hy, rfl⟩; exact e.map_source (hsub hy)
  set g : X → F → V := fun x z =>
    (ρ c (e.symm z) * frameSign (o.toFun (e.symm z)) (chartFrame J c (e.symm z))) •
      β x (e.symm z) (chartFrame J c (e.symm z))
  have hzero : ∀ x, ∀ z ∈ e.target, z ∉ K → g x z = 0 := fun x z hz hzK => by
    have : ρ c (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hzK ⟨_, h, e.right_inv hz⟩
    simp only [g, this, zero_mul, zero_smul]
  have hgc : ContinuousOn (fun p : X × F => g p.1 p.2) (univ ×ˢ K) := by
    have hs : ContinuousOn (fun p : X × F => e.symm p.2) (univ ×ˢ K) :=
      (continuousOn_extChartAt_symm c).comp continuousOn_snd fun p hp => hKt hp.2
    have hsrc : MapsTo (fun p : X × F => e.symm p.2) (univ ×ˢ K) e.source := fun p hp =>
      e.map_target (hKt hp.2)
    refine ((((ρ c).contMDiff.continuous.comp_continuousOn hs).mul ?_)).smul
      ((hβ c).comp (continuousOn_fst.prodMk hs) fun p hp => ⟨mem_univ _, hsrc hp⟩)
    refine ContinuousOn.comp (g := fun y => frameSign (o.toFun y) (chartFrame J c y))
      (fun y hy => ContinuousAt.continuousWithinAt ?_) hs hsrc
    exact continuousAt_const.congr ((frameSign_chartFrame_eventuallyEq J o hy).mono fun _ h => h.symm)
  have heq : ∀ x, ∫ z in e.target, g x z ∂(finBasis ℝ F).addHaar =
      ∫ z in K, g x z ∂(finBasis ℝ F).addHaar := fun x =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target J c) hKt
      fun z hz => hzero x z hz.1 hz.2
  simp only [g] at heq
  simp only [heq]
  obtain ⟨C, hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hgc
  refine continuous_of_dominated (bound := fun _ => C) (fun x => ?_) (fun x => ?_) ?_ ?_
  · exact (hgc.comp (continuousOn_const.prodMk continuousOn_id) fun z hz =>
      ⟨mem_univ x, hz⟩).aestronglyMeasurable_of_isCompact hK hK.measurableSet
  · exact (ae_restrict_mem hK.measurableSet).mono fun z hz => hC (x, z) ⟨mem_univ x, hz⟩
  · have : IsFiniteMeasure ((finBasis ℝ F).addHaar.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact integrable_const C
  · exact (ae_restrict_mem hK.measurableSet).mono fun z hz =>
      hgc.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ x, hz⟩

omit [CompactSpace X] [FirstCountableTopology X] in
/-- The integrals over the vertical slices of a smooth form on a product of compact manifolds
depend continuously on the slice. -/
theorem continuous_integral_pullback_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    {k : ℕ} (hk : k = finrank ℝ F) (o : Orientation J N)
    {γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] V}
    (hγ : IsSmoothForm (I.prod J) γ) :
    Continuous fun x : M => integral J o (pullback J (I.prod J) (fun y => (x, y)) γ) := by
  subst hk
  have := Manifold.metrizableSpace I M
  refine continuous_integral_of_forall_continuousOn o fun c' => ?_
  intro p hp
  set c := p.1
  have hc : ContinuousOn (fun q : M × N => γ q fun i =>
      tangentCoordChange (I.prod J) (c, c') q q ((0, finBasis ℝ F i) : E × F))
      (extChartAt (I.prod J) (c, c')).source :=
    hγ.continuousInCharts (I.prod J) (c, c') fun i => ((0, finBasis ℝ F i) : E × F)
  have hsrc : (extChartAt (I.prod J) (c, c')).source =
      (extChartAt I c).source ×ˢ (extChartAt J c').source := by
    rw [extChartAt_prod]; rfl
  rw [hsrc] at hc
  have heq : ∀ q ∈ (extChartAt I c).source ×ˢ (extChartAt J c').source,
      pullback J (I.prod J) (fun y => (q.1, y)) γ q.2 (chartFrame J c' q.2) =
        γ q fun i => tangentCoordChange (I.prod J) (c, c') q q ((0, finBasis ℝ F i) : E × F) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [pullback_apply]
    congr 1
    funext i
    rw [mfderiv_prod_right,
      tangentCoordChange_prod (p := (c, c')) (q := (x, y)) (z := (x, y))
        ⟨hx, mem_extChartAt_source (I := I) x⟩ ⟨hy, mem_extChartAt_source (I := J) y⟩]
    exact Prod.ext (tangentCoordChange I c x x).map_zero.symm rfl
  have hat : ContinuousWithinAt (fun q : M × N => γ q fun i =>
      tangentCoordChange (I.prod J) (c, c') q q ((0, finBasis ℝ F i) : E × F))
      (univ ×ˢ (extChartAt J c').source) p := by
    refine (hc.continuousAt ?_).continuousWithinAt
    exact ((isOpen_extChartAt_source c).prod (isOpen_extChartAt_source c')).mem_nhds
      ⟨mem_extChartAt_source c, hp.2⟩
  refine hat.congr_of_eventuallyEq ?_ (heq p ⟨mem_extChartAt_source c, hp.2⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (((isOpen_extChartAt_source c).prod (isOpen_extChartAt_source c')).mem_nhds
      (show p ∈ (extChartAt I c).source ×ˢ (extChartAt J c').source from
        ⟨mem_extChartAt_source c, hp.2⟩))] with q hq
  exact heq q hq

end Manifold
