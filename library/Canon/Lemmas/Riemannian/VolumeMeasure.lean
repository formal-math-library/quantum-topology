/-
The volume measure of a Riemannian metric in the charts of the atlas.
-/
import Canon.Lemmas.Riemannian.VolumePullback
import Canon.Riemannian.VolumeMeasure

/-!
# The volume measure in a chart

* `Riemannian.chartVolumeMeasure_eq_of_subset`: the chart measures agree on overlaps.
* `Riemannian.volumeMeasure_apply_of_subset_source`: inside the domain of a chart of the atlas the
  volume measure is the integral of `√(det g_ij)`.
* `Riemannian.volumeMeasure_univ`: its total mass is `Riemannian.volume`.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- The coordinates of the points of a Borel set form a Borel set. -/
theorem measurableSet_symm_preimage_inter_target {B : Set M} (hB : MeasurableSet B)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    MeasurableSet (e.symm ⁻¹' B ∩ e.target) := by
  have h : Measurable (e.target.domRestrict e.symm) := e.continuousOn_symm.domRestrict.measurable
  have := e.open_target.measurableSet.subtype_image (h hB)
  convert! this using 1
  ext y
  simp [and_comm]

/-- The measure of a chart on a Borel set is the integral of the density over its coordinates. -/
theorem chartVolumeMeasure_apply {B : Set M} (hB : MeasurableSet B)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    chartVolumeMeasure g e B =
      ∫⁻ y in e.symm ⁻¹' B ∩ e.target, chartVolumeDensity g e y := by
  rw [chartVolumeMeasure, Measure.map_apply_of_aemeasurable
    (e.continuousOn_symm.aemeasurable e.open_target.measurableSet) hB,
    Measure.restrict_apply' e.open_target.measurableSet,
    withDensity_apply _ (measurableSet_symm_preimage_inter_target hB e)]

/-- The measures of two charts of the atlas agree on the Borel subsets of their overlap. -/
theorem chartVolumeMeasure_eq_of_subset
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hf : f ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {B : Set M} (hB : MeasurableSet B) (hBe : B ⊆ e.source) (hBf : B ⊆ f.source) :
    chartVolumeMeasure g f B = chartVolumeMeasure g e B := by
  rw [chartVolumeMeasure_apply hB, chartVolumeMeasure_apply hB]
  have h := lintegral_gramDensity_eq_of_subset (g := g) f.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf))
    (G := fun y => AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner f y)
    (fun _ _ _ _ => rfl) he (measurableSet_symm_preimage_inter_target hB f) inter_subset_right
    (f.symm.injOn.mono inter_subset_right) fun y hy => hBe hy.1
  simp only [← chartVolumeDensity_eq] at h
  rw [h.2]
  congr 2
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, e.map_source (hBe hy.1)⟩
    show e.symm (e (f.symm y)) ∈ B
    rw [e.left_inv (hBe hy.1)]
    exact hy.1
  · intro hz
    refine ⟨f (e.symm z), ⟨?_, f.map_source (hBf hz.1)⟩, ?_⟩
    · show f.symm (f (e.symm z)) ∈ B
      rw [f.left_inv (hBf hz.1)]
      exact hz.1
    · show e (f.symm (f (e.symm z))) = z
      rw [f.left_inv (hBf hz.1), e.right_inv hz.2]

/-- The measure of a chart gives measure zero to the Borel sets outside the domain of the chart. -/
theorem chartVolumeMeasure_eq_zero_of_disjoint
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {B : Set M} (hB : MeasurableSet B)
    (hBe : Disjoint B e.source) : chartVolumeMeasure g e B = 0 := by
  rw [chartVolumeMeasure_apply hB]
  have : e.symm ⁻¹' B ∩ e.target = ∅ := eq_empty_of_forall_notMem fun y hy =>
    disjoint_left.1 hBe hy.1 (e.map_target hy.2)
  simp [this]

/-- The volume measure is the chart measure on the Borel subsets of the domain of a chart. -/
theorem volumeMeasure_eq_chartVolumeMeasure
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {B : Set M} (hB : MeasurableSet B)
    (hBe : B ⊆ e.source) : Riemannian.volumeMeasure g B = chartVolumeMeasure g e B := by
  set μ := Riemannian.volumeMeasure g
  set ν := (chartVolumeMeasure g e).restrict e.source + μ.restrict e.sourceᶜ
  have hS := e.open_source.measurableSet
  have hle : μ ≤ ν := iSup₂_le fun f hf => Measure.le_iff.2 fun A hA => by
    have hsplit : chartVolumeMeasure g f A = chartVolumeMeasure g f (A ∩ e.source) +
        chartVolumeMeasure g f (A \ e.source) := (measure_inter_add_sdiff A hS).symm
    rw [hsplit, Measure.add_apply, Measure.restrict_apply hA, Measure.restrict_apply hA,
      ← sdiff_eq]
    refine add_le_add ?_
      ((Measure.le_iff.1 (le_biSup (chartVolumeMeasure g) hf)) _ (hA.diff hS))
    have hm := hA.inter hS
    have hzero : chartVolumeMeasure g f ((A ∩ e.source) \ f.source) = 0 :=
      chartVolumeMeasure_eq_zero_of_disjoint f (hm.diff f.open_source.measurableSet)
        disjoint_sdiff_left
    rw [← measure_inter_add_sdiff (μ := chartVolumeMeasure g f) (A ∩ e.source)
      f.open_source.measurableSet, hzero, add_zero,
      chartVolumeMeasure_eq_of_subset he hf (hm.inter f.open_source.measurableSet)
        (inter_subset_left.trans inter_subset_right) inter_subset_right]
    exact measure_mono inter_subset_left
  refine le_antisymm ?_ (Measure.le_iff.1 (le_biSup (chartVolumeMeasure g) he) B hB)
  refine (Measure.le_iff.1 hle B hB).trans_eq ?_
  rw [Measure.add_apply, Measure.restrict_apply hB, Measure.restrict_apply hB,
    inter_eq_left.2 hBe, show B ∩ e.sourceᶜ = ∅ from sdiff_eq_empty.2 hBe, measure_empty, add_zero]

/-- Inside the domain of a chart of the atlas the volume measure is the integral of
`√(det g_ij)` over the coordinates. -/
theorem volumeMeasure_apply_of_subset_source
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {B : Set M} (hB : MeasurableSet B)
    (hBe : B ⊆ e.source) :
    Riemannian.volumeMeasure g B = ∫⁻ y in e '' B, chartVolumeDensity g e y := by
  rw [volumeMeasure_eq_chartVolumeMeasure he hB hBe, chartVolumeMeasure_apply hB,
    e.image_eq_target_inter_inv_preimage hBe, inter_comm]

/-- The total mass of the volume measure is the volume of the manifold. -/
theorem volumeMeasure_univ [SecondCountableTopology M] :
    Riemannian.volumeMeasure g univ = Riemannian.volume g := by
  refine le_antisymm ?_ (iSup_le fun m => iSup_le fun e => iSup_le fun A => iSup_le fun he =>
    iSup_le fun hA => iSup_le fun hd => ?_)
  · rcases isEmpty_or_nonempty M with hM | hM
    · simp [univ_eq_empty_iff.2 hM]
    obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
      fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source
    have hcov : ⋃ x ∈ t, (chartAt (EuclideanSpace ℝ (Fin n)) x).source = univ := by
      rw [ht]
      exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
    have htne : t.Nonempty := nonempty_iff_ne_empty.2 fun h => by
      simp [h, empty_ne_univ] at hcov
    obtain ⟨s, rfl⟩ := htc.exists_eq_range htne
    set e : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun k => chartAt _ (s k)
    have he : ∀ k, e k ∈ atlas (EuclideanSpace ℝ (Fin n)) M := fun k => chart_mem_atlas _ _
    set D : ℕ → Set M := disjointed fun k => (e k).source
    have hD : ∀ k, MeasurableSet (D k) := fun k =>
      MeasurableSet.disjointed (fun k => (e k).open_source.measurableSet) k
    have hDe : ∀ k, D k ⊆ (e k).source := fun k => disjointed_subset _ k
    have hDU : ⋃ k, D k = univ := by
      rw [iUnion_disjointed, ← hcov, biUnion_range]
    rw [← hDU, measure_iUnion (disjoint_disjointed _) hD, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    rw [Finset.sum_congr rfl fun k _ => volumeMeasure_apply_of_subset_source (he k) (hD k) (hDe k)]
    let σ : Fin F.card ≃ F := F.equivFin.symm
    rw [← Finset.sum_coe_sort, ← σ.sum_comp]
    refine le_iSup_of_le F.card (le_iSup_of_le (fun a => e (σ a)) (le_iSup_of_le
      (fun a => e (σ a) '' D (σ a)) (le_iSup_of_le (fun a => he _) (le_iSup_of_le (fun a => ?_)
        (le_iSup_of_le ?_ le_rfl)))))
    · dsimp only
      rw [(e (σ a)).image_eq_target_inter_inv_preimage (hDe _), inter_comm]
      exact ⟨measurableSet_symm_preimage_inter_target (hD _) _, inter_subset_right⟩
    · intro a b hab
      dsimp only
      have hD' : ∀ k, (e k).symm '' (e k '' D k) = D k := fun k =>
        (e k).toPartialEquiv.symm_image_image_of_subset_source (hDe k)
      rw [hD', hD']
      exact disjoint_disjointed _ fun h => hab (σ.injective (Subtype.ext h))
  · have hsrc : ∀ i, (e i).symm '' A i ⊆ (e i).source := fun i =>
      image_subset_iff.2 fun y hy => (e i).map_target ((hA i).2 hy)
    have himg : ∀ i, (e i).symm '' A i = (e i).source ∩ e i ⁻¹' A i := fun i =>
      (e i).symm.image_eq_target_inter_inv_preimage (hA i).2
    have hmeas : ∀ i, MeasurableSet ((e i).symm '' A i) := fun i => by
      rw [himg i]
      have h : Measurable ((e i).source.domRestrict (e i)) :=
        (e i).continuousOn.domRestrict.measurable
      have := (e i).open_source.measurableSet.subtype_image (h (hA i).1)
      convert! this using 1
      ext x
      simp [and_comm]
    calc ∑ i, ∫⁻ y in A i, chartVolumeDensity g (e i) y
        = ∑ i, Riemannian.volumeMeasure g ((e i).symm '' A i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [volumeMeasure_apply_of_subset_source (he i) (hmeas i) (hsrc i),
            (show e i '' ((e i).symm '' A i) = A i from
              (e i).toPartialEquiv.image_symm_image_of_subset_target (hA i).2)]
      _ ≤ Riemannian.volumeMeasure g univ := by
          rw [← tsum_fintype (L := SummationFilter.unconditional _),
            ← measure_iUnion hd hmeas]
          exact measure_mono (subset_univ _)

end Riemannian
