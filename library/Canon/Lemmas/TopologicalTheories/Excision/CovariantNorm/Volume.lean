/-
The Riemannian measure of a bifold off its singular set.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Volume

/-!
# The Riemannian measure of a bifold

The Riemannian measure of a bifold metric `g` has the density `√(det g)` on the sets of free points
on which a chart is injective.  A chart identifies at most `2 ^ n` points, one in each orthant, so
integrals over a part of a chart and over its image are comparable.

## Main definition

* `FarTopology.Excision.CovariantNorm.riemannianVolume`

## Main results

* `FarTopology.Excision.CovariantNorm.restrict_riemannianVolume`: the measure in a chart.
* `FarTopology.Excision.CovariantNorm.lintegral_image_le`,
  `FarTopology.Excision.CovariantNorm.lintegral_le_mul`: integrals in a chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory InstantonWeb

noncomputable section

namespace FarTopology.Excision.CovariantNorm

section Orthants

variable {n : ℕ}

/-- The points whose coordinates with non-negative values are those in `s`. -/
def orthant (s : Finset (Fin n)) : Set (Coord n) := {z | ∀ k, 0 ≤ z k ↔ k ∈ s}

theorem measurableSet_orthant (s : Finset (Fin n)) : MeasurableSet (orthant s) := by
  have h (k : Fin n) : MeasurableSet {z : Coord n | 0 ≤ z k ↔ k ∈ s} := by
    have h1 : MeasurableSet {z : Coord n | 0 ≤ z k} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet
    by_cases hk : k ∈ s
    · simpa [hk] using h1
    · simpa [hk, compl_ofPred] using h1.compl
  simpa only [orthant, ofPred_forall] using MeasurableSet.iInter h

theorem iUnion_orthant : ⋃ s : Finset (Fin n), orthant s = univ :=
  eq_univ_of_forall fun z => mem_iUnion.2 ⟨Finset.univ.filter (0 ≤ z ·), fun k => by simp⟩

theorem pairwise_disjoint_orthant :
    Pairwise (Function.onFun Disjoint (orthant : Finset (Fin n) → Set (Coord n))) := fun _ _ hst =>
  disjoint_left.2 fun _ hs ht => hst (Finset.ext fun k => (hs k).symm.trans (ht k))

/-- A hyperplane has measure zero. -/
theorem volume_setOf_apply_eq (k : Fin n) (r : ℝ) : volume {z : Coord n | z k = r} = 0 := by
  have h1 : MeasurableSet {x : Fin n → ℝ | x k = r} :=
    (isClosed_eq (continuous_apply k) continuous_const).measurableSet
  exact ((PiLp.volume_preserving_ofLp (Fin n)).measure_preimage h1.nullMeasurableSet).trans
    (Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) k r)

/-- A point which is not free has a coordinate zero. -/
theorem volume_setOf_not_isFree (T : Finset (Fin n)) :
    volume {z : Coord n | ¬ IsFree T z} = 0 := by
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null fun k =>
    volume_setOf_apply_eq k 0)
  simp only [IsFree, not_forall] at hz
  obtain ⟨s, -, hs, h1⟩ := hz
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h1
  refine mem_iUnion.2 ⟨k, ?_⟩
  have h2 := congrArg (fun z : Coord n => z k) hs
  rw [Pi.one_apply] at hk
  have h3 : s k = -1 := (Int.units_eq_one_or _).resolve_left hk
  have h4 : -z k = z k := by simpa [signAct, h3] using h2
  show z k = 0
  linarith

/-- The points which are not free do not count. -/
theorem lintegral_inter_isFree (T : Finset (Fin n)) (D : Set (Coord n)) (f : Coord n → ℝ≥0∞) :
    ∫⁻ z in D ∩ {z | IsFree T z}, f z = ∫⁻ z in D, f z := by
  have h : (D ∩ {z | IsFree T z} : Set (Coord n)) =ᵐ[volume] D :=
    inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 (volume_setOf_not_isFree T))
  exact setLIntegral_congr h

end Orthants

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A chart is injective on an orthant. -/
theorem injOn_orthant (i : A.Index) (s : Finset (Fin n)) :
    InjOn (A.chart i) (A.domain i ∩ orthant s) := by
  intro x hx y hy h
  obtain ⟨t, -, rfl⟩ := (A.chart_eq_iff i x hx.1 y hy.1).1 h
  ext k
  obtain ht | ht := Int.units_eq_one_or (t k)
  · simp [signAct, ht]
  have h1 : 0 ≤ x k ↔ 0 ≤ -x k := by
    have h2 := (hx.2 k).trans (hy.2 k).symm
    simpa [signAct, ht] using h2
  have h3 : x k = 0 := by
    rcases le_total 0 (x k) with h4 | h4
    · linarith [h1.1 h4]
    · linarith [h1.2 (by linarith)]
  simp [signAct, h3]

variable (A) in
/-- A measurable set of free points on which a chart is injective. -/
structure IsSheet (i : A.Index) (K : Set (Coord n)) : Prop where
  measurableSet : MeasurableSet K
  isRegularPoint : ∀ z ∈ K, A.IsRegularPoint i z
  injOn : InjOn (A.chart i) K

/-- The root of the determinant of the metric in a chart. -/
def chartDensity (g : BifoldMetric A) (i : A.Index) (z : Coord n) : ℝ≥0∞ :=
  ENNReal.ofReal √(g.gram i z).det

theorem continuousOn_chartDensity (g : BifoldMetric A) (i : A.Index) :
    ContinuousOn (chartDensity g i) (A.domain i) :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
    (continuous_id.matrix_det.comp_continuousOn (continuousOn_pi.2 fun μ => continuousOn_pi.2
      fun ν => (g.contDiffOn_gram i μ ν).continuousOn)))

/-- The free points of a set in an orthant are a sheet. -/
theorem isSheet_orthant {i : A.Index} {D : Set (Coord n)} (hD : MeasurableSet D)
    (h : D ⊆ A.domain i) (s : Finset (Fin n)) :
    IsSheet A i (D ∩ {z | IsFree (A.axes i) z} ∩ orthant s) where
  measurableSet := (hD.inter (GaugeAnalysis.isOpen_setOf_isFree _).measurableSet).inter
    (measurableSet_orthant s)
  isRegularPoint _ hz := ⟨h hz.1.1, hz.1.2⟩
  injOn := (injOn_orthant i s).mono (inter_subset_inter_left _ (inter_subset_left.trans h))

/-- An integral over a set in a chart is the sum of the integrals over its sheets. -/
theorem sum_orthant {i : A.Index} {D : Set (Coord n)} (hD : MeasurableSet D)
    (f : Coord n → ℝ≥0∞) :
    ∑ s, ∫⁻ z in D ∩ {z | IsFree (A.axes i) z} ∩ orthant s, f z = ∫⁻ z in D, f z := by
  have hf := (GaugeAnalysis.isOpen_setOf_isFree (A.axes i)).measurableSet
  rw [← lintegral_inter_isFree (A.axes i), ← tsum_fintype (L := .unconditional _),
    ← lintegral_iUnion (fun s => (hD.inter hf).inter (measurableSet_orthant s)) fun s t hst =>
      (pairwise_disjoint_orthant hst).mono inter_subset_right inter_subset_right,
    ← inter_iUnion, iUnion_orthant, inter_univ]

/-- The Riemannian measure of a bifold off its singular set: the least measure whose values on the
sheets of the charts are at least the integrals of `√(det g)`. -/
def riemannianVolume [MeasurableSpace M] (g : BifoldMetric A) : Measure M :=
  ⨆ (i : A.Index) (K : Set (Coord n)) (_ : IsSheet A i K),
    Measure.map (A.chart i) ((volume.restrict K).withDensity (chartDensity g i))

theorem map_le_riemannianVolume [MeasurableSpace M] (g : BifoldMetric A) {i : A.Index}
    {K : Set (Coord n)} (h : IsSheet A i K) :
    Measure.map (A.chart i) ((volume.restrict K).withDensity (chartDensity g i)) ≤
      riemannianVolume g :=
  le_iSup_of_le i (le_iSup_of_le K (le_iSup_of_le h le_rfl))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [LindelofSpace M] [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
include ho hA

/-- **The Riemannian measure** has the density `√(det g)` on the sheets of the charts. -/
theorem restrict_riemannianVolume {i : A.Index} {K : Set (Coord n)} (h : IsSheet A i K) :
    (riemannianVolume g).restrict (A.chart i '' K) =
      Measure.map (A.chart i) ((volume.restrict K).withDensity (chartDensity g i)) := by
  let V : Measure M := (FurtherProofs.Orbifold.Official.metricFrame g ho hA).volume
  have hV {i : A.Index} {K : Set (Coord n)} (h : IsSheet A i K) :
      Measure.map (A.chart i) ((volume.restrict K).withDensity (chartDensity g i)) =
        V.restrict (A.chart i '' K) :=
    FurtherProofs.Orbifold.Official.map_withDensity_chart (I := I) g ho hA h.measurableSet
      h.isRegularPoint h.injOn
  have h1 : riemannianVolume g ≤ V :=
    iSup_le fun i => iSup_le fun K => iSup_le fun h => (hV h).trans_le Measure.restrict_le_self
  refine le_antisymm ((Measure.restrict_mono subset_rfl h1).trans_eq (hV h).symm) ?_
  have h2 := Measure.restrict_mono (subset_refl (A.chart i '' K)) (map_le_riemannianVolume g h)
  rwa [hV h, Measure.restrict_restrict_of_subset subset_rfl, ← hV h] at h2

/-- An integral over a sheet. -/
theorem lintegral_sheet {i : A.Index} {K : Set (Coord n)} (h : IsSheet A i K) {f : M → ℝ≥0∞}
    (hf : ContinuousOn f Sᶜ) :
    ∫⁻ x in A.chart i '' K, f x ∂riemannianVolume g =
      ∫⁻ z in K, chartDensity g i z * f (A.chart i z) := by
  have hK : A.chart i '' K ⊆ Sᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact fun h1 => (A.chart_mem_iff i z (h.isRegularPoint z hz).1).1 h1 (h.isRegularPoint z hz).2
  have hc : ContinuousOn (A.chart i) K :=
    (A.continuousOn_chart i).mono fun z hz => (h.isRegularPoint z hz).1
  have hm : MeasurableSet (A.chart i '' K) :=
    h.measurableSet.image_of_continuousOn_injOn hc h.injOn
  have hfm := (hf.mono hK).aemeasurable hm (μ := riemannianVolume g)
  rw [restrict_riemannianVolume g ho hA h] at hfm ⊢
  rw [lintegral_map' hfm ((hc.aemeasurable h.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _))]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (((continuousOn_chartDensity g i).mono fun z hz => (h.isRegularPoint z hz).1).aemeasurable
      h.measurableSet) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _

/-- An integral over the image of a set in a chart is at most the integral over the set. -/
theorem lintegral_image_le {i : A.Index} {D : Set (Coord n)} (hD : MeasurableSet D)
    (h : D ⊆ A.domain i) {f : M → ℝ≥0∞} (hf : ContinuousOn f Sᶜ) :
    ∫⁻ x in A.chart i '' D ∩ Sᶜ, f x ∂riemannianVolume g ≤
      ∫⁻ z in D, chartDensity g i z * f (A.chart i z) := by
  have h1 : A.chart i '' D ∩ Sᶜ ⊆
      ⋃ s, A.chart i '' (D ∩ {z | IsFree (A.axes i) z} ∩ orthant s) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hS⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 (iUnion_orthant.symm ▸ mem_univ z : z ∈ ⋃ s, orthant s)
    exact mem_iUnion.2 ⟨s, z, ⟨⟨hz, not_not.1 (mt (A.chart_mem_iff i z (h hz)).2 hS)⟩, hs⟩, rfl⟩
  refine (lintegral_mono_set h1).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype, ← sum_orthant (i := i) hD]
  exact Finset.sum_le_sum fun s _ => (lintegral_sheet g ho hA (isSheet_orthant hD h s) hf).le

/-- An integral over a set in a chart is at most `2 ^ n` times the integral over the bifold. -/
theorem lintegral_le_mul {i : A.Index} {D : Set (Coord n)} (hD : MeasurableSet D)
    (h : D ⊆ A.domain i) {f : M → ℝ≥0∞} (hf : ContinuousOn f Sᶜ) :
    ∫⁻ z in D, chartDensity g i z * f (A.chart i z) ≤
      2 ^ n * ∫⁻ x in Sᶜ, f x ∂riemannianVolume g := by
  rw [← sum_orthant (i := i) hD]
  refine (Finset.sum_le_card_nsmul _ _ (∫⁻ x in Sᶜ, f x ∂riemannianVolume g) fun s _ => ?_).trans_eq
    (by simp)
  have h1 := isSheet_orthant hD h s
  rw [← lintegral_sheet g ho hA h1 hf]
  refine lintegral_mono_set ?_
  rintro _ ⟨z, hz, rfl⟩ hS
  exact (A.chart_mem_iff i z (h hz.1.1)).1 hS hz.1.2

end FarTopology.Excision.CovariantNorm
