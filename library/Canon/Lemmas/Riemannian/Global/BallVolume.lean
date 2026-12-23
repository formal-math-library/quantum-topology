/-
Balls of a Riemannian metric and their volumes.
-/
import Canon.Lemmas.Riemannian.VolumeMeasure
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Warped
import Canon.Riemannian.Ball
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Balls and their volumes

* `Riemannian.isOpen_ball`, `Riemannian.mem_ball_self`, `Riemannian.measurableSet_ball`.
* `Riemannian.volumeMeasure_compact_lt_top`, `Riemannian.isFiniteMeasure_volumeMeasure`.
* `Riemannian.one_le_volumeMeasure_ball_of_dim_zero`: in dimension zero every non-empty ball has
  volume at least one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set MeasureTheory Filter

namespace Riemannian

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The centre lies in every ball of positive radius. -/
theorem mem_ball_self (x : M) {r : ℝ} (hr : 0 < r) : x ∈ Riemannian.ball g x r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  show Manifold.riemannianEDist 𝓘(ℝ, E) x x < ENNReal.ofReal r
  rw [Manifold.riemannianEDist_self]
  exact ENNReal.ofReal_pos.2 hr

/-- A smaller radius gives a smaller ball. -/
theorem ball_subset_ball (x : M) {r s : ℝ} (h : r ≤ s) :
    Riemannian.ball g x r ⊆ Riemannian.ball g x s := fun _ hy =>
  lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal h)

/-- Balls are open. -/
theorem isOpen_ball (x : M) (r : ℝ) : IsOpen (Riemannian.ball g x r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  refine isOpen_iff_mem_nhds.2 fun y (hy : Manifold.riemannianEDist 𝓘(ℝ, E) x y <
    ENNReal.ofReal r) => ?_
  have hpos : 0 < ENNReal.ofReal r - Manifold.riemannianEDist 𝓘(ℝ, E) x y :=
    tsub_pos_of_lt hy
  refine mem_of_superset (eventually_riemannianEDist_lt 𝓘(ℝ, E) y hpos) fun z hz => ?_
  calc Manifold.riemannianEDist 𝓘(ℝ, E) x z
      ≤ Manifold.riemannianEDist 𝓘(ℝ, E) x y + Manifold.riemannianEDist 𝓘(ℝ, E) y z :=
        Manifold.riemannianEDist_triangle
    _ < Manifold.riemannianEDist 𝓘(ℝ, E) x y +
        (ENNReal.ofReal r - Manifold.riemannianEDist 𝓘(ℝ, E) x y) :=
        ENNReal.add_lt_add_left (ne_top_of_lt hy) hz
    _ = ENNReal.ofReal r := add_tsub_cancel_of_le hy.le

/-- Balls are Borel sets. -/
theorem measurableSet_ball [MeasurableSpace M] [BorelSpace M] (x : M) (r : ℝ) :
    MeasurableSet (Riemannian.ball g x r) :=
  (isOpen_ball g x r).measurableSet

end Ball

section Volume

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- A compact set in the domain of a chart has finite volume. -/
theorem volumeMeasure_compact_lt_top_of_subset_source
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {K : Set M} (hK : IsCompact K)
    (hKe : K ⊆ e.source) : Riemannian.volumeMeasure g K < ⊤ := by
  rw [volumeMeasure_apply_of_subset_source he hK.isClosed.measurableSet hKe]
  have hc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  have hsub : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKe hx)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    ((Coord.contDiffOn_volDensity (isMetricOn_chartMetric g he)).continuousOn.mono hsub)
  calc ∫⁻ y in e '' K, chartVolumeDensity g e y
      ≤ ∫⁻ _ in e '' K, ENNReal.ofReal C := by
        refine setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal ?_
        exact (le_abs_self _).trans (hC y hy)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.measure_lt_top

/-- Compact sets have finite volume. -/
theorem volumeMeasure_compact_lt_top {K : Set M} (hK : IsCompact K) :
    Riemannian.volumeMeasure g K < ⊤ := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  choose L hL hLs hLc using fun x : M => local_compact_nhds
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover L fun x _ => hL x
  exact (measure_mono ht).trans_lt <| measure_biUnion_lt_top t.finite_toSet fun x _ =>
    volumeMeasure_compact_lt_top_of_subset_source g (chart_mem_atlas _ x) (hLc x) (hLs x)

/-- The volume measure of a compact manifold is finite. -/
theorem isFiniteMeasure_volumeMeasure [CompactSpace M] :
    IsFiniteMeasure (Riemannian.volumeMeasure g) :=
  ⟨volumeMeasure_compact_lt_top g isCompact_univ⟩

omit [T2Space M] in
/-- A non-empty open set has positive volume. -/
theorem volumeMeasure_pos_of_isOpen {W : Set M} (hW : IsOpen W) (hne : W.Nonempty) :
    0 < Riemannian.volumeMeasure g W := by
  obtain ⟨x, hx⟩ := hne
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x with he
  refine lt_of_lt_of_le ?_ (measure_mono (μ := Riemannian.volumeMeasure g)
    (inter_subset_left : W ∩ e.source ⊆ W))
  rw [volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x)
    (hW.inter e.open_source).measurableSet inter_subset_right]
  have ho : IsOpen (e '' (W ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  have hm := isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hsub : e '' (W ∩ e.source) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hmeas : AEMeasurable (chartVolumeDensity g e)
      (volume.restrict (e '' (W ∩ e.source))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((Coord.contDiffOn_volDensity hm).continuousOn.mono hsub).aemeasurable ho.measurableSet)
  have h1 := (lintegral_eq_zero_iff' hmeas).1 h0
  rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet] at h1
  refine (ho.measure_pos volume ⟨e x, x, ⟨hx, mem_chart_source _ x⟩, rfl⟩).ne' ?_
  refine measure_mono_null (fun y hy => ?_) h1
  exact fun h => (ENNReal.ofReal_pos.2 (Coord.volDensity_pos hm (hsub hy))).ne' (h hy)

omit [T2Space M] in
/-- The volume measure gives positive mass to non-empty open sets. -/
theorem isOpenPosMeasure_volumeMeasure : (Riemannian.volumeMeasure g).IsOpenPosMeasure :=
  ⟨fun _ hW hne => (volumeMeasure_pos_of_isOpen g hW hne).ne'⟩

end Volume

/-- In dimension zero a ball of positive radius has volume at least one. -/
theorem one_le_volumeMeasure_ball_of_dim_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡 0) ∞ (EuclideanSpace ℝ (Fin 0))
      (fun x : M => TangentSpace (𝓡 0) x)) (x : M) {r : ℝ} (hr : 0 < r) :
    1 ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r) := by
  refine le_trans (le_of_eq ?_)
    (measure_mono (singleton_subset_iff.2 (mem_ball_self g x hr)))
  rw [volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x)
    (measurableSet_singleton x) (singleton_subset_iff.2 (mem_chart_source _ x))]
  have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      (MeasurableSet.univ : MeasurableSet
        (univ : Set (EuclideanSpace ℝ (Fin 0)))).nullMeasurableSet
    rw [preimage_univ, ← pi_univ (univ : Set (Fin 0)), volume_pi_pi] at h1
    simpa using h1.symm
  have himg : chartAt (EuclideanSpace ℝ (Fin 0)) x '' {x} = univ := by
    rw [image_singleton]
    exact eq_univ_of_forall fun z => Subsingleton.elim z _
  rw [himg, Measure.restrict_univ]
  simp [chartVolumeDensity, huniv]

end Riemannian
