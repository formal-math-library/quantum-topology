/-
Volumes of small balls of a Riemannian metric.
-/
import Canon.Lemmas.Riemannian.Global.BallVolume
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Small balls are not too small

* `Riemannian.exists_pos_mul_pow_le_volumeMeasure_ball`: at a point of an `n`-manifold the ball of
  small radius `s` has volume at least a positive multiple of `s ^ n`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Bundle Set MeasureTheory Filter

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Near the centre of a chart the Riemannian distance to the centre is at most a multiple of the
Euclidean distance of the coordinates. -/
theorem exists_symm_image_ball_subset_ball (x : M) :
    ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ),
      Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin n)) x x) δ ⊆
        (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧
      ∀ r, 0 < r → r ≤ δ →
        (chartAt (EuclideanSpace ℝ (Fin n)) x).symm ''
            Metric.ball (chartAt (EuclideanSpace ℝ (Fin n)) x x) r ⊆
          Riemannian.ball g x (C * r) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨C, hC, hev⟩ := eventually_riemannianEDist_le_edist_extChartAt (𝓡 n) x
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hev' : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧
      Manifold.riemannianEDist (𝓡 n) x (e.symm z) ≤ C * edist (e x) z := by
    have h1 : e.target ∈ 𝓝 (e x) := e.open_target.mem_nhds (e.map_source hx)
    have h2 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have := (e.continuousAt_symm (e.map_source hx)).tendsto
      rwa [e.left_inv hx] at this
    filter_upwards [h1, h2.eventually hev] with z hz hle
    refine ⟨hz, ?_⟩
    simpa [e.right_inv hz, e] using hle
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hev'
  refine ⟨C, NNReal.coe_pos.2 hC, δ₀ / 2, half_pos hδ₀,
    fun z hz => (hball (Metric.closedBall_subset_ball (half_lt_self hδ₀) hz)).1,
    fun r hr hrδ => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hball (Metric.ball_subset_ball (hrδ.trans (half_le_self hδ₀.le)) hz)
  refine lt_of_le_of_lt hz'.2 ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
  refine ENNReal.mul_lt_mul_right (by exact_mod_cast hC.ne') ENNReal.coe_ne_top ?_
  rw [edist_dist, dist_comm]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).2 (Metric.mem_ball.1 hz)

variable [MeasurableSpace M] [BorelSpace M]

/-- At every point a ball of small radius `s` has volume at least a positive multiple of `s ^ n`. -/
theorem exists_pos_mul_pow_le_volumeMeasure_ball (x : M) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s, 0 < s → s ≤ δ →
      ENNReal.ofReal (c * s ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x s) := by
  obtain ⟨C, hC, δ, hδ, htarget, hsub⟩ := exists_symm_image_ball_subset_ball g x
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hm := isMetricOn_chartMetric g he
  obtain ⟨m, hm0, hmle⟩ := (isCompact_closedBall (e x) δ).exists_forall_le'
    ((Coord.contDiffOn_volDensity hm).continuousOn.mono htarget)
    (a := 0) fun z hz => Coord.volDensity_pos hm (htarget hz)
  set v : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hv : 0 < v := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  refine ⟨m * v / C ^ n, by positivity, C * δ, by positivity, fun s hs hsδ => ?_⟩
  have hr : 0 < s / C := div_pos hs hC
  have hrδ : s / C ≤ δ := (div_le_iff₀' hC).2 hsδ
  have hb : Metric.ball (e x) (s / C) ⊆ e.target :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrδ)).trans htarget
  have himg : e '' (e.symm '' Metric.ball (e x) (s / C)) = Metric.ball (e x) (s / C) :=
    e.toPartialEquiv.image_symm_image_of_subset_target hb
  have hopen : IsOpen (e.symm '' Metric.ball (e x) (s / C)) :=
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hb
  calc ENNReal.ofReal (m * v / C ^ n * s ^ n)
      = ENNReal.ofReal m * volume (Metric.ball (e x) (s / C)) := by
        rw [Measure.addHaar_ball_of_pos volume (e x) hr, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)
            (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm0.le]
        congr 1
        rw [div_pow]
        ring
    _ ≤ ∫⁻ y in Metric.ball (e x) (s / C), chartVolumeDensity g e y := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ENNReal.ofReal_le_ofReal ?_
        exact hmle y ((Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall hrδ)) hy)
    _ = Riemannian.volumeMeasure g (e.symm '' Metric.ball (e x) (s / C)) := by
        rw [volumeMeasure_apply_of_subset_source he hopen.measurableSet
          (image_subset_iff.2 fun y hy => e.map_target (hb hy)), himg]
    _ ≤ Riemannian.volumeMeasure g (Riemannian.ball g x s) := by
        refine measure_mono ((hsub _ hr hrδ).trans_eq ?_)
        rw [mul_div_cancel₀ _ hC.ne']

end Riemannian
