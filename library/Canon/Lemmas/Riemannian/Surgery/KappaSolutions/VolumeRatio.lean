/-
The volume ratio of a kappa solution at earlier times.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Surgery.DistanceDistortion
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# The volume ratio backwards in time

The metrics of a kappa solution grow backwards in time, so volumes do, while distances grow at
most linearly.  With the inequality of Bishop and Gromov a lower bound for the volume ratios of
one slice passes to every earlier slice.

* `Riemannian.ricciTensor_le_mul_of_derivSq_le`: `Ric ≤ n √B` where `|Rm|² ≤ B`.
* `Riemannian.KappaSolutions.exists_ball_subset_ball_add`:
  `B_t(x, r) ⊆ B_s(x, r + c (t - s))` for `s ≤ t ≤ 0`.
* `Riemannian.KappaSolutions.volumeMeasure_le_of_isCompact`: volumes grow backwards.
* `Riemannian.mul_pow_le_volumeMeasure_ball_of_forall_add`: a lower bound of the asymptotic
  volume ratio is one of every volume ratio.
* `Riemannian.KappaSolutions.mul_pow_le_volumeMeasure_ball`: volume ratios at least `v` on all
  scales at time `t` are so at every earlier time.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- Where `|Rm|² ≤ B` the Ricci tensor is at most `n √B`. -/
theorem ricciTensor_le_mul_of_derivSq_le
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {x : M} {B : ℝ} (hB : Global.derivSq g 0 x ≤ B)
    (v : TangentSpace (𝓡 n) x) : ricciTensor g x v v ≤ n * √B * g.inner x v v := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hy : Global.chartPt x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hm : IsMetricOn (Global.chartG g x) c.target :=
    isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hgx : Global.chartG g x (Global.chartPt x) = g.inner x :=
    LocalModels.chartMetric_chartAt g.inner x
  let w : Coord.Space n := v
  have hC : Coord.compSq (Global.chartG g x) (Coord.ricComp (Global.chartG g x))
      (Global.chartPt x) ≤ (n : ℝ) ^ 2 * B :=
    (Coord.compSq_covIter_ricComp_le hm hy 0).trans (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  have h := (le_abs_self _).trans (Coord.abs_tensorMap_ric_le hm hy hC w)
  have e : Coord.tensorMap n (Coord.ricJetVal (Global.chartG g x) 0 (Global.chartPt x)) w w =
      ricci (Global.chartG g x) (Global.chartPt x) w w := by
    rw [Coord.ricci_eq_sum_ric hm hy, Coord.tensorMap_apply]
    rfl
  rw [e, hgx, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)] at h
  exact h

namespace KappaSolutions

variable [MeasurableSpace M] [BorelSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  (hg : IsRicciFlowOn g (Iic 0))
  (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t))

omit [MeasurableSpace M] [BorelSpace M] in
include hg in
/-- Backwards in time distances grow at most linearly. -/
theorem exists_ball_subset_ball_add [T2Space M] (hn : 2 ≤ n)
    (hcomp : ∀ t ≤ 0, IsComplete (g t))
    (hbdd : ∃ K, ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ (x : M) (r : ℝ), 0 ≤ r →
      ball (g t) x r ⊆ ball (g s) x (r + c * (t - s)) := by
  obtain ⟨K, hK⟩ := hbdd
  set C := (n : ℝ) * √(K ^ 2) / (n - 1)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ C := div_nonneg (by positivity) (by linarith)
  refine ⟨2 * (n - 1) * (C * 1 + 1⁻¹), mul_nonneg (by linarith) (by positivity),
    fun s t hst ht x r hr y hy => ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simpa using hy
  have hI : Icc s t ⊆ Iic 0 := fun u hu => hu.2.trans ht
  have hB : ∀ u ∈ Icc s t, ∀ z, Global.derivSq (g u) 0 z ≤ K ^ 2 := fun u hu z => by
    have h1 := hK u (hI hu) z
    rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at h1
    exact ((Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h1)).1 h1)
  have hd := (hg.mono hI ordConnected_Icc
    ⟨s, left_mem_Icc.2 hst, t, right_mem_Icc.2 hst, hlt.ne⟩).riemannianEDist_le_add
    (by omega) (fun u hu => hcomp u (hI hu)) hB hst (x := x) (y := y) (C := C) (r := 1)
    hC one_pos fun u hu z _ v => by
      refine (ricciTensor_le_mul_of_derivSq_le (g u) (hB u hu z) v).trans_eq ?_
      rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) - 1 ≠ 0)]
  refine hd.trans_lt ?_
  rw [ENNReal.ofReal_add hr (mul_nonneg (mul_nonneg (by linarith) (by positivity))
    (sub_nonneg.2 hst))]
  exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hy

include hg hnn in
/-- Volumes grow backwards in time. -/
theorem volumeMeasure_le_of_isCompact [T2Space M] {s t : ℝ}
    (hst : s ≤ t) (ht : t ≤ 0) {K : Set M} (hK : IsCompact K) :
    Riemannian.volumeMeasure (g t) K ≤ Riemannian.volumeMeasure (g s) K := by
  have := mul_volumeMeasure_le_image (g := g t) (h := g s) (Φ := OpenPartialHomeomorph.refl M)
    contMDiffOn_id zero_le_one (fun x _ v => by
      rw [one_pow, one_mul, Global.comapForm_apply]
      show _ ≤ (g s).inner x (mfderiv (𝓡 n) (𝓡 n) id x v) (mfderiv (𝓡 n) (𝓡 n) id x v)
      rw [mfderiv_id]
      exact inner_le_of_nonneg hg hnn hst ht x v) hK (subset_univ _)
  simpa using this

end KappaSolutions

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- In a complete metric of nonnegative curvature, a lower bound for the volume of balls of large
radius, up to a fixed addition to the radius, is one for the volume ratio of every ball. -/
theorem mul_pow_le_volumeMeasure_ball_of_forall_add
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (hc : IsComplete g)
    (hnn : KappaSolutions.HasNonnegSectionalCurvature g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {x : M} {v e : ℝ} (he : 0 ≤ e)
    (hv : ∀ R : ℝ, 0 < R → ENNReal.ofReal (v * R ^ n) ≤
      Riemannian.volumeMeasure g (Metric.closedBall x (R + e)))
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (v * r ^ n) ≤ Riemannian.volumeMeasure g (ball g x r) := by
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv0 (by positivity))]
    exact zero_le
  have := properSpace_of_isComplete g hc hd
  have hX := hnn.isNonnegCurved hc hd
  -- the bound at radius `r`, up to a factor that tends to one with `R`
  have key : ∀ R, r ≤ R → ENNReal.ofReal (v * r ^ n * (R / (R + e + 1)) ^ n) ≤
      Riemannian.volumeMeasure g (ball g x r) := by
    intro R hR
    have hR0 : 0 < R := hr.trans_le hR
    have h2 := pow_mul_volumeMeasure_ball_le g (fun a b => by rw [edist_dist, hd]) hX x
      (t := r / (R + e + 1)) (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      (R + e + 1)
    rw [div_mul_cancel₀ _ (by positivity : R + e + 1 ≠ 0), ← ENNReal.ofReal_pow (by positivity)]
      at h2
    rw [ball_eq_metricBall hd]
    refine le_trans ?_ h2
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl ((hv R hR0).trans
      (measure_mono (Metric.closedBall_subset_ball (lt_add_one _)))))
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [div_pow]
    field_simp
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (v * r ^ n * (R / (R + e + 1)) ^ n)) atTop
      (𝓝 (ENNReal.ofReal (v * r ^ n))) := by
    have h0 : Tendsto (fun R : ℝ => R / (R + e + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun R : ℝ => 1 - (e + 1) / (R + e + 1)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := e + 1)).div_atTop
          ((tendsto_atTop_add_const_right atTop (e + 1) tendsto_id).congr fun R => by
            simp only [id_eq]; ring : Tendsto (fun R : ℝ => R + e + 1) atTop atTop)
        simpa using this.const_sub 1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [eq_div_iff (by positivity : R + e + 1 ≠ 0), sub_mul,
        div_mul_cancel₀ _ (by positivity : R + e + 1 ≠ 0)]
      ring
    simpa using ENNReal.tendsto_ofReal ((h0.pow n).const_mul (v * r ^ n))
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨r, key⟩)

namespace KappaSolutions

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **A lower bound of the volume ratio passes to earlier times.** If all balls about `x` at time
`t` of an ancient flow of complete metrics of bounded nonnegative curvature have volume ratio at
least `v`, then so do they at every time `s ≤ t`. Here the distance of `M` is that of the earlier
slice. -/
theorem mul_pow_le_volumeMeasure_ball (hn : 2 ≤ n) (hg : IsRicciFlowOn g (Iic 0))
    (hcomp : ∀ t ≤ 0, IsComplete (g t))
    (hbdd : ∃ K, ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K)
    (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t)) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨(g s).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {x : M} {v : ℝ}
    (hv : ∀ r : ℝ, 0 < r → ENNReal.ofReal (v * r ^ n) ≤
      Riemannian.volumeMeasure (g t) (ball (g t) x r))
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (v * r ^ n) ≤ Riemannian.volumeMeasure (g s) (ball (g s) x r) := by
  obtain ⟨c, hc, hball⟩ := exists_ball_subset_ball_add hg hn hcomp hbdd
  have := properSpace_of_isComplete (g s) (hcomp s (hst.trans ht)) hd
  refine mul_pow_le_volumeMeasure_ball_of_forall_add (hcomp s (hst.trans ht))
    (hnn s (hst.trans ht)) hd (mul_nonneg hc (sub_nonneg.2 hst)) (fun R hR => ?_) hr
  refine ((hv R hR).trans (measure_mono fun y hy => ?_)).trans
    (volumeMeasure_le_of_isCompact hg hnn hst ht (isCompact_closedBall x (R + c * (t - s))))
  have := hball s t hst ht x R hR.le hy
  rw [ball_eq_metricBall hd] at this
  exact Metric.ball_subset_closedBall this

end KappaSolutions

end Metric

end Riemannian
