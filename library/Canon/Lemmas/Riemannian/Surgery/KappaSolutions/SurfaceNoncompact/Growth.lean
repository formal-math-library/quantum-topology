/-
Noncompact surface kappa solutions of quadratic curvature decay have quadratic area growth.
-/
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatio

/-!
# Area growth of a noncompact surface solution

On a noncompact kappa solution of surfaces with `R(·, 0) ≤ A / d(p, ·)²` the ball of radius `c d`
about a point at distance `d` from `p` is noncollapsed, so balls about `p` have area at least a
multiple of the square of the radius; by Bishop and Gromov all balls of all slices do.

* `Riemannian.KappaSolutions.IsKappaSolution.exists_mul_sq_le_volumeMeasure_ball`: at time `0`.
* `Riemannian.KappaSolutions.IsKappaSolution.mul_sq_le_volumeMeasure_ball_of_zero`: the bound at
  time `0` holds at every earlier time.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

/-- A lower bound `θ r²` for the areas of all balls at time `0` holds at all earlier times. -/
theorem IsKappaSolution.mul_sq_le_volumeMeasure_ball_of_zero {M : Type*} [TopologicalSpace M]
    [T2Space M] [PreconnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M] {κ θ : ℝ}
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)} (h : IsKappaSolution κ g)
    (hθ : ∀ (x : M) (r : ℝ), 0 < r →
      ENNReal.ofReal (θ * r ^ 2) ≤ Riemannian.volumeMeasure (g 0) (Riemannian.ball (g 0) x r))
    {s : ℝ} (hs : s ≤ 0) (x : M) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (θ * r ^ 2) ≤ Riemannian.volumeMeasure (g s) (Riemannian.ball (g s) x r) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g s)
  subst hm
  exact mul_pow_le_volumeMeasure_ball le_rfl h.flow h.isComplete h.bounded h.nonneg hs le_rfl hd
    (hθ x) hr

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- **Quadratic area growth.** A connected noncompact surface solution with `R(·, 0) ≤ A / d²`
has balls of area at least `θ r²` at time `0`, for some `θ > 0`. -/
theorem IsKappaSolution.exists_mul_sq_le_volumeMeasure_ball [PreconnectedSpace M]
    [NoncompactSpace M] (h : IsKappaSolution κ g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 2) x) := ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 2) x y = ENNReal.ofReal (dist x y))
    {p : M} {A : ℝ} (hA : ∀ z, Global.scal (g 0) z * dist p z ^ 2 ≤ A) :
    ∃ θ, 0 < θ ∧ ∀ (x : M) (r : ℝ), 0 < r →
      ENNReal.ofReal (θ * r ^ 2) ≤
        Riemannian.volumeMeasure (g 0) (Riemannian.ball (g 0) x r) := by
  have hR := (h.nonneg 0 le_rfl).scal_nonneg
  have := properSpace_of_isComplete (g 0) (h.isComplete 0 le_rfl) hd
  have hA0 : 0 ≤ A := (mul_nonneg (hR p) (sq_nonneg _)).trans (hA p)
  set c := 1 / (2 * (1 + √A)) with hc'
  have hc : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith [Real.sqrt_nonneg A])
  have hcA : 4 * A * c ^ 2 ≤ 1 := by
    rw [hc', div_pow, ← mul_div_assoc, div_le_one (by positivity)]
    nlinarith [Real.sq_sqrt hA0, Real.sqrt_nonneg A]
  refine ⟨κ * c ^ 2 / 36, div_pos (mul_pos h.kappa_pos (by positivity)) (by norm_num),
    fun q r hr => ?_⟩
  -- a point at a large distance `d` from `p`
  set d := dist p q + r with hd'
  have hd0 : 0 < d := add_pos_of_nonneg_of_pos dist_nonneg hr
  obtain ⟨x, hx⟩ : ∃ x, dist p x = d := by
    obtain ⟨y, hy⟩ : ∃ y, d < dist p y := by
      by_contra! hb
      refine noncompact_univ M ((isCompact_closedBall p d).of_isClosed_subset isClosed_univ
        fun y _ => ?_)
      rw [Metric.mem_closedBall, dist_comm]
      exact hb y
    exact intermediate_value_univ p y (continuous_const.dist continuous_id)
      ⟨by simpa using hd0.le, hy.le⟩
  have hcd : c * d ≤ d / 2 := by nlinarith
  have hvol : ENNReal.ofReal (κ * (c * d) ^ 2) ≤
      Riemannian.volumeMeasure (g 0) (Metric.closedBall q (3 * d)) := by
    refine (h.noncollapsed 0 le_rfl x (c * d) (mul_pos hc hd0) fun y hy => ?_).trans
      (measure_mono ?_)
    · rw [ball_eq_metricBall hd, Metric.mem_ball] at hy
      have hdy : d / 2 ≤ dist p y := by linarith [dist_triangle p y x]
      rw [Global.curvatureNorm_eq_abs_scal, abs_of_nonneg (hR y), ← one_div,
        le_div_iff₀ (by positivity)]
      have h1 : Global.scal (g 0) y * d ^ 2 ≤ 4 * A := by
        nlinarith [hA y, mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hdy 2) (hR y)]
      calc Global.scal (g 0) y * (c * d) ^ 2 = c ^ 2 * (Global.scal (g 0) y * d ^ 2) := by ring
        _ ≤ c ^ 2 * (4 * A) := by gcongr
        _ ≤ 1 := by linarith
    · rw [ball_eq_metricBall hd]
      intro y hy
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_closedBall]
      linarith [dist_triangle y x q, dist_triangle x p q, dist_comm x p, dist_comm y x]
  -- the inequality of Bishop and Gromov from the radius `3 d` down to `r / 2`
  set t := r / 2 / (3 * d)
  have hrd : r ≤ d := le_add_of_nonneg_left dist_nonneg
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hBG := (h.nonneg 0 le_rfl).pow_mul_volumeMeasure_closedBall_le (h.isComplete 0 le_rfl) hd q
    t ht (3 * d)
  rw [show t * (3 * d) = r / 2 from div_mul_cancel₀ _ (by positivity)] at hBG
  rw [ball_eq_metricBall hd]
  refine le_trans ?_ (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr)))
  refine le_trans (le_of_eq ?_) ((mul_le_mul' le_rfl hvol).trans hBG)
  rw [← ENNReal.ofReal_pow ht.1.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [t]
  field_simp
  ring

end Riemannian.KappaSolutions
