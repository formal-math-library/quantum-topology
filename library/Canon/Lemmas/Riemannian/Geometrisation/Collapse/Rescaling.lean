/-
A collapsing sequence seen at the scale of collapse.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# Rescaling at the scale of collapse

Let `x i` be centres with radii `s i → 0` whose balls have volume at least `w (s i) ^ 3` and with
curvature at least `-(ε i / s i) ^ 2` on the balls of radius `s i / ε i`, `ε i → 0`, in metrics
whose curvature is locally controlled up to levels tending to infinity.  The metrics multiplied by
`(s i)⁻²` have unit balls of volume at least `w`, curvature almost non-negative on larger and
larger balls, and bounded derivatives of curvature on each ball: the input of compactness.

* `Geometrisation.le_volume_real_ball_rescaled`: the volume.
* `Geometrisation.eventually_curvatureMemOn_rescaled`: the curvature.
* `Geometrisation.exists_eventually_derivSq_rescaled_le`: the derivatives.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Geometrisation

open Riemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- The balls of the metric divided by `s²` are those of `g` of `s` times the radius. -/
theorem ball_rescaled {s : ℝ} (hs : 0 < s) (x : M) (a : ℝ) :
    Riemannian.ball (scaleMetric g (s⁻¹ ^ 2)) x a = Riemannian.ball g x (s * a) := by
  rw [← ball_scaleMetric (g := g) (c := s⁻¹ ^ 2) (by positivity) x (s * a),
    Real.sqrt_sq (inv_nonneg.2 hs.le), inv_mul_cancel_left₀ hs.ne']

/-- A lower bound of the curvature of the metric divided by `s²`. -/
theorem curvatureMemOn_rescaled {s a : ℝ} (hs : 0 < s) {S : Set M}
    (h : CurvatureMemOn g S (Ici a)) :
    CurvatureMemOn (scaleMetric g (s⁻¹ ^ 2)) S (Ici (s ^ 2 * a)) := fun y hy e he hye u v huv => by
  have hc : 0 < s⁻¹ ^ 2 := by positivity
  rw [mem_Ici, show chartMetric (scaleMetric g (s⁻¹ ^ 2)).inner e =
      fun z => s⁻¹ ^ 2 • chartMetric g.inner e z from funext (chartMetric_scaleMetric hc e),
    (isMetricOn_chartMetric g he).sectionalCurvature_smul (e.map_source hye) hc,
    inv_pow, inv_inv]
  exact mul_le_mul_of_nonneg_left (h y hy e he hye u v huv) (sq_nonneg s)

variable (g : ℕ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) {s ε : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hε : ∀ i, 0 < ε i)
  (hε0 : Tendsto ε atTop (𝓝 0)) (x : ℕ → M)
  (hcurv : ∀ i, CurvatureMemOn (g i) (Riemannian.ball (g i) (x i) (s i / ε i))
    (Ici (-(ε i / s i) ^ 2)))

include hs hε hε0 hcurv in
/-- At the scale of collapse the curvature is almost non-negative on larger and larger balls. -/
theorem eventually_curvatureMemOn_rescaled (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, CurvatureMemOn (scaleMetric (g i) ((s i)⁻¹ ^ 2))
      (Riemannian.ball (scaleMetric (g i) ((s i)⁻¹ ^ 2)) (x i) A) (Ici (-η)) := by
  filter_upwards [hε0.eventually (ge_mem_nhds (show (0 : ℝ) < min η (min 1 (|A| + 1)⁻¹) from
    lt_min hη (lt_min one_pos (by positivity))))] with i hi
  have h := hε i
  have hA : A ≤ (ε i)⁻¹ := by
    linarith [le_abs_self A, (le_inv_comm₀ h (by positivity)).1
      (hi.trans ((min_le_right _ _).trans (min_le_right _ _)))]
  intro y hy
  rw [ball_rescaled (hs i)] at hy
  refine fun e he hye u v huv => Set.mem_Ici.2 (le_trans ?_ (Set.mem_Ici.1 (curvatureMemOn_rescaled (hs i) (hcurv i) y
    (Riemannian.ball_subset_ball (g i) (x i) ?_ hy) e he hye u v huv)))
  · rw [mul_neg, ← mul_pow, mul_div_cancel₀ _ (hs i).ne', neg_le_neg_iff]
    nlinarith [hi.trans (min_le_left _ _), hi.trans ((min_le_right _ _).trans (min_le_left _ _))]
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hA (hs i).le

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {w : ℝ}
  (hvol : ∀ i, w * s i ^ 3 ≤
    (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) (x i) (s i)))

include hs hvol in
omit [T2Space M] [CompactSpace M] in
/-- At the scale of collapse unit balls have volume bounded below. -/
theorem le_volume_real_ball_rescaled (i : ℕ) :
    w ≤ (Riemannian.volumeMeasure (scaleMetric (g i) ((s i)⁻¹ ^ 2))).real
      (Riemannian.ball (scaleMetric (g i) ((s i)⁻¹ ^ 2)) (x i) 1) := by
  have hsi := hs i
  rw [ball_rescaled hsi, mul_one, volumeMeasure_scaleMetric (by positivity),
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_sq (inv_nonneg.2 hsi.le), inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
  exact hvol i

variable {φ : ℕ → ℕ} {rbar : ℕ → ℝ} {K : ℕ → ℕ → ℝ}

include hs hε hε0 hcurv hvol in
/-- At the scale of collapse each derivative of the curvature is bounded on each ball, as far as
the local control reaches. -/
theorem exists_eventually_derivSq_rescaled_le (hw : 0 < w) (hs0 : Tendsto s atTop (𝓝 0))
    (hφ : Tendsto φ atTop atTop) (hrbar : ∀ j, 0 < rbar j)
    (hctrl : ∀ i, HasLocalControl (g i) (φ i) rbar K) (A : ℝ) (m : ℕ) :
    ∃ C, ∀ᶠ i in atTop, ∀ y ∈ Riemannian.ball (scaleMetric (g i) ((s i)⁻¹ ^ 2)) (x i) A,
      Riemannian.Global.derivSq (scaleMetric (g i) ((s i)⁻¹ ^ 2)) m y ≤ C := by
  set a : ℝ := 4 * (|A| + 1) with hadef
  have ha : 4 ≤ a := by linarith [abs_nonneg A, hadef]
  obtain ⟨j, hj⟩ := exists_nat_gt (a ^ 3 / w)
  refine ⟨K j m * (a ^ (4 + 2 * m))⁻¹, ?_⟩
  filter_upwards [hφ.eventually_ge_atTop j, hφ.eventually_ge_atTop m,
    hε0.eventually (ge_mem_nhds (show (0 : ℝ) < a⁻¹ by positivity)),
    hs0.eventually (ge_mem_nhds (show (0 : ℝ) < rbar j / a from div_pos (hrbar j) (by linarith)))]
    with i hji hmi hεi hsi y hy
  have hsp := hs i
  have := isFiniteMeasure_volumeMeasure (g i)
  have hsub : a * s i ≤ s i / ε i := by
    rw [mul_comm, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((le_inv_comm₀ (hε i) (by positivity)).1 hεi) hsp.le
  have hK : CurvatureMemOn (g i) (Riemannian.ball (g i) (x i) (a * s i))
      (Ici (-((a * s i) ^ 2)⁻¹)) := fun z hz e he hze u v huv => by
    refine Set.mem_Ici.2 (le_trans ?_
      (Set.mem_Ici.1 (hcurv i z (Riemannian.ball_subset_ball (g i) (x i) hsub hz) e he hze u v huv)))
    rw [neg_le_neg_iff, ← inv_pow, mul_inv, ← div_eq_mul_inv]
    exact pow_le_pow_left₀ (div_nonneg (hε i).le hsp.le)
      (div_le_div_of_nonneg_right hεi hsp.le) 2
  have hv : (a * s i) ^ 3 / (j + 1) ≤
      (Riemannian.volumeMeasure (g i)).real (Riemannian.ball (g i) (x i) (a * s i)) := by
    refine le_trans ?_ ((hvol i).trans (measureReal_mono (Riemannian.ball_subset_ball (g i) (x i)
      (le_mul_of_one_le_left hsp.le (by linarith))) ?_))
    · rw [div_le_iff₀ (by positivity), mul_pow]
      rw [div_lt_iff₀ hw] at hj
      nlinarith [pow_pos hsp 3]
    · exact measure_ne_top _ _
  rw [ball_rescaled hsp] at hy
  have h := hctrl i j hji (x i) (a * s i) (by positivity)
    (by rw [le_div_iff₀ (by linarith)] at hsi; linarith) hK hv y
    (Riemannian.ball_subset_ball (g i) (x i) (by nlinarith [le_abs_self A]) hy) m hmi
  rw [Riemannian.Global.derivSq_scaleMetric (g := g i) (by positivity) m y]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [inv_pow, inv_pow, inv_inv, ← pow_mul, mul_pow, mul_inv, show 4 + 2 * m = 2 * (2 + m) by ring]
  field_simp

end Geometrisation
