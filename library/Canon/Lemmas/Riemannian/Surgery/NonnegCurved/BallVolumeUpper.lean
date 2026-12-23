/-
The Euclidean upper bound for the volume of balls in nonnegative curvature.
-/
import Canon.Lemmas.Riemannian.AlmostIsometricChart
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.HausdorffVolume

/-!
# The volume of balls is at most Euclidean, up to a constant

* `Riemannian.eventually_volumeMeasure_closedBall_le`: small balls of any metric have volume at
  most `euclideanBallBound n * r ^ n`.
* `Riemannian.volumeMeasure_closedBall_le_of_isNonnegCurved`: so have all balls in non-negative
  curvature, by the inequality of Bishop and Gromov.
-/

open Bundle Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

/-- Twice the Lebesgue measure of the ball of radius two of `ℝⁿ`. -/
def euclideanBallBound (n : ℕ) : ℝ :=
  2 * 2 ^ n * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The bound is nonnegative. -/
theorem euclideanBallBound_nonneg (n : ℕ) : 0 ≤ euclideanBallBound n :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **Small balls are nearly Euclidean**, so have volume at most a fixed multiple of `rⁿ`. -/
theorem eventually_volumeMeasure_closedBall_le
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y)) (y : M) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Riemannian.volumeMeasure g (Metric.closedBall y r) ≤
      ENNReal.ofReal (euclideanBallBound n * r ^ n) := by
  obtain ⟨e, he, L, U, hU, hyU, hUe, hdist, hdens⟩ :=
    exists_almostIsometric_chart g y (τ := 2) one_lt_two
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hU y hyU
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr, hrr⟩
  set B := Metric.closedBall y r
  have hBU : B ⊆ U := (Metric.closedBall_subset_ball hrr).trans hball
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set D := ENNReal.ofReal
    |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|
  have heB : MeasurableSet (e '' B) := by
    rw [e.image_eq_target_inter_inv_preimage (hBU.trans hUe), inter_comm]
    exact measurableSet_symm_preimage_inter_target hB e
  have h1 : Riemannian.volumeMeasure g B ≤ 2 * (D * volume (e '' B)) := by
    rw [volumeMeasure_apply_of_subset_source (g := g) he hB (hBU.trans hUe), ← mul_assoc,
      ← setLIntegral_const]
    refine setLIntegral_mono' heB ?_
    rintro _ ⟨p, hp, rfl⟩
    exact_mod_cast (hdens p (hBU hp)).1
  have h2 : L '' (e '' B) ⊆ Metric.closedBall (L (e y)) (2 * r) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have := (hdist p (hBU hp) y hyU).2
    rw [hd, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    rw [Metric.mem_closedBall] at hp ⊢
    push_cast at this
    linarith
  refine (h1.trans (mul_le_mul' le_rfl ?_)).trans_eq (b := 2 * (ENNReal.ofReal ((2 * r) ^ n) *
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) ?_
  · have himg : volume (L '' (e '' B)) = D * volume (e '' B) := by
      rw [Measure.addHaar_image_continuousLinearEquiv]
      rfl
    rw [← himg]
    refine (measure_mono h2).trans_eq ?_
    rw [Measure.addHaar_closedBall _ _ (by linarith), Measure.addHaar_closedBall _ _ zero_le_one,
      finrank_euclideanSpace_fin]
    simp
  rw [euclideanBallBound, show 2 * 2 ^ n *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * r ^ n =
      2 * ((2 * r) ^ n * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) by
    ring, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_ne_top, ENNReal.ofReal_ofNat]

/-- **All balls have at most Euclidean volume** in non-negative curvature. -/
theorem volumeMeasure_closedBall_le_of_isNonnegCurved [SecondCountableTopology M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hX : LocalModels.IsNonnegCurved M) (y : M) {r : ℝ} (hr : 0 < r) :
    Riemannian.volumeMeasure g (Metric.closedBall y r) ≤
      ENNReal.ofReal (euclideanBallBound n * r ^ n) := by
  obtain ⟨s, hs, hs0, hsr⟩ :=
    ((eventually_volumeMeasure_closedBall_le g hd y).and (Ioo_mem_nhdsGT hr)).exists
  have ht : 0 < s / r := div_pos hs0 hr
  have h := pow_mul_volumeMeasure_closedBall_le g (fun a b => by rw [edist_dist, hd]) hX y
    (t := s / r) ht ((div_le_one hr).2 hsr.le) r
  rw [div_mul_cancel₀ _ hr.ne', ← ENNReal.ofReal_pow ht.le] at h
  have hne : ENNReal.ofReal ((s / r) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos ht n)).ne'
  refine (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine (h.trans hs).trans_eq (congrArg ENNReal.ofReal ?_)
  rw [div_pow]
  field_simp

end Riemannian
