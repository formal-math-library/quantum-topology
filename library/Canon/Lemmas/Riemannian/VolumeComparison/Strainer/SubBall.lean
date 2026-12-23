/-
Fat balls inside balls with a lower bound of curvature and volume.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BallVolumeUpper
import Canon.Lemmas.Riemannian.VolumeComparison.Strainer.Exists
import Canon.Lemmas.Riemannian.VolumeComparison.Strainer.FirstVariation
import Canon.Lemmas.Riemannian.VolumeComparison.Volume
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A sub-ball of universal volume ratio

A ball of radius `r` with sectional curvature at least `-r⁻²` in dimension three whose concentric
ball of radius `r / 64` has volume at least `w r ^ 3` contains a ball of radius `ρ ≥ θ(w) r` of
volume at least `w₀ ρ ^ 3`, where `w₀` does not depend on `w`.  So in arguments by induction on
scales the volume ratio does not deteriorate from one scale to the next.

Route: a ball strained by three pairs.

## Main results

* `Riemannian.exists_fat_subball`: the sub-ball.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

universe u

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Bounds

variable {M : Type u} [MetricSpace M] [ProperSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
  {x y : M} {r s : ℝ}
  (hK : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, ∀ z ∈ e.target,
    e.symm z ∈ Metric.ball x r → ∀ u v, LinearIndependent ℝ ![u, v] →
      -(r ^ 2)⁻¹ ≤ sectionalCurvature (chartMetric g.inner e) z u v)

include hd hK

/-- Balls well inside have at most Euclidean volume, up to a factor. -/
theorem volumeMeasure_closedBall_le_pow_of_sectional_ge (hs : 0 < s) (hsr : s ≤ r / 32)
    (hy : dist y x ≤ r / 32) : Riemannian.volumeMeasure g (Metric.closedBall y s) ≤
      ENNReal.ofReal ((6 * Real.exp 1) ^ 3 * euclideanBallBound 3 * s ^ 3) := by
  have hr : 0 < r := by linarith
  have : SecondCountableTopology M := secondCountable_of_proper
  obtain ⟨σ, hσ, hσ0, hσs⟩ :=
    ((eventually_volumeMeasure_closedBall_le g hd y).and (Ioo_mem_nhdsGT hs)).exists
  have hBG := volumeMeasure_ball_le_of_sectional_ge g hd (p := y) (R := 2 * s)
    (k := (r ^ 2)⁻¹) (by positivity)
    (fun e he z hz hzy u v huv => hK e he z hz (Metric.ball_subset_ball' (by linarith) hzy) u v huv)
    (t := σ / (2 * s)) ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  rw [div_mul_cancel₀ σ (by positivity)] at hBG
  refine (measure_mono (Metric.closedBall_subset_ball (by linarith))).trans (hBG.trans ?_)
  refine (mul_le_mul' le_rfl ((measure_mono Metric.ball_subset_closedBall).trans hσ)).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp (2 * (r ^ 2)⁻¹ * (2 * s) ^ 2) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.2 ?_
    rw [mul_comm 2 (r ^ 2)⁻¹, mul_assoc, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have hb := euclideanBallBound_nonneg 3
  calc (3 * Real.exp (2 * (r ^ 2)⁻¹ * (2 * s) ^ 2) / (σ / (2 * s))) ^ 3 *
        (euclideanBallBound 3 * σ ^ 3)
      ≤ (3 * Real.exp 1 / (σ / (2 * s))) ^ 3 * (euclideanBallBound 3 * σ ^ 3) := by gcongr
    _ = (6 * Real.exp 1) ^ 3 * euclideanBallBound 3 * s ^ 3 := by field_simp; ring

/-- Balls well inside are no thinner than the given one. -/
theorem le_volumeMeasure_closedBall_of_sectional_ge {w : ℝ} (hw : 0 ≤ w) (hs : 0 < s)
    (hsr : s ≤ r / 32) (hy : dist y x ≤ r / 64)
    (hvol : ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure g (Metric.ball x (r / 64))) :
    ENNReal.ofReal (w * s ^ 3) ≤ Riemannian.volumeMeasure g (Metric.closedBall y s) := by
  have hr : 0 < r := by linarith
  have hBG := volumeMeasure_ball_le_of_sectional_ge g hd (p := y) (R := r / 32)
    (k := (r ^ 2)⁻¹) (by positivity)
    (fun e he z hz hzy u v huv => hK e he z hz (Metric.ball_subset_ball' (by linarith) hzy) u v huv)
    (t := s / (r / 32)) ⟨by positivity, (div_le_one (by positivity)).2 hsr⟩
  rw [div_mul_cancel₀ s (by positivity)] at hBG
  set K := 3 * Real.exp (2 * (r ^ 2)⁻¹ * (r / 32) ^ 2) / (s / (r / 32))
  have hK0 : 0 < K := by positivity
  have hKle : K * s ≤ r := by
    have he : Real.exp (2 * (r ^ 2)⁻¹ * (r / 32) ^ 2) ≤ 3 :=
      (Real.exp_le_exp.2 (by field_simp; norm_num)).trans Real.exp_one_lt_three.le
    calc K * s = 3 * Real.exp (2 * (r ^ 2)⁻¹ * (r / 32) ^ 2) * (r / 32) := by
          simp only [K]; field_simp
      _ ≤ 3 * 3 * (r / 32) := by gcongr
      _ ≤ r := by linarith
  have hsub : Metric.ball x (r / 64) ⊆ Metric.ball y (r / 32) :=
    Metric.ball_subset_ball' (by linarith [dist_comm x y])
  have h := (hvol.trans (measure_mono hsub)).trans hBG
  have hne : ENNReal.ofReal (K ^ 3) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hK0 3)).ne'
  refine (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).1 ?_
  rw [← ENNReal.ofReal_pow hK0.le] at h
  refine le_trans ?_ (h.trans (mul_le_mul' le_rfl (measure_mono Metric.ball_subset_closedBall)))
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc K ^ 3 * (w * s ^ 3) = w * (K * s) ^ 3 := by ring
    _ ≤ w * r ^ 3 := by gcongr

end Bounds

/-- **A sub-ball of universal volume ratio.** -/
theorem exists_fat_subball :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w, 0 < w → ∃ θ : ℝ, 0 < θ ∧
      ∀ (M : Type u) [MetricSpace M] [ProperSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
        [BorelSpace M]
        (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x)),
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ (x : M) (r : ℝ), 0 < r →
      (∀ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, ∀ z ∈ e.target,
        e.symm z ∈ Metric.ball x r → ∀ u v, LinearIndependent ℝ ![u, v] →
          -(r ^ 2)⁻¹ ≤ sectionalCurvature (chartMetric g.inner e) z u v) →
      ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure g (Metric.ball x (r / 64)) →
      ∃ x' ρ, θ * r ≤ ρ ∧ dist x x' + ρ ≤ r / 4 ∧
        ENNReal.ofReal (w₀ * ρ ^ 3) ≤ Riemannian.volumeMeasure g (Metric.ball x' ρ) := by
  obtain ⟨a, ha0, ha⟩ := exists_hausdorffMeasure_euclidean_eq_smul_volume (n := 3)
  have ha' : (0 : ℝ) < a := ha0
  refine ⟨1 / (a * 512), by positivity, fun w hw => ?_⟩
  set V := (6 * Real.exp 1) ^ 3 * euclideanBallBound 3 + 1
  have hb := euclideanBallBound_nonneg 3
  obtain ⟨c, hc0, hc⟩ := LocalModels.exists_pos_isStrained.{u} hw (show 0 < V by positivity)
  set f := min (1 / 64) (√c / 12)
  have hf0 : 0 < f := lt_min (by norm_num) (div_pos (Real.sqrt_pos.2 hc0) (by norm_num))
  refine ⟨2 * (c * f), by positivity, fun M _ _ _ _ _ _ g hd x r hr hK hvol => ?_⟩
  have : SecondCountableTopology M := secondCountable_of_proper
  set ρ₀ := f * r with hρ₀
  have hρ₀0 : 0 < ρ₀ := mul_pos hf0 hr
  have hρ₀r : ρ₀ ≤ r / 64 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans_eq (by ring)
  have hH := isAlmostNonnegCurvedOn_closedBall g hd Metric.isOpen_ball
    (inv_nonneg.2 (sq_nonneg r)) hK (p := x) (R := 2 * ρ₀)
    (Metric.closedBall_subset_ball (by linarith))
  have hκ : ∀ y ∈ Metric.closedBall x (2 * ρ₀), ∀ z ∈ Metric.closedBall x (2 * ρ₀),
      9 * (r ^ 2)⁻¹ * (2 * ρ₀) ^ 2 * dist y z ≤ c * ρ₀ := by
    intro y hy z hz
    have hyz : dist y z ≤ 4 * ρ₀ := by
      rw [Metric.mem_closedBall] at hy hz
      linarith [dist_triangle_right y z x]
    have h1 : f ^ 2 ≤ c / 144 := by
      calc f ^ 2 ≤ (√c / 12) ^ 2 := pow_le_pow_left₀ hf0.le (min_le_right _ _) 2
        _ = c / 144 := by rw [div_pow, Real.sq_sqrt hc0.le]; norm_num
    calc 9 * (r ^ 2)⁻¹ * (2 * ρ₀) ^ 2 * dist y z ≤ 9 * (r ^ 2)⁻¹ * (2 * ρ₀) ^ 2 * (4 * ρ₀) :=
          mul_le_mul_of_nonneg_left hyz (by positivity)
      _ = 144 * f ^ 2 * ρ₀ := by rw [hρ₀]; field_simp; ring
      _ ≤ c * ρ₀ := mul_le_mul_of_nonneg_right (by linarith) hρ₀0.le
  have hμ : ∀ y ∈ Metric.closedBall x ρ₀, ∀ s, 0 < s → s ≤ ρ₀ →
      Riemannian.volumeMeasure g (Metric.closedBall y s) ≤ ENNReal.ofReal (V * s ^ 3) ∧
      ENNReal.ofReal (w * s ^ 3) ≤ Riemannian.volumeMeasure g (Metric.closedBall y s) := by
    intro y hy s hs hsρ
    rw [Metric.mem_closedBall] at hy
    refine ⟨(volumeMeasure_closedBall_le_pow_of_sectional_ge g hd hK hs (by linarith)
      (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_),
      le_volumeMeasure_closedBall_of_sectional_ge g hd hK hw.le hs (by linarith) (by linarith) hvol⟩
    gcongr
    linarith
  obtain ⟨m, ρ, p, q, hρl, hρu, hsub, hstr⟩ := hc M (Riemannian.volumeMeasure g) _ _ ρ₀ x hH
    hρ₀0 (Metric.closedBall_subset_closedBall (by linarith)) hκ hμ
  have hρ := hstr.pos
  refine ⟨m, 2 * ρ, ?_, ?_, ?_⟩
  · calc 2 * (c * f) * r = 2 * (c * ρ₀) := by rw [hρ₀]; ring
      _ ≤ 2 * ρ := by linarith
  · have := Metric.mem_closedBall.1 (hsub (Metric.mem_closedBall_self hρ.le))
    rw [dist_comm] at this
    linarith
  · refine le_trans ?_ (measure_mono (Metric.closedBall_subset_ball (by linarith : ρ < 2 * ρ)))
    have hfat := hstr.le_hausdorffMeasure_closedBall hH (by norm_num) le_rfl
    have hμ := hausdorffMeasure_eq_smul_volumeMeasure g (fun y z => by rw [edist_dist, hd]) ha
    rw [Nat.cast_ofNat] at hμ
    rw [hμ, Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal] at hfat
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 ha').ne'
      ENNReal.ofReal_ne_top).1 (le_trans ?_ hfat)
    rw [← ENNReal.ofReal_mul ha'.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))

end Riemannian
