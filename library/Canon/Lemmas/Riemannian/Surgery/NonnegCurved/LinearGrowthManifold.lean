/-
Balls in complete manifolds of non-negative curvature whose volume grows at most linearly.
-/
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.LinearGrowth

/-!
# Linear volume growth under non-negative curvature

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.volumeMeasure_ball_le_of_linear_growth`:
  on an unbounded complete manifold of non-negative sectional curvature, volume growth at most
  `a L + W` about a point bounds the ball of radius `r` there by `4 n a r`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.KappaSolutions

variable {n : ℕ} {M : Type*} [T : TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [PreconnectedSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Linear volume growth bounds the small balls** under non-negative curvature. -/
theorem HasNonnegSectionalCurvature.volumeMeasure_ball_le_of_linear_growth
    (hK : HasNonnegSectionalCurvature g) (hg : IsComplete g) {y : M} {a W r : ℝ}
    (hunb : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ ℓ : ℝ, ∃ x, ENNReal.ofReal ℓ ≤ Manifold.riemannianEDist (𝓡 n) y x)
    (ha : 0 ≤ a) (hW : 0 ≤ W)
    (hlin : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ L : ℝ, 0 ≤ L → Riemannian.volumeMeasure g
        {z | Manifold.riemannianEDist (𝓡 n) y z ≤ ENNReal.ofReal L} ≤ ENNReal.ofReal (a * L + W))
    (hr : 0 < r) :
    Riemannian.volumeMeasure g (Riemannian.ball g y r) ≤ ENNReal.ofReal (4 * n * a * r) := by
  obtain ⟨m, hm, hd⟩ := exists_metricSpace g
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hd' : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y) := hd
  rw [ball_eq_metricBall hd']
  refine measure_ball_le_of_linear_growth
    (fun o => hK.pow_mul_volumeMeasure_closedBall_le hg hd' o) (fun ℓ => ?_) ha hW
    (fun L hL => ?_) hr
  · obtain ⟨x, hx⟩ := hunb ℓ
    rw [hd', ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hx
    exact ⟨x, hx⟩
  · refine (measure_mono fun z hz => ?_).trans (hlin L hL)
    rw [mem_ofPred_eq, hd', dist_comm]
    exact ENNReal.ofReal_le_ofReal hz

end Riemannian.KappaSolutions
