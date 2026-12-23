/-
Elementary facts on the balls of a Riemannian metric, used around points that are not thin.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBound
import Canon.Lemmas.Riemannian.VolumeComparison.Volume

/-!
# Balls around points that are not thin

The two facts on balls that moving between nearby centres needs.

## Main results

* `Riemannian.ball_subset_ball_add`: the triangle inequality for balls.
* `Riemannian.mem_ball_comm`: being in a ball is symmetric in the two points.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The triangle inequality for balls. -/
theorem ball_subset_ball_add {x y : M} {a b : ℝ} (hy : y ∈ Riemannian.ball g x a) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : Riemannian.ball g y b ⊆ Riemannian.ball g x (a + b) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro z hz
  show Manifold.riemannianEDist 𝓘(ℝ, E) x z < ENNReal.ofReal (a + b)
  rw [ENNReal.ofReal_add ha hb]
  exact Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hy hz)

/-- The distance of balls is symmetric. -/
theorem mem_ball_comm {x y : M} {a : ℝ} :
    y ∈ Riemannian.ball g x a ↔ x ∈ Riemannian.ball g y a := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  show Manifold.riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal a ↔
    Manifold.riemannianEDist 𝓘(ℝ, E) y x < ENNReal.ofReal a
  rw [Manifold.riemannianEDist_comm]

end Riemannian
