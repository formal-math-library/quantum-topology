/-
Riemannian distances and balls of comparable metrics.
-/
import Canon.Riemannian.Ball
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Balls of comparable metrics

* `Riemannian.enorm_tangentSpace_eq`: the norm of a tangent vector for a metric.
* `Riemannian.ball_subset_ball_of_inner_le`: if `g' ≤ c² g`, the `g`-ball of radius `r` lies in
  the `g'`-ball of radius `c r`.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Manifold MeasureTheory

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- The norm of a tangent vector for the metric `g` is `√(g(v, v))`. -/
theorem enorm_tangentSpace_eq {x : M} (v : TangentSpace 𝓘(ℝ, E) x) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ‖v‖ₑ) = ENNReal.ofReal (√(g.inner x v v)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- If `g' ≤ c² g`, the distances of `g'` are at most `c` times those of `g`. -/
theorem riemannianEDist_le_mul_of_inner_le {c : ℝ} (hc : 0 < c)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g'.inner x v v ≤ c ^ 2 * g.inner x v v)
    (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
    riemannianEDist 𝓘(ℝ, E) x y) ≤ ENNReal.ofReal c *
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      riemannianEDist 𝓘(ℝ, E) x y) := by
  simp only [riemannianEDist]
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  refine iInf_mono fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  refine iInf_mono fun _ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [enorm_tangentSpace_eq g', enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (h _ _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- If `g' ≤ c² g`, the `g`-ball of radius `r` lies in the `g'`-ball of radius `c r`. -/
theorem ball_subset_ball_of_inner_le {c : ℝ} (hc : 0 < c)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g'.inner x v v ≤ c ^ 2 * g.inner x v v)
    (x : M) (r : ℝ) : ball g x r ⊆ ball g' x (c * r) := fun y hy => by
  refine (riemannianEDist_le_mul_of_inner_le g g' hc h x y).trans_lt ?_
  rw [ENNReal.ofReal_mul hc.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hy

/-- If `g' = c² g`, the `g'`-ball of radius `c r` is the `g`-ball of radius `r`. -/
theorem ball_eq_ball_of_inner_eq {c : ℝ} (hc : 0 < c)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g'.inner x v v = c ^ 2 * g.inner x v v)
    (x : M) (r : ℝ) : ball g' x (c * r) = ball g x r := by
  refine Set.Subset.antisymm ?_ (ball_subset_ball_of_inner_le g g' hc (fun x v => (h x v).le) x r)
  have := ball_subset_ball_of_inner_le g' g (inv_pos.2 hc)
    (fun x v => by rw [h x v, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')]) x (c * r)
  rwa [inv_mul_cancel_left₀ hc.ne'] at this

end Riemannian
