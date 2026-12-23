/-
Coordinates in which a metric is that of the round cylinder.
-/
import Canon.Lemmas.Published5.CloseMetrics
import Canon.Lemmas.Published5.RadialMetric
import Canon.Lemmas.Published5.ScalarCurvature
import Canon.Published5.RicciSurgery.Neck

/-!
# Exact necks

* `Published5.isNeck_iff_of_eq_smul_cylinder`: coordinates in which a metric is a multiple of the
  round cylinder are a neck.
-/

open scoped Manifold ContDiff
open Metric Riemannian
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ε c : ℝ} {g : RiemannianMetric 3 M} {x : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- Where the metric is `c` times the cylinder in some coordinates, its scalar curvature is
`1 / c`. -/
theorem scalarCurvature_of_eq_smul_cylinder (hc : 0 < c)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h0 : ∀ y ∈ e.target, y ≠ 0)
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = c • cylinder y) (hx : x ∈ e.source) :
    scalarCurvature g x = c⁻¹ := by
  have h0' : ∀ y ∈ e.target, 0 < ‖y‖ ^ 2 := fun y hy => pow_pos (norm_pos_iff.2 (h0 y hy)) 2
  have hm : IsMetricOn (radialMetric fun q => c * 2 / q) e.target :=
    isMetricOn_radialMetric e.open_target
      (fun y hy => contDiffAt_const.div contDiffAt_id (h0' y hy).ne')
      fun y hy => div_pos (mul_pos hc two_pos) (h0' y hy)
  refine (sum_inv_gram_mul_ricciTensor g x).trans ((scal_eq_of_chartMetric_eq g he hx hm
    (e.map_source hx) fun y hy => (h y hy).trans ?_).trans
      ((scal_radialMetric_div (mul_pos hc two_pos) (h0 _ (e.map_source hx))).trans ?_))
  · rw [cylinder, smul_smul, ← mul_div_assoc]
    rfl
  · field_simp

/-- Coordinates in which the metric is a multiple of the cylinder are a neck, and its centres are
the points of the middle sphere. -/
theorem isNeck_iff_of_eq_smul_cylinder (hε : 0 < ε) (hc : 0 < c)
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (ht : e.target = ball 0 (neckRadius ε) \ closedBall 0 (neckRadius ε)⁻¹)
    (h : ∀ y ∈ e.target, chartMetric g.inner e y = c • cylinder y) :
    IsNeck ε g x e ↔ x ∈ e.source ∧ ‖e x‖ = 1 := by
  refine ⟨fun h => ⟨h.mem_source, h.norm_eq_one⟩, fun ⟨hx, h1⟩ => ?_⟩
  have hR := scalarCurvature_of_eq_smul_cylinder hc he (fun y hy h0 => by
    rw [ht, h0] at hy
    exact hy.2 (mem_closedBall_self (inv_pos.2 (Real.exp_pos _)).le)) h hx
  refine ⟨he, ht, hx, h1, hR ▸ inv_pos.2 hc, isCloseOn_of_eqOn hε e.open_target fun y hy => ?_⟩
  rw [hR, h y hy, inv_smul_smul₀ hc.ne']

end Published5
