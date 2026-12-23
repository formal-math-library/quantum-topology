/-
The DeTurck field of a Ricci–DeTurck flow as a time-dependent vector field on the manifold.
-/
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.RicciFlow.DeTurck.Flow

/-!
# The velocity of the DeTurck diffeomorphisms

For a Ricci–DeTurck flow `h` with background metric `b` the velocity at the time `t` is `-W`,
with `W` the DeTurck field of `h t` and `b`.

* `Riemannian.DeTurck.velocityIn b h e t y`: it in the coordinates of a chart.
* `Riemannian.DeTurck.velocity b h t x`: it as a tangent vector.
* `Riemannian.DeTurck.IsFlowOn.mfderiv_velocity`: the first is the image of the second in every
  chart of the atlas.
* `Riemannian.DeTurck.IsFlowOn.contDiffOn_velocityIn`: it is smooth in time and place, up to the
  initial time.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.DeTurck

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space gamma ginv IsMetricFamilyOn)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The velocity `-W` of the DeTurck diffeomorphisms at the time `t`, in the coordinates of the
chart `e`. -/
noncomputable def velocityIn
    (b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -field (chartMetric (h t).inner e) (chartMetric b.inner e) y

/-- The velocity `-W` of the DeTurck diffeomorphisms at the time `t`, as a tangent vector: its
coordinates in the preferred chart at the point. -/
noncomputable def velocity
    (b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (t : ℝ) (x : M) : TangentSpace (𝓡 n) x :=
  velocityIn b h (chartAt (EuclideanSpace ℝ (Fin n)) x) t
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)

variable {b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T : ℝ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- In every chart of the atlas at a point the image of the velocity is the velocity in that
chart. -/
theorem mfderiv_velocity (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (t : ℝ) {x : M}
    (hx : x ∈ e.source) :
    mfderiv (𝓡 n) (𝓡 n) e x (velocity b h t x) = velocityIn b h e t (e x) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hy : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
  obtain ⟨h0, h1⟩ := transition_chartAt he hx
  have hτ : ContDiffAt ℝ 2 (e ∘ c.symm) (c x) :=
    (contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hf := field_pullback (isMetricOn_chartMetric (h t) hc) (isMetricOn_chartMetric (h t) he)
    (isMetricOn_chartMetric b hc) (isMetricOn_chartMetric b he) hy
    (by rw [h0]; exact e.map_source hx) hτ
    (pullsBackNear_chartMetric (h t) hc he hy (by rw [hl]; exact hx))
    (pullsBackNear_chartMetric b hc he hy (by rw [hl]; exact hx))
  rw [h0] at hf
  simp only [velocityIn]
  rw [← hf, ← map_neg]
  exact (h1 _).symm

namespace IsFlowOn

/-- The metrics of a Ricci–DeTurck flow in a chart of the atlas form a smooth family. -/
theorem isMetricFamilyOn (hh : IsFlowOn b h T) (hT : 0 < T)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    IsMetricFamilyOn (fun t => chartMetric (h t).inner e) (Icc 0 T) e.target where
  ordConnected := ordConnected_Icc
  nontrivial := ⟨0, left_mem_Icc.2 hT.le, T, right_mem_Icc.2 hT.le, hT.ne⟩
  isMetricOn t _ := isMetricOn_chartMetric (h t) he
  contDiffOn := hh.contDiffOn_chartMetric e he

/-- The velocity in a chart of the atlas is smooth in time and place, up to the ends of the
interval of time. -/
theorem contDiffOn_velocityIn (hh : IsFlowOn b h T) (hT : 0 < T)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => velocityIn b h e p.1 p.2)
      (Icc 0 T ×ˢ e.target) := by
  have hG := hh.isMetricFamilyOn hT he
  refine ContDiffOn.neg (contDiffOn_euclidean.2 fun k => ?_)
  simp only [field_apply]
  refine ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => ?_
  exact (hG.contDiffOn_ginv p q).mul ((hG.contDiffOn_gamma k p q).sub
    ((Coord.contDiffOn_gamma (isMetricOn_chartMetric b he) k p q).comp contDiffOn_snd
      fun z hz => hz.2))

end IsFlowOn

end Riemannian.DeTurck
