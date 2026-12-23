/-
The earlier metrics on a neck.
-/
import Canon.Lemmas.Published5.ShrinkingCylinder
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Published5.RicciSurgery.Neck

/-!
# The past of a neck

* `Published5.isMetricOn_shrinkingCylinder_target`: the shrinking cylinder is a metric on a neck.
* `Published5.chartMetric_eq_of_eqOn_symm`: coordinates that agree show the same metric.
* `Published5.isCloseOn_of_eqOn_right`: closeness depends on the metrics on the given set alone.
-/

open scoped Manifold ContDiff
open Riemannian Riemannian.Coord
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published5

open RicciSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The shrinking cylinder is a metric on the coordinates of a neck. -/
theorem isMetricOn_shrinkingCylinder_target [IsManifold (𝓡 3) ∞ M] {ε s : ℝ}
    {g : RiemannianMetric 3 M} {x : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (h : IsNeck ε g x e) (hs : s ≤ 0) : IsMetricOn (shrinkingCylinder s) e.target := by
  have hm := isMetricOn_shrinkingCylinder hs
  have h0 : e.target ⊆ {0}ᶜ := by
    rintro _ hy rfl
    rw [h.target_eq] at hy
    exact hy.2 (Metric.mem_closedBall_self (inv_pos.2 (Real.exp_pos _)).le)
  exact ⟨e.open_target, hm.contDiffOn.mono h0, hm.symm, fun y hy => hm.pos y (h0 hy)⟩

/-- Coordinates whose inverses agree on an open set show the same metric there. -/
theorem chartMetric_eq_of_eqOn_symm
    {G : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ}
    {e f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (h : Set.EqOn f.symm e.symm U) :
    Set.EqOn (chartMetric G f) (chartMetric G e) U := fun y hy => by
  let A (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e.symm y
  let B (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := G x
  have h1 : A f = A e := (h.eventuallyEq_of_mem (hU.mem_nhds hy)).mfderiv_eq
  show (B (f.symm y)).bilinearComp (A f) (A f) = (B (e.symm y)).bilinearComp (A e) (A e)
  rw [h1, h hy]

/-- Whether a metric is close to another one on a set depends only on its values there. -/
theorem isCloseOn_of_eqOn_right {n : ℕ} {ε : ℝ} {U : Set (Space n)}
    {g h h' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} (hg : IsMetricOn g U)
    (hh : Set.EqOn h h' U) (hgh : IsCloseOn ε g h U) : IsCloseOn ε g h' U := by
  obtain ⟨h0, c, hc, hgh⟩ := hgh
  refine ⟨h0, c, hc, fun y hy => (Finset.sum_congr rfl fun k _ => compSq_congr
    (covIter_congr hg (fun z hz a => ?_) k y hy)).trans_le (hgh y hy)⟩
  simp [gram, hh hz]

end Published5
