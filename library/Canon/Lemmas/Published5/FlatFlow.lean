/-
The Ricci flow of a flat metric.
-/
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Published5.RicciSurgery.ScalarCurvature

/-!
# A flat metric does not change in the Ricci flow

* `Published5.isRicciFlowOn_of_flat`: a flat metric is a Ricci flow.
-/

open scoped Manifold ContDiff
open Riemannian Set

namespace Published5

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : RicciSurgery.RiemannianMetric n M}

/-- A metric of constant curvature zero does not change in the Ricci flow. -/
theorem isRicciFlowOn_of_flat (h : HasConstantCurvature g 0) {a b : ℝ} (hab : a < b) :
    IsRicciFlowOn (fun _ => g) (Icc a b) where
  ordConnected := ordConnected_Icc
  nontrivial := ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩
  contDiffOn_chartMetric e he :=
    (contDiffOn_chartMetric g he).comp contDiff_snd.contDiffOn fun _ hp => hp.2
  derivWithin_inner t _ x v w := by
    simp [h.ricciTensor_eq]

end Published5
