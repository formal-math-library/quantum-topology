/-
Solutions of the Ricci–DeTurck equation on a manifold.
-/
import Canon.Lemmas.RicciFlow.DeTurck.Naturality
import Canon.Lemmas.RicciFlow.Setting

/-!
# The Ricci–DeTurck flow

`Riemannian.DeTurck.IsFlowOn b h T`: the family `h` solves `∂h/∂t = -2 Ric(h) + L_W h` on the
closed interval `[0, T]`, with `W` the DeTurck field of `h` and the fixed metric `b`, read in
every chart of the atlas.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Riemannian.DeTurck

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A solution on `[0, T]` of the Ricci–DeTurck equation with background metric `b`. -/
structure IsFlowOn
    (b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (T : ℝ) : Prop where
  /-- The coefficients are smooth in time and space together, one-sided at both ends. -/
  contDiffOn_chartMetric : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
    ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (h p.1).inner e p.2)
      (Icc 0 T ×ˢ e.target)
  /-- The Ricci–DeTurck equation. -/
  equation : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ t ∈ Icc 0 T, ∀ y ∈ e.target, ∀ u v,
    HasDerivWithinAt (fun s => chartMetric (h s).inner e y u v)
      (operator (chartMetric (h t).inner e) (chartMetric b.inner e) y u v) (Icc 0 T) t

end Riemannian.DeTurck
