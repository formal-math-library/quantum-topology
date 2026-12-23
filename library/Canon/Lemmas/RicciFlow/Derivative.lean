/-
The time derivative of the metrics of a Ricci flow.
-/
import Canon.Lemmas.Riemannian.SmoothFamily
import Canon.Riemannian.RicciFlow

/-!
# The time derivative along a Ricci flow

* `Riemannian.IsRicciFlowOn.hasDerivWithinAt_inner`: along a Ricci flow `g_t(v, w)` is
  differentiable in `t`, with derivative `-2 Ric_{g_t}(v, w)`.
* `Riemannian.IsRicciFlowOn.of_hasDerivWithinAt`: a smooth family with that derivative is a flow.
-/

open scoped Manifold ContDiff
open Bundle Set

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} {t : ℝ}

/-- Along a Ricci flow `g_t(v, w)` has the time derivative `-2 Ric_{g_t}(v, w)`. -/
theorem IsRicciFlowOn.hasDerivWithinAt_inner (hg : IsRicciFlowOn g I) (t : ℝ) (ht : t ∈ I)
    (x : M) (v w : TangentSpace (𝓡 n) x) :
    HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) I t := by
  rw [← hg.derivWithin_inner t ht x v w]
  exact (differentiableWithinAt_inner hg.contDiffOn_chartMetric ht x v w).hasDerivWithinAt

/-- A smooth family with time derivative `-2 Ric` on an interval is a Ricci flow. -/
theorem IsRicciFlowOn.of_hasDerivWithinAt (hI : I.OrdConnected) (hn : I.Nontrivial)
    (hs : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => chartMetric (g p.1).inner e p.2) (I ×ˢ e.target))
    (hd : ∀ t ∈ I, ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) I t) :
    IsRicciFlowOn g I :=
  ⟨hI, hn, hs, fun t ht x v w =>
    (hd t ht x v w).derivWithin (uniqueDiffWithinAt_of_ordConnected hI hn ht)⟩

end Riemannian
