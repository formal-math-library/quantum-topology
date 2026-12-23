/-
A Ricci flow with curvature bounded near a finite time stays in a bounded family.
-/
import Canon.Lemmas.RicciFlow.Continuation.ChartBound
import Canon.Lemmas.RicciFlow.Continuation.DerivBound

/-!
# A curvature bound near a finite time keeps the flow bounded

* `Riemannian.IsRicciFlowOn.isBoundedFamily_of_frequently`: if the curvature of a Ricci flow on
  `[0, T)` is bounded at times arbitrarily close to `T`, the metrics at the times in `[T/2, T)` are
  a bounded family, which is what a flow needs to continue past `T`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T : ℝ}

/-- If the curvature is bounded at times arbitrarily close to a finite `T`, the metrics at the
times in `[T/2, T)` form a bounded family. -/
theorem IsRicciFlowOn.isBoundedFamily_of_frequently (hg : IsRicciFlowOn g (Ico 0 T)) (hT : 0 < T)
    (hK : ∃ K, ∃ᶠ t in 𝓝[<] T, ∀ x, curvatureNorm (g t) x ≤ K) :
    IsBoundedFamily (g '' Ico (T / 2) T) :=
  hg.isBoundedFamily_image hT fun k => hg.exists_derivSq_le_of_frequently hT hK k

end Riemannian
