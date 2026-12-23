import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# The edge of a stage is connected

In a simply connected manifold every stage of a piece with connected edge has connected edge.

## Main results

* `Canon.Sutured.IsStage.isConnected_edge`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SimplyConnectedSpace N]

/-- In a simply connected manifold every stage of a piece with connected edge has one. -/
theorem IsStage.isConnected_edge {P₀ P : Piece N} (h : IsStage P₀ P)
    (h₀ : IsConnected P₀.edge) : IsConnected P.edge := by
  induction h with
  | refl => exact h₀
  | child _ hφ hm _ _ _ _ hc ih => exact hc.isConnected_edge hφ hm ih
  | demote _ hd ih =>
    unfold Piece.edge at ih ⊢
    rwa [hd.1]

end Canon.Sutured

end
