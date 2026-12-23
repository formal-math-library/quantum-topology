import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Demotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Stages of a taut piece are taut

## Main results

* `Canon.Sutured.IsStage.isTaut`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Every stage of a taut piece is taut. -/
theorem IsStage.isTaut {P₀ P : Piece N} (hP : IsStage P₀ P) (h₀ : P₀.IsTaut) : P.IsTaut := by
  induction hP with
  | refl => exact h₀
  | child _ _ _ _ _ htaut _ hc _ => exact htaut _ hc
  | demote _ hd ih => exact hd.isTaut ih

end Canon.Sutured

end
