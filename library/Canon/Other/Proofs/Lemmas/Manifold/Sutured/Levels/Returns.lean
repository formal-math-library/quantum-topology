import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece

/-!
# Returns of a level of a piece

A return of a level of a piece is a disc in the edge with one half of its rim in the level and
the other half, and nothing else of it, on the filled sutures. It does not see the ordinary
sutures.

## Main definitions

* `Canon.Sutured.Piece.IsReturn`
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A return of the level: a disc in the edge whose upper rim is in the level and whose lower rim,
and nothing else of it, is on the filled sutures. -/
structure IsReturn (P : Piece N) (z : N → ℝ) (r : ℝ) (g : ℂ → N) : Prop
    extends IsBigon (P.edge ∩ z ⁻¹' {r}) P.filled g where
  mapsTo_edge : MapsTo g (closedBall 0 1) P.edge
  mem_filled : ∀ w ∈ closedBall (0 : ℂ) 1, g w ∈ P.filled → ‖w‖ = 1 ∧ w.im ≤ 0

end Canon.Sutured.Piece

end
