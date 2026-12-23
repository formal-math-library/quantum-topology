import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece

/-!
# Polar pieces

A piece is polar when each ordinary suture has all filled sutures on both of its sides, as the
parallels of a sphere have the two poles.

## Main definitions

* `Canon.Sutured.IsPolar`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.Sutured

/-- The closure of each side of an ordinary suture on the edge contains all filled sutures. -/
def IsPolar {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (P : Piece N) : Prop :=
  ∀ x ∈ P.sutures \ P.filled,
    ∀ y ∈ P.edge \ (P.filled ∪ connectedComponentIn P.sutures x),
      P.filled ⊆ closure (connectedComponentIn
        (P.edge \ (P.filled ∪ connectedComponentIn P.sutures x)) y)

end Canon.Sutured

end
