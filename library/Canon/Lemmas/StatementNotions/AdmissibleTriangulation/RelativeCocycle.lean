import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# Relative cocycles of a triangulation

A triangulation is admissible if and only if it has no relative cocycles but zero: functions on the
edges that add up on every side and vanish on the boundary.

## Main definitions

* `StatementNotions.IsRelativeCocycle X w`: the integral function `w` on the edges is a relative
  cocycle.
-/

namespace StatementNotions

open QuantumTeichmuller

/-- The integral function `w` on the edges is a **relative cocycle**: it adds up on every side of
every tetrahedron and vanishes on the edges in the boundary. -/
def IsRelativeCocycle (X : OrderedTriangulation) (w : X.Edge → ℤ) : Prop :=
  (∀ (t : X.Tet) (a b c : Fin 4) (hab : a < b) (hbc : b < c),
    w (X.edge t ⟨{a, c}, Finset.card_pair (hab.trans hbc).ne⟩) =
      w (X.edge t ⟨{a, b}, Finset.card_pair hab.ne⟩) +
        w (X.edge t ⟨{b, c}, Finset.card_pair hbc.ne⟩)) ∧
  ∀ e, ¬ X.IsInternalEdge e → w e = 0

end StatementNotions
