import Canon.QuantumTeichmuller.OrderedTriangulation

/-!
# Rigid triangulations

A function on the edges of a triangulation that is additive on its faces is a closed cochain.  The
triangulation is rigid if only zero is such a function with values zero on the boundary.
-/

open Finset

namespace QuantumTeichmuller.OrderedTriangulation

/-- No integers but zero on the edges, zero on those that are not internal, are additive on the
faces: the value of `ik` is the sum of those of `ij` and `jk` for `i < j < k`. -/
def IsRigid (X : OrderedTriangulation) : Prop :=
  ∀ g : X.Edge → ℤ, (∀ e, ¬ X.IsInternalEdge e → g e = 0) →
    (∀ t (i j k : Fin 4) (hij : i < j) (hjk : j < k),
      g (X.edge t ⟨{i, j}, card_pair hij.ne⟩) + g (X.edge t ⟨{j, k}, card_pair hjk.ne⟩) =
        g (X.edge t ⟨{i, k}, card_pair (hij.trans hjk).ne⟩)) → g = 0

end QuantumTeichmuller.OrderedTriangulation
