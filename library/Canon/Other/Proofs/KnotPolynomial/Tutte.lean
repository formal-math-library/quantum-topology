import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card

/-!
# The Tutte polynomial of a finite multigraph

Multigraphs are Mathlib's `Graph`s, which may have loops and parallel edges. Connectedness is read
in the underlying simple graph, `Graph.toSimpleGraph`. The Tutte polynomial is given by its
expansion over spanning subgraphs in terms of rank and nullity.
-/

noncomputable section

open scoped Graph

namespace Canon.Multigraph

variable {α β : Type*} (G : Graph α β)

/-- The number of connected components, isolated vertices included.

-/
def numComponents : ℕ := Nat.card G.toSimpleGraph.ConnectedComponent

/-- The rank of a set of edges: the number of vertices less the number of components of the
spanning subgraph that the set induces.

-/
def rank (A : Set β) : ℕ := Nat.card V(G) - numComponents (G.restrict A)

/-- The nullity of a set of edges: its size less its rank.

-/
def nullity (A : Set β) : ℕ := (E(G) ∩ A).ncard - rank G A

/-- A bridge, also called a cut-edge or isthmus: an edge whose two ends lie in different
components once it is deleted.
-/
def IsBridge (e : β) : Prop :=
  ∃ x y : V(G), G.IsLink e x y ∧ ¬ (G.restrict {e}ᶜ).toSimpleGraph.Reachable x y

/-- The Tutte polynomial of a finite multigraph: the sum, over all sets `A` of edges, of
`(x - 1) ^ (r(E) - r(A)) * (y - 1) ^ n(A)`, with `x = X 0` and `y = X 1`.

-/
def tuttePolynomial [Finite V(G)] [Finite E(G)] : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ (Set.toFinite E(G)).toFinset.powerset,
    (MvPolynomial.X 0 - 1) ^ (rank G E(G) - rank G (A : Set β)) *
      (MvPolynomial.X 1 - 1) ^ nullity G (A : Set β)

end Canon.Multigraph
