import Mathlib.Logic.Equiv.Sum

/-!
# Trivalent graphs with named legs

A trivalent graph with cyclically ordered vertices and legs named by a type, given by the pairing
of the ends of its edges. It is the form of a Jacobi diagram without skeleton that gluing along
legs needs.
-/

namespace Canon.FiniteType

/-- The ends of edges at trivalent vertices `V` and legs `L`: three at each vertex, one at each
leg. -/
abbrev LeggedPort (V L : Type) : Type := (V × Fin 3) ⊕ L

/-- A uni-trivalent graph on trivalent vertices `V` whose univalent vertices are the points of `L`:
its edges pair the ends, and the cyclic order at a vertex is `0, 1, 2`. Loops, multiple edges and
edges between two legs are allowed; circles without vertices do not occur.


-/
@[ext]
structure LeggedGraph (V L : Type) where
  /-- The other end of the edge at an end. -/
  mate : Equiv.Perm (LeggedPort V L)
  mate_mate : ∀ p, mate (mate p) = p
  mate_ne : ∀ p, mate p ≠ p

end Canon.FiniteType
