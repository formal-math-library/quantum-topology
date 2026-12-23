/-
The set of the irreducible diagrams on a marked surface.
-/
import Canon.MarkedSurface.Skein

/-!
# The irreducible diagrams on a marked surface

The complexity of a diagram on a marked surface is the pair of the number of its crossings and
the number of its reducible components, the places where one of the reductions (U), (P), (M) of
the skein algebra applies.  A diagram is irreducible when its complexity is `(0, 0)`.  The
classes of the irreducible diagrams span the skein algebra.

## Main definitions

* `MarkedSurface.irreducibleDiagrams M`: the set of the irreducible diagrams on the surface with
  the set `M` of marked points.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The irreducible diagrams on the marked surface `(S, M)`: the diagrams `D` of complexity
`(0, 0)`, that is, without crossings and without reducible components.  A reducible component is
a place where one of the reductions applies: a loop that bounds a disc without marked points
which misses the rest of the diagram (U), a loop that bounds such a disc with exactly one marked
point in its interior (P), or a monogon at a marked point (M).

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
Convention: a diagram is the subset of the surface that its curves cover, so the two numbers of the complexity are not formed: they vanish exactly when the diagram has no crossing and none of the moves (U), (P), (M) applies to it; the empty diagram is irreducible. -/
def irreducibleDiagrams (M : Set S) : Set (Set S) :=
  {K | IsIrreducible M K}

end MarkedSurface
