import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# A surface with other marked points

The construction of an ideal triangulation first triangulates a surface with more marked points,
the vertices of a decomposition into small pieces, and then removes the superfluous ones.

## Main definitions

* `Canon.MarkedSurface.withMarked`: the same oriented surface with another set of marked points.
-/

namespace Canon.MarkedSurface

/-- The oriented surface of `S` with `V` as its set of marked points. -/
abbrev withMarked (S : MarkedSurface) (V : Finset S.carrier) : MarkedSurface :=
  { S with marked := V }

end Canon.MarkedSurface
