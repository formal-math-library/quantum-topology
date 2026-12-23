import Canon.Lemmas.Links3.Surface.FlagSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses

/-!
# The surface of a curve pattern

A pattern of points and arcs in a patterned cell complex stands for a surface, whose flags are the
points seen from the regions.  Its Euler characteristic is the official one of the surface with
these flags.

## Main results

* `Published3.Links.PatternSurface.surface`: the surface given by the flags of a pattern.
* `Published3.Links.PatternSurface.eulerChar_surface`: its Euler characteristic.
-/

namespace Published3.Links.PatternSurface

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

variable {C : PatternedComplex} (P : C.Pattern)

/-- The surface of a pattern: the arc at a point leads to the other end of a side, the flip to the
other side at a corner and the gluing to the next polygon. -/
def surface : Published3.FlagSurface (Point P.count) :=
  .ofBordered P.isBorderedSurface

/-- **The Euler characteristic** of a pattern is that of its surface. -/
theorem eulerChar_surface : P.eulerChar = Published3.FlagSurface.eulerChar (surface P) :=
  (Published3.FlagSurface.eulerChar_eq (surface P)).symm

end Published3.Links.PatternSurface
