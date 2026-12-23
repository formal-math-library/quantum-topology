/-
The rotation about the vertices of the surface of a matching sheet.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Quads
import Canon.Lemmas.Links3.Surface.FlagSurface
import Canon.Published3.Surface.FlagTurn

/-!
# The turn around the points of a sheet

The chords of a sheet cut a surface into polygons.  One step around a point of the sheet is the
official rotation about the vertices of this surface.

## Main result

* `Published3.Links.FlagTurn.flagTurn_eq`
-/

namespace Published3.Links.FlagTurn

open LowDimensionalTopology.Matching

/-- **The turn around a point** of a sheet is the rotation about the vertices of the surface that
the three changes of its flags give. -/
theorem flagTurn_eq {n : ℕ} [NeZero n] {R : Rim n} (S : Sheet R) :
    S.flagTurn = (FlagSurface.ofBordered S.isBorderedSurface).turn :=
  rfl

end Published3.Links.FlagTurn
