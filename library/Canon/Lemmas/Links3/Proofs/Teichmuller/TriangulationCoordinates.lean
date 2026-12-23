import Canon.Lemmas.Skein.RogerYang.Poisson.Laurent
import Canon.Teichmuller.LambdaLength

/-!
# The lambda lengths of a triangulation

`Skein.RogerYang.lambdaCoord` lists the lengths of the edges of an ideal triangulation at a point of
decorated Teichmüller space, as complex numbers.  They are the official Penner coordinates; the
official lambda lengths are larger by the factor `√2`.

## Main results

* `Published3.Links.TriangulationCoordinates.lambdaLength_edgeSet`: the lambda lengths.
* `Published3.Links.TriangulationCoordinates.lambdaCoord_eq`: the Penner coordinates.
-/

open Teichmuller

namespace Published3.Links.TriangulationCoordinates

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F E : Type*} (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι) (e : E)

/-- The coordinate of an edge is its Penner coordinate. -/
theorem lambdaCoord_eq :
    Skein.RogerYang.lambdaCoord T x e = (x.pennerCoordinate (T.edgeSet e) : ℂ) :=
  rfl

/-- **Lambda lengths**: the lambda length of an edge is `√2` times its coordinate. -/
theorem lambdaLength_edgeSet :
    (x.lambdaLength (T.edgeSet e) : ℂ) = (√2 : ℝ) * Skein.RogerYang.lambdaCoord T x e :=
  Complex.ofReal_mul _ _

end Published3.Links.TriangulationCoordinates
