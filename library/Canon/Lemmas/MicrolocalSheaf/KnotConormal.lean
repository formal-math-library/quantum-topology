/-
The conormal bundle of a knot of Euclidean three-space.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Canon.KnotContact.Conormal

/-!
# The conormal bundle of a knot

The covectors of three-space at the points of a knot that vanish on its tangent lines, as a subset
of the cotangent bundle. It contains the zero covectors at the points of the knot.
-/

open KnotContact
open scoped Manifold

namespace MicrolocalSheaf

/-- The covectors at the points of a knot that vanish on its tangent lines. -/
def knotConormal (K : SpaceKnot) : Set (Manifold.CotangentBundle 𝓘(ℝ, Space) Space) :=
  {q | ∃ t : ℝ, q.proj = K 0 t ∧ (q.2 : Space →L[ℝ] ℝ) (deriv (K 0) t) = 0}

end MicrolocalSheaf
