import Canon.Lemmas.Links3.Proofs.SingularHomology.EulerChar
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Destabilisation

/-!
# The Euler characteristic of the surface of a link in a thickened surface

The proofs on virtual links choose the Euler characteristic of the surface by a property.  It is
the official Euler characteristic of the surface.
-/

namespace Published3.Links.SurfaceEuler

/-- `Canon.LinkInThickenedSurface.eulerChar` is the Euler characteristic of the surface. -/
theorem eulerChar_eq (L : Canon.LinkInThickenedSurface) :
    L.eulerChar = AlgebraicTopology.eulerChar L.surface.carrier :=
  (ReducedEuler.hasEulerChar_iff.1 L.hasEulerChar_eulerChar).2.2.symm

end Published3.Links.SurfaceEuler
