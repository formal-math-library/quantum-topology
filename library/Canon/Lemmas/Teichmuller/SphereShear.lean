/-
The shear coordinates of the complete hyperbolic structure of the sphere with three punctures.
-/
import Canon.Lemmas.Teichmuller.SphereVertex
import Canon.Teichmuller.Shear

/-!
# The shear coordinates of the sphere with three punctures

The sphere with three punctures, glued from two ideal triangles along their three sides, is the
quotient of the upper half-plane by the level two group.  Its two faces lift to the two tiles of
the fundamental quadrilateral, the ideal triangles with vertices `0, 1, ∞` and `-1, 0, ∞`, and
to their images under the matrices of the group.  Two lifted faces that meet along a lifted edge
are in the relative position of the ideal triangles with vertices `-1, 0, ∞` and `0, 1, ∞`
(`Teichmuller.developedFaces_sphereProj`): the complete structure has the shear coordinate `1`
along each of the three edges.

## Main statements

* `Teichmuller.isShearCoordinates_sphereProj`: the shear coordinates are `1`, `1`, `1`.
-/

open UpperHalfPlane

namespace Teichmuller

open Hyperbolic.Pleated Surface

/-- **The sphere with three punctures.**  The complete hyperbolic structure of the sphere with
three punctures glued from two ideal triangles, seen on the upper half-plane, its universal
covering space, with the identity as developing map, has the shear coordinate `1` along each of
the three edges. -/
theorem isShearCoordinates_sphereProj :
    IsShearCoordinates sphereTriangulation (sphereProj : ℍ → IdealRealization sphereSide)
      (id : ℍ → ℍ) (fun _ => 1) :=
  ⟨⟨inferInstance, isDevelopment_sphereProj.1, surjective_sphereProj⟩,
    ⟨isDevelopment_sphereProj.2.1, isDevelopment_sphereProj.2.2.1⟩, fun _ => one_pos,
    fun _ _ => rfl, developedFaces_sphereProj⟩

end Teichmuller
