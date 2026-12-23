import Canon.Lemmas.Port.Manifold.Casson.Surgeries
import Canon.Lemmas.Port.Manifold.OrientedHomeomorph
import Canon.Lemmas.Port.Manifold.OrientedHomeomorphTrans
import Canon.Lemmas.Port.Manifold.Sphere.OrientedHomeomorph
import Canon.Lemmas.Port.Notions.Manifold.Casson.Basic
import Canon.Lemmas.Port.Notions.Manifold.Surgery.Presentation

/-!
# Homology spheres diffeomorphic to the sphere

The 3-sphere has a reversing symmetry, so an oriented homology sphere diffeomorphic to it is
oriented-homeomorphic to the standard one, whatever its orientation.

## Main results

* `Port.OrientedHomologySphere.areOrientedHomeomorphic_sphere`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Port.OrientedHomologySphere

/-- An oriented homology sphere diffeomorphic to the 3-sphere is oriented-homeomorphic to the
standard one. -/
theorem areOrientedHomeomorphic_sphere {M : OrientedHomologySphere}
    (h : Nonempty (M.carrier ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ SphereThree)) :
    AreOrientedHomeomorphic M.orientation sphere.orientation :=
  h.elim fun f => ClosedOrientedManifold.areOrientedHomeomorphic_sphere_of_diffeomorph
    (M := M.toClosedOrientedManifold) f

end Port.OrientedHomologySphere

end
