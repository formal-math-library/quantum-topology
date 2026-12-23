import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.Casson.Basic
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Homology spheres diffeomorphic to the sphere

The 3-sphere has a reversing symmetry, so an oriented homology sphere diffeomorphic to it is
oriented-homeomorphic to the standard one, whatever its orientation.

## Main results

* `Canon.OrientedHomologySphere.areOrientedHomeomorphic_sphere`
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Canon.OrientedHomologySphere

/-- An oriented homology sphere diffeomorphic to the 3-sphere is oriented-homeomorphic to the
standard one. -/
theorem areOrientedHomeomorphic_sphere {M : OrientedHomologySphere}
    (h : Nonempty (M.carrier ≃ₘ⟮(𝓡 3), (𝓡 3)⟯ SphereThree)) :
    AreOrientedHomeomorphic M.orientation sphere.orientation :=
  h.elim fun f => ClosedOrientedManifold.areOrientedHomeomorphic_sphere_of_diffeomorph
    (M := M.toClosedOrientedManifold) f

end Canon.OrientedHomologySphere

end
