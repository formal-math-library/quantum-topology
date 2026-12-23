import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SphereValue
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# The class of the three-sphere

A homology sphere that is homeomorphic to the three-sphere has the class of the standard sphere,
whichever of the two orientations it carries: homeomorphic closed three-manifolds are
diffeomorphic and the three-sphere has a reflection.

## Main results

* `Canon.SphereYClass.mk_eq_mk_sphere`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SphereYClass

/-- An oriented homology sphere homeomorphic to the three-sphere, in either orientation, has the
class of the standard sphere. -/
theorem mk_eq_mk_sphere (n : ℕ) {S : OrientedHomologySphere}
    (h : Nonempty (S.carrier ≃ₜ SphereThree)) :
    mk n S = mk n OrientedHomologySphere.sphere := by
  have := S.isIntegralHomologySphere.connectedSpace
  obtain ⟨e⟩ := h
  have : ConnectedSpace SphereThree := e.surjective.connectedSpace e.continuous
  exact mk_eq_mk_of_areOrientedHomeomorphic (OrientedHomologySphere.areOrientedHomeomorphic_sphere
    (nonempty_diffeomorph_of_homeomorph S.orientation OrientedHomologySphere.sphere.orientation e))

end Canon.SphereYClass

end
