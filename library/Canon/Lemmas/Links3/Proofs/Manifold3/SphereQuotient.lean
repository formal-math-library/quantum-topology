import Canon.Lemmas.Manifold3.SphereCover
import Canon.Published3.Manifold3.SphereQuotient

/-!
# Quotients of the 3-sphere by finite groups of unit quaternions: two versions that agree

The projection of the unit sphere of Euclidean four-space onto the orbit space of a group `G` of
unit quaternions, and the orientation that the orbit space of a finite group inherits, are defined
both in the proofs of the library and as official notions. They are the same.
-/

open scoped Quaternion

namespace Published3.Links.SphereQuotient

variable (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1))

/-- The two versions of the projection of the 3-sphere onto the orbit space `S³/G` agree. -/
theorem sphereCover_eq : Manifold3.sphereCover G = sphereQuotientMap G := rfl

/-- The two versions of the projection of the 3-sphere onto the orbit space `S³/G`, as a continuous
map, agree. -/
theorem sphereCoverMap_eq : Manifold3.sphereCoverMap G = sphereQuotientMap G := rfl

/-- The two versions of the orientation of the orbit space `S³/G` agree: both are the one for which
the projection of the unit quaternions preserves orientation. -/
theorem orientation_eq [Finite G] :
    Manifold3.SphereQuotient.orientation G = sphereQuotientOrientation G :=
  have h := Manifold3.SphereQuotient.existsUnique_preserves_mk G Quaternion.sphereOrientation
  h.unique (Manifold3.SphereQuotient.preserves_mk_orientation G) h.choose_spec.1

end Published3.Links.SphereQuotient
