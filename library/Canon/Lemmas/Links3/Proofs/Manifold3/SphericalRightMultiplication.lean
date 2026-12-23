import Canon.Lemmas.Links3.Manifold3.SphericalProjection
import Canon.Lemmas.Manifold3.SphereQuotientIsotopy
import Canon.Published3.Manifold3.SphericalRightMultiplication

/-!
# Right multiplication on a spherical space form

`Manifold3.SphereQuotient.mulRightDiffeomorph` is right multiplication by a unit quaternion on the
orbit space of a finite group of unit quaternions.  It is the official
`Published3.SphericalSpaceForm.mulRight` for the orbit projection.

## Main result

* `Published3.Links.mulRightDiffeomorph_eq_mulRight`: the two diffeomorphisms are equal.
-/

open scoped Manifold Quaternion

namespace Published3.Links

attribute [local instance] Manifold.finrank_real_quaternion_fact

/-- Right multiplication by a unit quaternion on the orbit space of a finite group is right
multiplication on the spherical space form that the orbit projection presents. -/
theorem mulRightDiffeomorph_eq_mulRight (G : Subgroup (Metric.sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (u : Metric.sphere (0 : ℍ[ℝ]) 1) :
    Manifold3.SphereQuotient.mulRightDiffeomorph G u =
      SphericalSpaceForm.mulRight (.mk_orbit G) u := by
  ext y
  obtain ⟨x, rfl⟩ := Manifold3.SphereQuotient.mk_surjective G y
  exact (SphericalSpaceForm.IsProjection.map_surjInv_mul (.mk_orbit G) u x).symm

end Published3.Links
