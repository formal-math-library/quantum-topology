import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined
import Canon.Other.Proofs.Lemmas.QuantumInvariant.WRTEmptyDiagram

/-!
# The unified invariant of the 3-sphere

The empty link presents the sphere and every invariant `τ_ζ` of it is `1`, so the sphere has no
unified invariant but `1`.

## Main results

* `Canon.OrientedHomologySphere.isWRTInvariant_sphere`
* `Canon.OrientedHomologySphere.eq_one_of_interpolates_sphere`
-/

noncomputable section

namespace Canon.OrientedHomologySphere

/-- The sphere has the value `1` of `τ_ζ` at every root. -/
theorem isWRTInvariant_sphere {r : ℕ} {z : ℂˣ} (hr : 1 ≤ r)
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    sphere.toClosedOrientedManifold.IsWRTInvariant r z 1 := by
  have hD := KnotExample.circles_isProjectionOf_unlink 0
  refine ⟨⟨hr, hz⟩, (Link.unlink 0).blackboard hD.1.immersed,
    ⟨sphere.toClosedOrientedManifold,
    SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero rfl,
    AreOrientedHomeomorphic.refl _⟩, ?_⟩
  split_ifs with h
  · rfl
  · exact ⟨_, ⟨_, hD, SpatialFramedLink.isIsotopic_refl _⟩,
      (LinkDiagram.wrtValue_circles_zero r z).symm⟩

/-- An element of the Habiro ring with the invariants of the sphere as its values is `1`. -/
theorem eq_one_of_interpolates_sphere {J : HabiroRing ℤ}
    (hJ : ClosedOrientedManifold.InterpolatesAtRootsOfUnity J
      sphere.toClosedOrientedManifold.IsWRTInvariant) : J = 1 := by
  refine HabiroRing.eq_of_eval_eq fun ζ hζ => ?_
  obtain ⟨ζ₄, h, rfl⟩ := exists_primitiveRoot_pow_four_eq hζ
  rw [map_one]
  exact ((hJ _ hζ.orderOf_pos ζ₄ h 1).1 (isWRTInvariant_sphere hζ.orderOf_pos h)).symm

end Canon.OrientedHomologySphere

end
