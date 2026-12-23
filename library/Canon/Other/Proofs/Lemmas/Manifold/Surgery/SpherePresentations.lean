import Canon.Other.Proofs.KnotPolynomial.KauffmanSkeinModule
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Hard

/-!
# Presentations of the sphere

A framed link with surgery the sphere is Kirby equivalent to the empty link.

## Main results

* `Canon.SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent_flatUnlink_zero`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

/-- A presentation of the sphere is Kirby equivalent to the empty link. -/
theorem IsSurgeryPresentation.isKirbyEquivalent_flatUnlink_zero {T : SpatialFramedLink}
    (hT : T.IsSurgeryPresentation (ManifoldOrientation.sphere 3)) :
    T.IsKirbyEquivalent (flatUnlink 0) :=
  have h₀ : (flatUnlink 0).IsSurgeryPresentation orientedSphereThree.orientation :=
    isSurgeryPresentation_of_numComponents_eq_zero rfl
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  IsSurgeryPresentation.isKirbyEquivalent (M := orientedSphereThree) (M' := orientedSphereThree)
    hT h₀ (Diffeomorph.refl _ _ _) (isOrientationPreserving_id _)

end Canon.SpatialFramedLink

end
