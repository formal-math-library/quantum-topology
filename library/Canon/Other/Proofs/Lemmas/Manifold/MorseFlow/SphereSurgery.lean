import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.RegluingReduction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Sphere

/-!
# Every closed connected three-manifold is surgery on the sphere

Up to a homeomorphism which is a diffeomorphism away from finitely many points, every closed
connected oriented three-manifold is obtained from the sphere by surgery along tubes.

## Main results

* `Canon.exists_isSurgeryEquivalent_orientedSphereThree`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- Every closed connected oriented three-manifold is homeomorphic, off finitely many points
diffeomorphically, to a surgery on the sphere. -/
theorem exists_isSurgeryEquivalent_orientedSphereThree (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] :
    ∃ N, IsSurgeryEquivalent orientedSphereThree N ∧ IsHomeomorphicOffPoints M N := by
  obtain ⟨H⟩ := exists_heegaardFlow M
  obtain ⟨m⟩ := H.nonempty_middleSurface
  obtain ⟨S, hS⟩ := exists_heegaardFlow_sphere (H.zeros 1).card
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨s⟩ := S.nonempty_middleSurface
  obtain ⟨e⟩ := HeegaardFlow.nonempty_lowEquiv_of_card_eq (H₁ := S) (H₂ := H) (by
    simp only [LinearZeroFlow.genus, S.card_zeros_zero] at hS
    omega)
  have := m.connectedSpace
  have := s.connectedSpace
  have good : IsSurgeryGood m.double :=
    ((s.isSurgeryGood_double_iff fun _ _ _ hx hy =>
      exists_isTwistGenerated_image_eq s.surface.orientation hx hy).1
      isSurgeryGood_orientedSphereThree).of_isHomeomorphicOffPoints
      (s.isHomeomorphicOffPoints_double_double m e)
  exact (m.isSurgeryGood_double_iff fun _ _ _ hx hy =>
    exists_isTwistGenerated_image_eq m.surface.orientation hx hy).2 good M
    (IsSurgeryEquivalent.refl M)

end Canon
