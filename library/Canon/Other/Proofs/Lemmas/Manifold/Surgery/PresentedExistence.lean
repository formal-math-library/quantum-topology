import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Every connected manifold is presented by a framed link

The Lickorish–Wallace theorem, read as a presentation.

## Main results

* `Canon.ClosedOrientedManifold.exists_isPresentedBy`
-/

noncomputable section

namespace Canon.ClosedOrientedManifold

/-- A connected manifold is presented by some framed link. -/
theorem exists_isPresentedBy (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ L, M.IsPresentedBy L := by
  obtain ⟨N, hN, f, _, _, hf, -⟩ := exists_isSurgeryEquivalent_orientedSphereThree M
  obtain ⟨L, hL⟩ := hN.exists_isSurgeryPresentation
  exact ⟨L, N, hL, AreOrientedHomeomorphic.symm ⟨f, hf⟩⟩

end Canon.ClosedOrientedManifold

end
