/-
Heegaard splittings of closed oriented three-manifolds.
-/
import Canon.Bridge.Proofs.Heegaard.SmallModel
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence

/-!
# Heegaard splittings of closed oriented three-manifolds

A closed connected oriented three-manifold is the union of two handlebodies along a middle
level of a Morse function.

## Main results

* `SeibergWitten.exists_heegaardSplitting_of_orientation`
-/

open scoped Manifold ContDiff Topology
open Set Function Topology Module AlgebraicTopology

noncomputable section

namespace SeibergWitten

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed connected oriented three-manifold has a Heegaard splitting. -/
theorem exists_heegaardSplitting_of_orientation (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (H₁ H₂ : Set M), Manifold3.IsHeegaardSplitting g H₁ H₂ := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F⟩ := Canon.exists_heegaardFlow N
  obtain ⟨m⟩ := F.nonempty_middleSurface
  exact ⟨_, _, _, (Bridge.isHeegaardSplitting_iff_other.2 (m.isHeegaardSplitting 0)).image
    Φ.toHomeomorph⟩

end SeibergWitten
