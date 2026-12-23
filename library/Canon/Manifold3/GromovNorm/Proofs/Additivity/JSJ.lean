/-
The simplicial volume with small boundary along a torus decomposition.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Additivity
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Tori
import Canon.Manifold3.TorusDecomposition

/-!
# Additivity over a torus decomposition

The tori of a decomposition are injective on fundamental groups, so the simplicial volume with
small boundary is additive along every torus decomposition.

## Main results

* `Manifold3.Additivity.smallBoundaryVolume_eq_tsum_of_isTorusDecomposition`: additivity.
-/

open Set TopManifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
  (hbd : HasToroidalBoundary M)
include hM hirr hbd

/-- **Additivity along a torus decomposition.** -/
theorem smallBoundaryVolume_eq_tsum_of_isTorusDecomposition {𝒯 : Set (Set M)} {N : Set M}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hN : IsCutAlong (⋃₀ 𝒯) N)
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ) :
    smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) := by
  obtain ⟨k, ⟨eS⟩, htor⟩ := exists_tori_data h
  exact smallBoundaryVolume_eq_tsum hM hirr hbd eS htor hN μ ν

end Manifold3.Additivity
