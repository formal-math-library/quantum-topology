/-
The geometrization theorem from the uniqueness of torus decompositions.
-/
import Canon.Manifold3.GeometricDecomposition.Proofs.Existence
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Manifold3.GeometricDecomposition.Proofs.Uniqueness

/-!
# The geometrization theorem assembled

Geometric families exist on connected manifolds and the minimal ones are ambient isotopic as soon
as minimal torus decompositions are.  The reduction to connected manifolds in `Type` then gives
both for all manifolds.

## Main results

* `Manifold3.GeometricDecompositionExistence.exists_and_ambientIsotopic_of_inputs`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

universe u

namespace Manifold3.GeometricDecompositionExistence

open GeometricDecompositionReduction (IsGeometricFamily HasToralBoundary HasFiniteVolumeOff)

/-- **The assembly.**  Geometric families exist and the minimal ones are ambient isotopic, given
the uniqueness of torus decompositions without superfluous tori for every boundary. -/
theorem exists_and_ambientIsotopic_of_inputs
    (hcarried : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      ∀ {𝒯 𝒯' : Set (Set N)}, IsTorusDecomposition (𝓡∂ 3) 𝒯 → IsTorusDecomposition (𝓡∂ 3) 𝒯' →
      (∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) →
      (∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) →
      ∃ g : ↥(⋃₀ 𝒯) → N, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧ range g = ⋃₀ 𝒯')
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) :
    (∃ 𝒯 : Set (Set M),
        IsGeometricFamily 𝒯 ∧ (HasToralBoundary M → HasFiniteVolumeOff (⋃₀ 𝒯))) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal IsGeometricFamily 𝒯 → Minimal IsGeometricFamily 𝒯' →
        Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') :=
  GeometricDecompositionReduction.exists_and_ambientIsotopic_of_connected
    (fun _ _ _ _ _ _ _ _ hN hirrN => exists_isGeometricFamily hN hirrN)
    (fun N _ _ _ _ _ _ _ hN hirrN _ _ h₁ h₂ =>
      GeometricDecompositionUniqueness.ambientIsotopic_of_minimal (hcarried N hN hirrN)
        (fun _ _ _ _ hor hirrX hg => seifertFibration_or_completeStructure hor hirrX hg)
        hN hirrN h₁ h₂)
    M hM hirr

end Manifold3.GeometricDecompositionExistence

end
