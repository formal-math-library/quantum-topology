/-
Existence of torus decompositions from geometrisation.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Assembly
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Closed
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.ToralPiece

/-!
# Torus decompositions from geometrisation

With the torus theorem for toral pieces and Haken finiteness for nested stages of tori, a manifold
with toral boundary has a torus decomposition as soon as closed irreducible manifolds with infinite
fundamental group are hyperbolic, are Seifert fibred or have an incompressible torus.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_inputs`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

universe u

namespace NormalSurfaces.TorusUniqueness

open Manifold3 (SeifertFibration IsAtoroidal)

/-- **Torus decompositions from geometrisation.** -/
theorem exists_isTorusDecomposition_of_inputs
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → Manifold3.IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          Manifold3.IsPi1Injective (range fun p => c (p, 0)))
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯 :=
  exists_isTorusDecomposition_of_smallModel
    (fun _ _ _ _ _ _ _ _ hM₀ hirr₀ hbd₀ => exists_isTorusDecomposition_of_family
      (fun X _ hX _ hg => seifertFibration_or_isAtoroidal_of_isToralPiece X hX hg)
      (seifertFibration_or_isAtoroidal_of_closed hgeo hM₀ hirr₀)
      (exists_family_isGeomAtoroidal hM₀ hirr₀ hbd₀) hM₀ hirr₀ hbd₀)
    M hM hirr hbd

end NormalSurfaces.TorusUniqueness

end
