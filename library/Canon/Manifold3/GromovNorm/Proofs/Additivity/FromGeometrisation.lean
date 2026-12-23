/-
Additivity over the JSJ tori from the geometrisation of closed manifolds.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.JSJFamilies
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.FromInputs

/-!
# The additivity theorem from geometrisation

Nested stages of tori come to a stand, so a torus decomposition exists once closed irreducible
manifolds with infinite fundamental group are hyperbolic, are Seifert fibred or have an
incompressible torus.  With it all the clauses on the additivity over the JSJ tori hold.

## Main results

* `Manifold3.Additivity.jsjPieces_of_geometrisation`: all the clauses.
-/

open Set TopManifold Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Manifold3.Additivity

/-- **All the clauses of the additivity over the JSJ tori**, from geometrisation. -/
theorem jsjPieces_of_geometrisation
    (hgeo : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.IsOrientableB (𝓡 3) N → IsIrreducible N →
      ∀ x : N, Infinite (FundamentalGroup N x) →
        (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
            (fun p : N => TangentSpace (𝓡 3) p),
          Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1)) ∨
        Nonempty (SeifertFibration N) ∨
        ∃ c : (Circle × Circle) × ℝ → N, IsOpenEmbedding c ∧
          IsPi1Injective (range fun p => c (p, 0)))
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : HasToroidalBoundary M)
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ) :
    smallBoundaryVolume μ ≠ ⊤ ∧
    (∃ 𝒯 : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯) ∧
    (∀ 𝒯 𝒯' : Set (Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
      Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯' →
        ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
          Set.range g = ⋃₀ 𝒯') ∧
    ∀ (𝒯 : Set (Set M)) (N : Set M), Minimal (IsTorusDecomposition (𝓡∂ 3)) 𝒯 →
      IsCutAlong (⋃₀ 𝒯) N →
      {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}.Finite ∧
      (∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
        CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧ HasToroidalBoundary ↥P ∧
          Nonempty (ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥P)ᶜ)) ∧
      ∀ ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
          ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ,
        smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P) := by
  have hbd' : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    obtain ⟨k, ⟨f⟩⟩ := hbd
    exact fun x hx => nonempty_homeomorph_component_tori f hx
  exact jsjPieces_of_exists hM hirr hbd μ
    (NormalSurfaces.TorusUniqueness.exists_isTorusDecomposition_of_inputs
      hgeo M hM hirr hbd')

end Manifold3.Additivity
