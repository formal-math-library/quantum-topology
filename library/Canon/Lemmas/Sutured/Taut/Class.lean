/-
The class of a surface in a 3-manifold, and the class of `R(γ)`.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.Manifold.FundamentalCycle
import Canon.Sutured.Basic
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Classes of surfaces

Let `N` be a part of the boundary of a compact oriented 3-manifold `M`.  A compact oriented surface
`(S, ∂S) ⊂ (M, N)` has a class `[S, ∂S]` in the singular homology `H₂(M, N; ℤ)`, the image of its
fundamental class.  In a sutured manifold `(M, γ)` the surface `R(γ)` has such a class in
`H₂(M, γ; ℤ)`.

## Main definitions

* `Sutured.IsClassOfSurface S s`: `s = [S, ∂S]` for an orientation of the surface `S`.
* `Sutured.SuturedManifold.IsClassOfR γ r`: `r = [R(γ), ∂R(γ)]` in `H₂(M, γ; ℤ)`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set TopManifold

namespace Sutured

/-- The class `s` of `H₂(M, N; ℤ)` is the class `[S, ∂S]` of the surface `S` in `M`, whose boundary
lies in `N`, for one of its orientations: the image of the fundamental class of `S`. -/
def IsClassOfSurface {M : Type} [TopologicalSpace M] {N : Set M} (S : Set M)
    (s : relativeHomology ℤ (univ : Set M) N (subset_univ N) 2) : Prop :=
  ∃ (hS : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (manifoldBoundary 2 ↥S) N)
    (ν : ROrientation ℤ 2 ↥(manifoldBoundary 2 ↥S)ᶜ)
    (ζ : relativeHomology ℤ (univ : Set ↥S) (manifoldBoundary 2 ↥S) (subset_univ _) 2),
    IsRelativeFundamentalClass ν ζ ∧
      (relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)) (subset_univ _)
        (subset_univ N) (mapsTo_univ _ _) hS 2).hom ζ = s

/-- The class `r` of `H₂(M, γ; ℤ)`, where `γ` is the union of the annuli and tori, is the class
`[R(γ), ∂R(γ)] = [R₊(γ)] - [R₋(γ)]`, with `R₊(γ)` and `R₋(γ)` oriented as parts of the boundary of
`M`: the boundary of a fundamental cycle of `M` is the sum of a chain `z₁` of `R₊(γ)`, a chain `z₂`
of `R₋(γ)` and a chain of `γ`, and `r` is the class of `z₁ - z₂`. There is exactly one such class:
`Sutured.SuturedManifold.existsUnique_isClassOfR`. -/
def SuturedManifold.IsClassOfR {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)
    (r : relativeHomology ℤ (univ : Set M) (γ.annuli ∪ γ.tori) (subset_univ _) 2) : Prop :=
  ∃ μ : singularChain M 3, Manifold.IsFundamentalCycle o μ ∧
    ∃ z₁ ∈ singularChainsIn M γ.rPlus 2, ∃ z₂ ∈ singularChainsIn M γ.rMinus 2,
      singularChainBoundary M 3 μ - z₁ - z₂ ∈ singularChainsIn M (γ.annuli ∪ γ.tori) 2 ∧
        relChainClass (γ.annuli ∪ γ.tori) 2 (z₁ - z₂) = r

end Sutured
