/-
Waldhausen's theorem: isomorphisms of fundamental groups of Haken manifolds that preserve the
peripheral structure are induced by homeomorphisms, unique up to isotopy.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Manifold3.Haken
import Canon.Manifold3.Incompressible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Topology.IBundle
import Canon.Topology.Isotopy
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Waldhausen's theorem on Haken manifolds

For connected Haken 3-manifolds with incompressible boundary, an isomorphism of fundamental groups
that preserves the peripheral structure is induced by a homeomorphism; if the target is not an
`I`-bundle over a surface, homeomorphisms inducing the same isomorphism up to inner automorphisms
are isotopic.

A 3-manifold, possibly with boundary, is a Hausdorff second countable space with a smooth
structure modelled on the closed half-space `EuclideanHalfSpace 3`; its boundary is the set
`TopManifold.boundary 3 M` of its boundary points.  A surface, possibly with boundary, is a
manifold of dimension 2 in the sense of `TopManifold.IsTopologicalManifold`.  Fundamental groups
are taken at base points `x` of `M` and `y` of `N`, and a homomorphism is compared with an induced
one after a change of base point along a path.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Waldhausen's theorem.**  Let `M` and `N` be connected Haken 3-manifolds whose boundaries
(possibly empty) are incompressible: the inclusion of the boundary is injective on fundamental
groups at every base point.  Let `φ : π₁(N, y) → π₁(M, x)` be an isomorphism of groups that
carries the peripheral structure of `N`, the set of conjugacy classes of subgroups determined by
the boundary components of `N`, onto the peripheral structure of `M`.

1. There is a homeomorphism `h : N → M` that induces `φ`: for some path `γ` from `h y` to `x`,
   `φ` is the homomorphism induced by `h` followed by the change of base point along `γ`.
2. Suppose that `M` is not an `I`-bundle over a surface, that is, over a manifold of dimension 2,
   possibly with boundary.  Then two homeomorphisms `h₁, h₂ : N → M` whose induced homomorphisms
   agree up to the change of base point along some path from `h₁ y` to `h₂ y` are isotopic.

The hypothesis on `I`-bundles is needed for the second part only: the flip of the interval in a
product `F × I` induces the identity of the fundamental group and is not isotopic to the identity.

Catalogue: qt-thm-waldhausen-mapping-class-group-and-peripheral-outer-automorphisms
Convention: 3-manifolds are Hausdorff, second countable, smooth, modelled on the closed half-space of `ℝ³`; surfaces are topological 2-manifolds, possibly with boundary; the base points `x`, `y` are arbitrary; `M` is not an `I`-bundle for uniqueness only, existence needing no such hypothesis (Waldhausen 1968).
First proved or stated (we believe): Waldhausen (1968), On irreducible 3-manifolds which are sufficiently large. -/
theorem exists_homeomorph_inducing_of_isHaken.{u, v, w}
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (N : Type v) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    [CompactSpace N] [ConnectedSpace N]
    (hM : IsHaken M) (hN : IsHaken N)
    (hMb : IsPi1Injective (TopManifold.boundary 3 M))
    (hNb : IsPi1Injective (TopManifold.boundary 3 N))
    (x : M) (y : N) (φ : FundamentalGroup N y ≃* FundamentalGroup M x)
    (hφ : Set.image (Set.image (Subgroup.map φ.toMonoidHom))
        (FundamentalGroup.peripheralStructureB 3 N y) =
      FundamentalGroup.peripheralStructureB 3 M x) :
    (∃ (h : N ≃ₜ M) (γ : Path (h y) x), ∀ g : FundamentalGroup N y,
        φ g = FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (h : C(N, M)) y g)) ∧
      ((¬ ∃ (F : Type w) (_ : TopologicalSpace F) (p : M → F),
          TopManifold.IsTopologicalManifold 2 F ∧ IsIBundle p) →
        ∀ h₁ h₂ : N ≃ₜ M,
          (∃ γ : Path (h₁ y) (h₂ y), ∀ g : FundamentalGroup N y,
            FundamentalGroup.map (h₂ : C(N, M)) y g =
              FundamentalGroup.fundamentalGroupMulEquivOfPath γ
                (FundamentalGroup.map (h₁ : C(N, M)) y g)) →
          h₁.IsotopicB h₂) := sorry

end Manifold3
