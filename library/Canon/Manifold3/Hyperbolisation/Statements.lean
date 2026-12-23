/-
Thurston's hyperbolisation theorem for Haken 3-manifolds bounded by tori.
-/
import Canon.FundamentalGroup.Peripheral
import Canon.Hyperbolic.FiniteVolume
import Canon.Manifold.Orientation
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ToroidalBoundary
import Canon.Surface.Nonorientable
import Canon.TopManifold.Boundary
import Canon.Topology.IBundle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.UnitInterval

/-!
# Hyperbolisation of Haken manifolds bounded by tori

A compact irreducible orientable 3-manifold with incompressible torus boundary, at least one
torus, is Haken. Thurston's theorem says that, apart from the two interval bundles over surfaces
of Euler characteristic zero, such a manifold is the compact core of a cusped hyperbolic
manifold as soon as its fundamental group has no `ℤ²` outside the peripheral subgroups.

A 3-manifold, possibly with boundary, is a Hausdorff, second countable space with a smooth
structure modelled on the closed half-space `EuclideanHalfSpace 3`; its boundary is the set
`TopManifold.boundary 3 M` of the underlying topological manifold and its interior is the
complement of that set.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Hyperbolisation of Haken manifolds, the case of torus boundary (Thurston).** Let `M` be a
compact, connected, orientable, irreducible 3-manifold. Suppose that the boundary of `M` is not
empty, is a disjoint union of tori and is `π₁`-injective in `M`. Suppose also that every subgroup
of `π₁(M, x)` isomorphic to `ℤ²` lies in a conjugate of the subgroup determined by some component
of the boundary. Then at least one of the following holds.

* `M` is homeomorphic to the product `T² × [0, 1]` of the torus and the closed interval.
* `M` is the twisted interval bundle over the Klein bottle: it is an interval bundle over the
  closed non-orientable surface with two crosscaps. As `M` is orientable, the bundle is not the
  product.
* The interior of `M` carries a complete hyperbolic structure of finite volume.

Catalogue: qt-thm-w-step-hyperbolisation-of-haken-manifolds
Original citation: Kapovich, Hyperbolic manifolds and discrete groups.
See more: Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, Theorem 8.17, the hyperbolisation theorem
for Haken manifolds; Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, 7.7 (after Otal, 1998)
Convention: 3-manifolds: smooth, Hausdorff, second countable, on the closed half-space; `x` is arbitrary; the twisted bundle over the Klein bottle is an orientable interval bundle over it; complete hyperbolic of finite volume: homeomorphic to some `H³/Γ` of finite volume, `Γ` orientation-preserving as `M` is. -/
theorem homeomorph_torusProduct_or_kleinBundle_or_carriesFiniteVolumeStructure
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K) :
    Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
      (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
        Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
      Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ := sorry

end Manifold3
