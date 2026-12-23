/-
The geometrization theorem in its torus decomposition form.
-/
import Canon.Hyperbolic.Manifold
import Canon.Knot.Ambient
import Canon.Manifold.Orientation
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Order.Minimal

/-!
# The geometrization theorem, torus decomposition form

Statement of the geometrization theorem for compact, orientable, irreducible 3-manifolds. Such a
manifold can be cut along finitely many disjoint, two-sided, incompressible tori into pieces that
are Seifert fibred or whose interior carries a complete hyperbolic structure, of finite volume
when the boundary consists of tori; and two such families of tori that are minimal are isotopic.

A 3-manifold, possibly with boundary, is a Hausdorff, second countable space with a smooth
structure modelled on the closed half-space `EuclideanHalfSpace 3`; its boundary is the boundary
`TopManifold.boundary 3 M` of the underlying topological manifold. The pieces are the connected
components of the complement of the tori, and the interior of a piece is its part off the
boundary of `M`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Geometrization theorem (torus decomposition form).** Let `M` be a compact, orientable,
irreducible 3-manifold, possibly with boundary `∂M`. Say that a family `𝒯` of subsets of `M` has
the property `P` when it is finite, its members are pairwise disjoint embedded tori, each of them
two-sided and incompressible, and every connected component of the complement of the tori is
Seifert fibred or has an interior that carries a complete hyperbolic structure; no bound on the
volume is part of `P`.

* Some family `𝒯`, possibly empty, has the property `P`, and if every connected component of `∂M`
  is a torus, in particular if `∂M` is empty, then for this family the interior of every component
  that is not Seifert fibred carries a complete hyperbolic structure of finite volume.
* If two families with the property `P` are both minimal, so that no proper subfamily of either
  has the property `P`, then an ambient isotopy of `M` carries the tori of the first onto the tori
  of the second.

Catalogue: qt-thm-geometrization-theorem
Convention: a 3-manifold is a Hausdorff, second countable space with a smooth structure modelled on the closed half-space of `ℝ³`; two families of tori are isotopic when an ambient isotopy of `M` carries the union of the first onto the union of the second.
First proved or stated (we believe): Jaco–Shalen and Johannson (1979), torus decomposition; Thurston (1982), Three-dimensional manifolds, Kleinian groups and hyperbolic geometry [conjecture and Haken case]; Perelman (2003), Ricci flow with surgery on three-manifolds [remaining closed case, with companion papers]. -/
theorem exists_isGeometricDecomposition_and_ambientIsotopic_of_minimal
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M) :
    let P : Set (Set M) → Prop := fun 𝒯 =>
      𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
        (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
        ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
          Nonempty (Hyperbolic.CompleteStructure
            ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M))
    (∃ 𝒯 : Set (Set M), P 𝒯 ∧
        ((∀ x ∈ TopManifold.boundary 3 M,
            Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle)) →
          ∀ x ∉ ⋃₀ 𝒯, IsEmpty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) →
            ∃ S : Hyperbolic.CompleteStructure
                ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M),
              S.volume < ⊤)) ∧
      ∀ 𝒯 𝒯' : Set (Set M), Minimal P 𝒯 → Minimal P 𝒯' →
        Knot.AmbientIsotopic (⋃₀ 𝒯) (⋃₀ 𝒯') := sorry

end Manifold3
