/-
The volume of a 3-manifold read off from its decomposition along tori.
-/
import Canon.Hyperbolic.Volume
import Canon.Manifold3.GeometricDecomposition
import Canon.TopManifold.Boundary
import Mathlib.Order.Minimal
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The volume of a torus decomposition

A knot complement, and more generally a 3-manifold, is cut by its Jaco-Shalen-Johannson tori into
Seifert fibred pieces and hyperbolic pieces. Adding up the hyperbolic volumes of the hyperbolic
pieces gives the volume that the volume conjecture compares with the growth of the coloured Jones
polynomials.

## Main definition

* `Manifold3.jsjVolume M`: the sum of the hyperbolic volumes of the hyperbolic pieces of a
  minimal geometric decomposition of `M`. It is an extended nonnegative real number.
-/

open scoped ENNReal

namespace Manifold3

/-- The **volume of the torus decomposition** of a 3-manifold `M`: the sum of the hyperbolic
volumes of its hyperbolic pieces. Take a family `𝒯` of Jaco-Shalen-Johannson tori of `M`, that
is, a geometric decomposition of `M` no proper subfamily of which is a geometric decomposition.
The pieces are the connected components `P` of the complement of the tori. A piece is hyperbolic
when its interior, which is `P` without the boundary points of `M`, carries a complete hyperbolic
structure of finite volume; it then contributes the hyperbolic volume of its interior, and the
other pieces contribute nothing. The value is the infimum of these sums over all such families
`𝒯`; the sums are equal when the family is unique up to a homeomorphism of `M`.

The pieces that contribute nothing are Seifert fibred whenever `M` is not compact or every
boundary component of `M` is a torus, as for a knot complement. Otherwise a geometric
decomposition may also have pieces whose complete hyperbolic structures all have infinite volume,
and these are not counted.

For the complement of a knot `K` in the 3-sphere, an open manifold, there are no boundary points
and the value is the volume `Vol(S³ ∖ K)` of the volume conjecture.

See more: murakami-intro-volume-conjecture p.17
Convention: defined for every space M, with value ⊤ when M has no geometric decomposition; the infimum is over the minimal families of tori; the interior of a piece P is P without TopManifold.boundary 3 M; hyperbolic means with a complete hyperbolic structure of finite volume; the sum is not divided by v₃.
-/
noncomputable def jsjVolume (M : Type*) [TopologicalSpace M] : ℝ≥0∞ :=
  ⨅ (𝒯 : Set (Set M)) (_ : Minimal IsGeometricDecomposition 𝒯),
    ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
        ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤},
      Hyperbolic.volume ↥(P.1 \ TopManifold.boundary 3 M)

end Manifold3
