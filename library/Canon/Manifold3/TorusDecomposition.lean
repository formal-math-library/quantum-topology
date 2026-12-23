/-
Families of incompressible tori that cut a 3-manifold into Seifert fibred and atoroidal pieces.
-/
import Canon.Manifold3.Atoroidal
import Canon.Manifold3.CutAlong
import Canon.Manifold3.Incompressible
import Canon.Manifold3.SeifertFibred
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Decompositions along incompressible tori

In the smooth category a torus in a 3-manifold `M` is the image of a smooth embedding of
`Circle × Circle`.  A family of tori is a set `𝒯 : Set (Set M)`.  The JSJ theorem says that a
compact, orientable, irreducible 3-manifold with empty or toroidal boundary has a torus
decomposition in the sense of this file, and that those with the fewest tori are isotopic.

## Main definitions

* `Manifold3.IsIncompressibleTorus I T`: the subset `T` is a smoothly embedded torus, injective on
  fundamental groups.  It may be a boundary component.
* `Manifold3.IsTorusDecomposition I 𝒯`: the family `𝒯` consists of such tori and cuts the
  manifold into pieces each of which is Seifert fibred or atoroidal.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `T` of the manifold `M` is an **incompressible torus**: it is the image of a
smooth embedding of `Circle × Circle`, and its inclusion is injective on fundamental groups.  It
may lie in the boundary, as an incompressible boundary component does.

See more: afw-3-manifold-groups p.10
Convention: incompressible in the π₁-injective sense, the same as the disc condition for two-sided tori (loop theorem); smooth category; the torus is a subset, without parametrisation, and may lie in the boundary; stated for a manifold over any model, the source's case being dimension three. -/
def IsIncompressibleTorus (T : Set M) : Prop :=
  (∃ f : Circle × Circle → M, Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) I ∞ f ∧
      Set.range f = T) ∧
    IsPi1Injective T

/-- The family `𝒯` of subsets of the 3-manifold `M` is a **torus decomposition**: it is a finite
family of pairwise disjoint incompressible tori, and `M` cut along their union has every
connected component Seifert fibred or atoroidal.  The empty family is allowed.  The cut needs a
product neighbourhood, so in a 3-manifold none of the tori meets the boundary.

Minimality of the family is not part of the notion; the decompositions with the fewest tori are
the families of JSJ tori.

See more: afw-3-manifold-groups p.10
Convention: the source's collection of tori before minimality, k = 0 allowed; the pieces are the components of one cut manifold, any two being homeomorphic; stated for a manifold over any model, the source's being compact, orientable, irreducible with empty or toroidal boundary. -/
def IsTorusDecomposition (𝒯 : Set (Set M)) : Prop :=
  𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧ (∀ T ∈ 𝒯, IsIncompressibleTorus I T) ∧
    ∃ X : Set M, IsCutAlong (⋃₀ 𝒯) X ∧ ∀ x ∈ X,
      Nonempty (SeifertFibration ↥(connectedComponentIn X x)) ∨
        IsAtoroidal ↥(connectedComponentIn X x)

end Manifold3
