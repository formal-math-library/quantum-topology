/-
The JSJ decomposition theorem: torus decompositions exist, and minimal ones are unique.
-/
import Canon.Knot.SmoothAmbient
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TorusDecomposition
import Canon.Manifold.Orientation
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The JSJ decomposition theorem

Throughout, `M` is a compact, connected, orientable, irreducible smooth 3-manifold, every
boundary component of which is a torus; the boundary may be empty.

* `Manifold3.exists_isTorusDecomposition`: a torus decomposition exists.
* `Manifold3.exists_isTorusDecomposition_minimal`: one exists with no superfluous torus.
* `Manifold3.smoothAmbientIsotopic_of_fewest_tori`: those with the fewest tori are isotopic.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Existence of a JSJ family of tori.** A compact, connected, orientable, irreducible
3-manifold with empty or toroidal boundary contains finitely many pairwise disjoint
incompressible tori, possibly none, such that every component of the manifold cut along them is
Seifert fibred or atoroidal.

Catalogue: qt-thm-w-existence-of-a-jsj-family-of-tori
Convention: a 3-manifold is Hausdorff and second countable with a smooth structure modelled on the closed half-space; irreducibility is for bicollared spheres, the same as for smooth ones in dimension three.
First proved or stated (we believe): Jaco, Shalen (1979), Seifert fibered spaces in 3-manifolds; Johannson (1979), Homotopy equivalences of 3-manifolds with boundaries. -/
theorem exists_isTorusDecomposition
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 := sorry

/-- **JSJ decomposition, existence of a minimal family.** A compact, connected, orientable,
irreducible 3-manifold with empty or toroidal boundary has a torus decomposition no proper
subfamily of which is a torus decomposition.

Catalogue: qt-thm-w-jsj-decomposition-existence-of-a-minimal-family
Convention: a 3-manifold is Hausdorff and second countable with a smooth structure modelled on the closed half-space; embedded tori are smooth.
First proved or stated (we believe): Jaco, Shalen (1979), Seifert fibered spaces in 3-manifolds; Johannson (1979), Homotopy equivalences of 3-manifolds with boundaries. -/
theorem exists_isTorusDecomposition_minimal
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle)) :
    ∃ 𝒯 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒯 ∧
      ∀ 𝒯' ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒯' := sorry

/-- **Uniqueness of the JSJ tori.** In a compact, connected, orientable, irreducible 3-manifold
with empty or toroidal boundary, two torus decompositions that both have the least possible
number of tori are isotopic: a smooth ambient isotopy starting at the identity carries the union
of the tori of the first onto the union of the tori of the second.

Catalogue: qt-thm-w-uniqueness-of-the-jsj-torus-family
Convention: isotopies are smooth families of diffeomorphisms over all real times, evaluated at times zero and one.
First proved or stated (we believe): Jaco, Shalen (1979), Seifert fibered spaces in 3-manifolds; Johannson (1979), Homotopy equivalences of 3-manifolds with boundaries. -/
theorem smoothAmbientIsotopic_of_fewest_tori
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))
    (𝒯 𝒯' : Set (Set M)) (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒮 → 𝒯.ncard ≤ 𝒮.ncard)
    (hleast' : ∀ 𝒮 : Set (Set M), IsTorusDecomposition (𝓡∂ 3) 𝒮 → 𝒯'.ncard ≤ 𝒮.ncard) :
    ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
      Set.range g = ⋃₀ 𝒯' := sorry

end Manifold3
