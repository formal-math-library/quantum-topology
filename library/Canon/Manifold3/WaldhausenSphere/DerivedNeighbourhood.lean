/-
Derived neighbourhoods of compact polyhedra.
-/
import Canon.Published2.DerivedSubdivision
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Derived neighbourhoods

The regular neighbourhoods of piecewise linear topology, built from a triangulation: in a first
derived subdivision of a complex around the polyhedron, take all closed simplices that meet it.

## Main definition

* `ComparisonTheorems.RegularNeighbourhood.IsDerivedNeighbourhood X R`: the set `R` is a derived
  neighbourhood of the compact polyhedron `X`.
-/

open Geometry Published2.DerivedSubdivision Topology

namespace ComparisonTheorems.RegularNeighbourhood

/-- The set `R` is a **derived neighbourhood** of `X`, the regular neighbourhood `N(L', K')` of
piecewise linear topology.  There are a finite simplicial complex `K` whose polyhedron is a
neighbourhood of `X`, a subcomplex `L` with polyhedron `X` that is full in `K`, so that it contains
every simplex of `K` with all vertices in `L`, and a first derived subdivision `K'` of `K`, in which
every simplex `s` of `K` is starred at a point `c s` of its interior, such that `R` is the union of
the closed simplices of `K'` that meet `X`.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: Adiprasito, Benedetti, Barycentric subdivisions of convex complexes are collapsible,
arXiv:1709.07930, Section 2.1; Frigerio, Moraschini, Gromov's theory of multicomplexes,
arXiv:1808.07307, Definition 11.1.4, derived neighbourhoods
Convention: the ambient space is any real normed space; in a standard treatment it is `ℝⁿ`. -/
def IsDerivedNeighbourhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X R : Set E) :
    Prop :=
  ∃ (K L : SimplicialComplex ℝ E) (c : Finset E → E) (hc : IsCentreMap K c),
    K.faces.Finite ∧ K.space ∈ 𝓝ˢ X ∧ L ≤ K ∧ L.space = X ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
      R = ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces | (convexHull ℝ (s : Set E) ∩ X).Nonempty},
        convexHull ℝ (s : Set E)

end ComparisonTheorems.RegularNeighbourhood
