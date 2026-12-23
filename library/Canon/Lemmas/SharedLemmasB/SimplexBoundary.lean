import Canon.Lemmas.SimplicialComplex.Flip
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The boundary of a simplex, abstract and geometric

The complex of the nonempty proper subsets of a finite set of vertices
(`PreAbstractSimplicialComplex.simplexBoundaryB`) is an abstract complex. For the vertex set of the
standard simplex its standard realisation is the boundary of the standard simplex
(`Geometry.SimplicialComplex.stdSimplexBoundary`), and every other case is this one up to a
renaming of the vertices.
-/

namespace SharedLemmasB

open PreAbstractSimplicialComplex

/-- The boundary of the standard simplex is the standard realisation of the complex of the
nonempty proper subsets of its vertex set. -/
theorem stdSimplexBoundary_eq_onFinsupp (n : ℕ) :
    Geometry.SimplicialComplex.stdSimplexBoundary n =
      Geometry.SimplicialComplex.onFinsupp
        (simplexBoundaryB (Finset.univ : Finset (Fin (n + 1)))) := by
  unfold Geometry.SimplicialComplex.stdSimplexBoundary
  congr 1
  ext s
  exact and_congr_right fun _ => (Finset.ssubset_univ_iff).symm

/-- A renaming of the vertices of the standard simplex by the elements of a finite set carries its
proper faces to the nonempty proper subsets of that set. -/
theorem map_mem_simplexBoundaryB_iff {V : Type*} {n : ℕ} (e : Fin (n + 1) ↪ V)
    (s : Finset (Fin (n + 1))) :
    s.map e ∈ simplexBoundaryB (Finset.univ.map e) ↔
      s ∈ simplexBoundaryB (Finset.univ : Finset (Fin (n + 1))) := by
  rw [mem_simplexBoundary, mem_simplexBoundary, Finset.map_nonempty, Finset.map_ssubset_map]

end SharedLemmasB
