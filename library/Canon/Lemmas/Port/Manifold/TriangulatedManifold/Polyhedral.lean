import Canon.Lemmas.Port.Manifold.PL.TopologicalChart
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.CycleSide
import Canon.Lemmas.Port.Manifold.PL.BoundaryTriangles
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.StdBasis
import Canon.Lemmas.Port.Manifold.TriangulatedManifold.LinkChart
import Canon.Lemmas.Port.Manifold.TriangulatedManifold.Vertex

/-!
# A triangulated three-manifold is polyhedral

The realisation of a triangulation of a topological three-manifold with boundary is a
piecewise-linear three-manifold with the same boundary, and its tetrahedra form a pseudo-manifold.

## Main results

* `Port.Triangulation.isPLManifoldSet_geometricComplex`
* `Port.Triangulation.mem_plBoundary_iff`
* `Port.Triangulation.isPseudoManifold_tetraComplex`
-/

open Set

namespace Port

/-- A finite complex whose space is a topological three-manifold with boundary is a
piecewise-linear three-manifold. -/
theorem isPLManifoldSet_of_isTopologicalManifoldWithBoundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hM : IsTopologicalManifoldWithBoundary 3 K.space) :
    IsPLManifoldSet 3 K.space := by
  classical
  exact isPLManifoldSet_of_links hK (fun s hs ↦ exists_topFace_superset_of_manifold hK hM hs)
    fun v hv ↦ isDisc_linkTriangles_or_isSphere hK hM hv

end Port
