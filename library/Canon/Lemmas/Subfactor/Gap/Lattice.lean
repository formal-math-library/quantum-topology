import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.Subfactor.Gap.Graph

/-!
# The principal graph of a λ-lattice as a weighted graded graph

The principal graph of a λ-lattice, with the depths of its vertices and their trace weights
`d ^ k * tr p`, in the form used by the combinatorial half of the index gap.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The principal graph of a λ-lattice as a weighted graded graph: the depth of a vertex, the
numbers of edges, the trace weights `d ^ k * tr p` and the base vertex. -/
noncomputable def wgraph : Subfactor.Gap.WGraph L.PrincipalVertex where
  depth v := v.1
  adj := L.principalGraph.adj
  wt := L.traceWeight
  base := L.principalGraph.base

end LambdaLattice
