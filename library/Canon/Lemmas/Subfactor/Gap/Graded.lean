import Canon.Lemmas.Subfactor.Gap.GradedFields
import Canon.Lemmas.Subfactor.Gap.GradedFinite
import Canon.Lemmas.LambdaLattice.WeightBound

/-!
# The principal graph of a standard λ-lattice is a weighted graded graph

The weighted graph `L.wgraph` of a λ-lattice `L` (vertices the classes of minimal projections of
the algebras `A 0 k`, depth `k`, the Bratteli multiplicities as edges, the trace weights
`d ^ k * tr p`) is graded for the modulus `d` as soon as `L` is standard: every level is finite,
every vertex of positive depth has a neighbour one level up, the base is the only vertex of
depth `0`, and every trace weight is at least `1`.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The principal graph of a standard λ-lattice with its trace weights is a weighted graded
graph: in particular every trace weight is at least `1`. -/
theorem isGraded_wgraph (hst : L.IsStandard) : L.wgraph.IsGraded L.modulus :=
  L.isGraded_wgraph_of_one_le L.finite_setOf_fst_eq hst.one_le_traceWeight

end LambdaLattice
