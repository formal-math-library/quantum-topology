import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledPathData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledTableData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.GluingTable
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets

/-!
# The coned-off complex becomes two tetrahedra

The simplified coned-off complex is a complex given by glued tetrahedra, and moves of glued
tetrahedra lead from it to the table of the two tetrahedra of the figure-eight group.
-/

namespace Canon.UpperHalfSpace3.FigureEight.Certificate

open GluedTetrahedra

/-- The table describes the simplified complex. -/
theorem checkFacets_drilledTable :
    checkFacets 192 63 drilledPathFacets drilledVertices drilledTable = true := by
  decide +kernel

/-- The moves lead to the two tetrahedra. -/
theorem checkMoves_drilledTable :
    checkMoves drilledTableMoves drilledTable tileTable = true := by
  decide +kernel

end Canon.UpperHalfSpace3.FigureEight.Certificate
