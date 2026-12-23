import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.CoreData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.Sphere
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# Simplifying the triangulated knot

Stellar moves lead from the triangulated sphere with its knot to a pair with eight vertices.
-/

namespace Canon.UpperHalfSpace3.FigureEight.Certificate

open FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 192 coreMoves1
    (sphereFacets, knotEdges) = some (coreFacets1, coreMarked1) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem coreStep2 : applyMoves 192 coreMoves2
    (coreFacets1, coreMarked1) = some (coreFacets2, coreMarked2) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem coreStep3 : applyMoves 192 coreMoves3
    (coreFacets2, coreMarked2) = some (coreFacets3, coreMarked3) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem coreStep4 : applyMoves 192 coreMoves4
    (coreFacets3, coreMarked3) = some (coreFacets, coreMarked) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_core :
    IsPairHomeomorphic 192 coreFacets coreMarked sphereFacets knotEdges :=
  (((isPairHomeomorphic_of_applyMoves coreStep4).trans
    (isPairHomeomorphic_of_applyMoves coreStep3)).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end Canon.UpperHalfSpace3.FigureEight.Certificate
