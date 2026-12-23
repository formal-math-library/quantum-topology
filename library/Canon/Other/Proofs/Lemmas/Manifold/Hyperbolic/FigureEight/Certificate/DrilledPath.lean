import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledPathData
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# Simplifying the coned-off complex

Stellar moves lead from the coned-off knot to a complex with twenty-three vertices.
-/

namespace Canon.UpperHalfSpace3.FigureEight.Certificate

open FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem drilledPathStep1 : applyMoves 192 drilledPathMoves1
    (drilledFacets, coneVertex) = some (drilledPathFacets1, coneVertex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem drilledPathStep2 : applyMoves 192 drilledPathMoves2
    (drilledPathFacets1, coneVertex) = some (drilledPathFacets2, coneVertex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem drilledPathStep3 : applyMoves 192 drilledPathMoves3
    (drilledPathFacets2, coneVertex) = some (drilledPathFacets3, coneVertex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem drilledPathStep4 : applyMoves 192 drilledPathMoves4
    (drilledPathFacets3, coneVertex) = some (drilledPathFacets4, coneVertex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 5 is allowed and gives this result. -/
theorem drilledPathStep5 : applyMoves 192 drilledPathMoves5
    (drilledPathFacets4, coneVertex) = some (drilledPathFacets, coneVertex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_drilledPath :
    IsPairHomeomorphic 192 drilledPathFacets coneVertex drilledFacets coneVertex :=
  ((((isPairHomeomorphic_of_applyMoves drilledPathStep5).trans
    (isPairHomeomorphic_of_applyMoves drilledPathStep4)).trans
    (isPairHomeomorphic_of_applyMoves drilledPathStep3)).trans
    (isPairHomeomorphic_of_applyMoves drilledPathStep2)).trans
    (isPairHomeomorphic_of_applyMoves drilledPathStep1)

end Canon.UpperHalfSpace3.FigureEight.Certificate
