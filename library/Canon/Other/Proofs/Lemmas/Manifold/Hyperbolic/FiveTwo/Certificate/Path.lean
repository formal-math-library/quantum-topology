import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.DrilledData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.PathData
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# Simplifying the coned-off complex

Stellar moves that fix the cone vertex reduce the coned-off complex.
-/

namespace Canon.FiveTwo.Certificate

open FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 192 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 192 pathMoves2
    (pathFacets1, apex) = some (pathFacets2, apex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem pathStep3 : applyMoves 192 pathMoves3
    (pathFacets2, apex) = some (pathFacets3, apex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem pathStep4 : applyMoves 192 pathMoves4
    (pathFacets3, apex) = some (pathFacets4, apex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- Step 5 is allowed and gives this result. -/
theorem pathStep5 : applyMoves 192 pathMoves5
    (pathFacets4, apex) = some (reducedFacets, apex) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 192 reducedFacets apex drilledFacets apex :=
  ((((isPairHomeomorphic_of_applyMoves pathStep5).trans
    (isPairHomeomorphic_of_applyMoves pathStep4)).trans
    (isPairHomeomorphic_of_applyMoves pathStep3)).trans
    (isPairHomeomorphic_of_applyMoves pathStep2)).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end Canon.FiveTwo.Certificate
