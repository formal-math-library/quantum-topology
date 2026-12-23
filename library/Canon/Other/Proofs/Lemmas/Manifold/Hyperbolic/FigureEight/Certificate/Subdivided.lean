import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.CoreData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.SubdividedData
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# Making the knot full

Halving edges between knot vertices makes the knot a full subcomplex.
-/

namespace Canon.UpperHalfSpace3.FigureEight.Certificate

open FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem subdividedStep1 : applyMoves 192 subdividedMoves1
    (coreFacets, coreMarked) = some (subdividedFacets, coreMarked) :=
  applyMoves_of_checkMoves (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_subdivided :
    IsPairHomeomorphic 192 subdividedFacets coreMarked coreFacets coreMarked :=
  isPairHomeomorphic_of_applyMoves subdividedStep1

end Canon.UpperHalfSpace3.FigureEight.Certificate
