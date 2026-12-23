import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.CoreData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.SubdividedData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Certificate.DrilledData
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves

/-!
# Coning off the knot

The halvings may be coned off, and the facets given for the result have its faces.
-/

namespace Canon.UpperHalfSpace3.FigureEight.Certificate

open FacetComplex

/-- Coning off is allowed. -/
theorem canConeOff_knot :
    canConeOff 192 63 knotMask midpointMask subdividedFacets coreMarked halvedFacets
      halvings halvingWitness = true :=
  canConeOff_of_checkConeOff (by decide +kernel)

/-- These facets have the faces of the coned-off complex. -/
theorem coversFaces_drilledFacets :
    coversFaces (coneFacets 63 knotMask midpointMask halvedFacets) drilledFacets drilledInCone =
        true ∧
      coversFaces drilledFacets (coneFacets 63 knotMask midpointMask halvedFacets)
        coneInDrilled = true :=
  ⟨coversFaces_of_checkFaces (by decide +kernel), coversFaces_of_checkFaces (by decide +kernel)⟩

end Canon.UpperHalfSpace3.FigureEight.Certificate
