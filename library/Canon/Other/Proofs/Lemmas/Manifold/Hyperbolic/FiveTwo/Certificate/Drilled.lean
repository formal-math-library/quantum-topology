import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.KernelMoves
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.CoreData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.DrilledData

/-!
# Coning off the knot `5₂`

The halvings may be coned off, and the facets given for the result have its faces.
-/

namespace Canon.FiveTwo.Certificate

open FacetComplex

/-- Coning off is allowed. -/
theorem canConeOff_knot :
    canConeOff 192 63 knotMask midpointMask fullFacets fullEdges halvedFacets halvings
      halvingWitness = true :=
  canConeOff_of_checkConeOff (by decide +kernel)

/-- These facets have the faces of the coned-off complex. -/
theorem coversFaces_drilledFacets :
    coversFaces (coneFacets 63 knotMask midpointMask halvedFacets) drilledFacets coneInDrilled =
        true ∧
      coversFaces drilledFacets (coneFacets 63 knotMask midpointMask halvedFacets) drilledInCone =
        true :=
  ⟨coversFaces_of_checkFaces (by decide +kernel), coversFaces_of_checkFaces (by decide +kernel)⟩

end Canon.FiveTwo.Certificate
