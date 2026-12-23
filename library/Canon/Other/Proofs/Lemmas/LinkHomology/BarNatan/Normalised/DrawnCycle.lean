import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DrawnColourMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StretchValue

/-!
# The colour cycles of the winding colour

The winding colour of each drawn diagram gives a colour cycle at its oriented resolution. Values
of maps multiply next to columns with arcs alone over their discs and at changes of drawing.

## Main definitions

* `Canon.LinkHomology.windingCycle`.

## Main results

* `Canon.LinkHomology.multipliesAtColumns_windingCycle`.
-/

noncomputable section

namespace Canon.LinkHomology

open LinkCobordism

/-- The colour cycles of the winding colour at the oriented resolutions. -/
abbrev windingCycle : DrawnColouring :=
  colouringCycles (B := fun X => (VirtualTangleDiagram.ofLinkDiagram X.diagram).orientedLayer)
    isCanonicalColour_windingColour

/-- **Values between the winding cycles multiply at columns and changes of drawing.** -/
theorem multipliesAtColumns_windingCycle : MultipliesAtColumns windingCycle :=
  multipliesAtColumns_colourCycle isCanonicalColour_windingColour isKeptOutside_windingColour
    isKeptByRedrawing_windingColour

end Canon.LinkHomology

end
