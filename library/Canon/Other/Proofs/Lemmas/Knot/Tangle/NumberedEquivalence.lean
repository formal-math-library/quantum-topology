import Canon.Other.Proofs.Lemmas.Knot.CodeValue.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramingRecovery
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe

/-!
# Numbered diagrams of one framed link are isotopic

Two diagrams numbered by the components of one framed link are plain isotopic, their numbers are
connected, and the self-writhes of both are the framing numbers, so they are isotopic as framed
diagrams.

## Main result

* `Canon.SlicedTangle.IsNumberedDiagram.equivalent`
-/

noncomputable section

namespace Canon.SlicedTangle

variable {F : SpatialFramedLink}
  {d d' : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}

/-- Numbered diagrams of one framed link are joined by Turaev moves of framed diagrams. -/
theorem IsNumberedDiagram.equivalent (hd : d.IsNumberedDiagram) (hd' : d'.IsNumberedDiagram) :
    d.Equivalent d' := by
  obtain ⟨h, h', e⟩ := wordIsotopic_of_plainIsotopic
    (plainIsotopic_of_isNumberedDiagram (M := F.toLink) (φ := F.framing) (φ' := F.framing) hd hd')
    hd.colourConnected fun k => (hd.selfWrithe_eq k).trans (hd'.selfWrithe_eq k).symm
  exact e

end Canon.SlicedTangle
