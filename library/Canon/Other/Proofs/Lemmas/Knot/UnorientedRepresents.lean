import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# Links represented by unoriented diagrams

An unoriented diagram represents with a link every link isotopic to it up to reversal of
components, and with itself every diagram of the same code.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable {D D' : UnorientedDiagram} {L L' : Link}

/-- An orientation of the code of a diagram represents the link. -/
lemma Represents.of_linkDiagram {E : LinkDiagram} (h : E.Represents L)
    (hE : E.toUnorientedDiagram.IsIso D) : D.Represents L :=
  ⟨E, hE, fun _ => false, by rwa [Link.reverseComponents_false]⟩

/-- Renumbering the crossings keeps the links represented. -/
lemma Represents.of_isIso (hD : D.Represents L) (h : D.IsIso D') : D'.Represents L :=
  let ⟨E, hE, hr⟩ := hD
  ⟨E, hE.trans h, hr⟩

/-- An unoriented diagram represents a link only up to isotopy and reversal of components. -/
lemma Represents.of_isIsotopicUnoriented (hD : D.Represents L) (h : L.IsIsotopicUnoriented L') :
    D.Represents L' := by
  obtain ⟨E, hE, r, hr⟩ := hD
  obtain ⟨s, hs⟩ := h.symm
  obtain ⟨e, he⟩ := hs.reverseComponents_comp
  have := he r
  have hc := Link.reverseComponents_reverseComponents L' s (r ∘ e)
  exact ⟨E, hE, _, hr.of_isIsotopic (hc ▸ this).symm⟩

/-- The diagram and the link have the same number of components. -/
lemma Represents.numComponents_eq (hD : D.Represents L) : D.numComponents = L.numComponents :=
  let ⟨_, hE, _, h⟩ := hD
  hE.numComponents_eq.symm.trans h.numComponents_eq

end Canon.UnorientedDiagram

end
