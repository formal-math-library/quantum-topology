import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotWords

/-!
# Diagrams with isotopic values

Diagrams whose values are isotopic as plain sliced words represent isotopic links: both links
close braids, and the two braids are Markov equivalent.

## Main results

* `Canon.LinkDiagram.Represents.isIsotopic_of_plainIsotopic`
-/

namespace Canon.LinkDiagram

open SlicedTangle

/-- Links of diagrams with isotopic values are isotopic. -/
theorem Represents.isIsotopic_of_plainIsotopic {D D' : LinkDiagram} {L L' : Link}
    (hD : D.Represents L) (hD' : D'.Represents L') {v v' : CodeValue.Word} (hv : D.HasValue v)
    (hv' : D'.HasValue v') (h : PlainIsotopic [] [] v v') : L.IsIsotopic L' := by
  obtain ⟨n, β, hL⟩ := L.exists_closure
  obtain ⟨m, β', hL'⟩ := L'.exists_closure
  obtain ⟨w, rfl, hw⟩ := id hL
  obtain ⟨w', rfl, hw'⟩ := id hL'
  obtain ⟨u, hu, i⟩ := w.exists_hasValue_closureDiagram
  obtain ⟨u', hu', j⟩ := w'.exists_hasValue_closureDiagram
  have k := HasValue.of_reidemeisterEquiv hw.isPlanar hD.isPlanar
    (hw.reidemeisterEquiv hD L.isIsotopic_refl) hu hv
  have k' := HasValue.of_reidemeisterEquiv hD'.isPlanar hw'.isPlanar
    (hD'.reidemeisterEquiv hw' L'.isIsotopic_refl) hv' hu'
  have hM := TracedBraid.value_markov (i.trans (k.trans (h.trans (k'.trans j.symm))))
  rw [TracedBraid.value_closureSlices_eq, TracedBraid.value_closureSlices_eq] at hM
  exact BraidGroup.MarkovEquivalent.isIsotopic hM hL hL'

end Canon.LinkDiagram
