import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Alexander
import Canon.Other.Proofs.Lemmas.Braid.Markov.Theorem
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique

/-!
# Reidemeister equivalent diagrams represent isotopic links

A planar code does not fix a picture in the plane, so this is not read off from the moves.
Instead both links are braided: their closure diagrams are Reidemeister equivalent, so the braids
are Markov equivalent, and closures of Markov equivalent braids are isotopic.
-/

namespace Canon.LinkDiagram

/-- Links represented by Reidemeister equivalent diagrams are isotopic. -/
theorem ReidemeisterEquiv.isIsotopic_of_represents {D D' : LinkDiagram} {L L' : Link}
    (h : D.ReidemeisterEquiv D') (hD : D.Represents L) (hD' : D'.Represents L') :
    L.IsIsotopic L' := by
  obtain ⟨n, β, hL⟩ := L.exists_closure
  obtain ⟨m, β', hL'⟩ := L'.exists_closure
  obtain ⟨w, rfl, hw⟩ := id hL
  obtain ⟨w', rfl, hw'⟩ := id hL'
  have hR : w.closureDiagram.ReidemeisterEquiv w'.closureDiagram :=
    .trans _ _ _ (hw.reidemeisterEquiv hD L.isIsotopic_refl)
      (.trans _ _ _ h (hD'.reidemeisterEquiv hw' L'.isIsotopic_refl))
  obtain ⟨M, -, hM⟩ := hw
  obtain ⟨M', -, hM'⟩ := hw'
  exact (BraidGroup.markovEquivalent_of_reidemeisterEquiv hM.isPlanar hM'.isPlanar hR).isIsotopic
    hL hL'

/-- A code determines the links that it represents up to isotopy. -/
theorem Represents.isIsotopic {D : LinkDiagram} {L L' : Link} (hD : D.Represents L)
    (hD' : D.Represents L') : L.IsIsotopic L' :=
  ReidemeisterEquiv.isIsotopic_of_represents (.refl D) hD hD'

end Canon.LinkDiagram
