import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Braided
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy

/-!
# Alexander's theorem with labels

Every oriented framed link is the closure of a braid, with some labelling of the positions by the
components.
-/

namespace Canon.BraidGroup

/-- Every framed link is a labelled closure of a braid. -/
lemma exists_isLabelledClosure (F : SpatialFramedLink) :
    ∃ (n : ℕ) (β : BraidGroup n) (f : Fin n → Fin F.numComponents), IsLabelledClosure β F f := by
  obtain ⟨L, hL, hb⟩ := F.toLink.exists_isIsotopic_isBraided
  obtain ⟨G, rfl, hFG⟩ := F.exists_isIsotopic_toLink_eq hL
  obtain ⟨M, hMb, hMg, hGM⟩ := BraidTwist.exists_isIsotopic_blackboard hb
  obtain ⟨n, w, hw⟩ := hMb.exists_closureDiagram_isProjectionOf hMg
  exact ⟨n, ofWord w, isFramedClosure_iff_exists_isLabelledClosure.1
    ⟨w, rfl, M, hw, (hFG.trans hGM).symm⟩⟩

end Canon.BraidGroup
