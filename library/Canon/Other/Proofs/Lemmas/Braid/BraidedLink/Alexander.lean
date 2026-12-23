import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Braid.FramedClosure
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Framing
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Braided
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy

/-!
# Alexander's theorem

A link, and a framed link, is isotopic to the closure of a braid.
-/

namespace Canon

open GeneralPosition in
/-- A link is isotopic to one in general position that is braided about the axis. -/
theorem Link.exists_isIsotopic_isBraided_isGeneric (L : Link) :
    ∃ M : Link, L.IsIsotopic M ∧ M.IsBraided ∧ M.IsGeneric := by
  obtain ⟨L', hL, hb⟩ := L.exists_isIsotopic_isBraided
  obtain ⟨r, hr, hball⟩ := BraidTwist.exists_ball_isBraided hb
  obtain ⟨v, hv, hgen⟩ :=
    exists_mem_isGeneric_shearLink L' Metric.isOpen_ball (Metric.nonempty_ball.2 hr)
  exact ⟨_, hL.trans (isIsotopic_shearLink L' v), hball v hv, hgen⟩

/-- A link has a braid whose closure it is. -/
theorem Link.exists_closure (L : Link) : ∃ (n : ℕ) (β : BraidGroup n), β.IsClosure L := by
  obtain ⟨M, hLM, hb, hgen⟩ := L.exists_isIsotopic_isBraided_isGeneric
  obtain ⟨n, w, hw⟩ := hb.exists_closureDiagram_isProjectionOf hgen
  exact ⟨n, BraidGroup.ofWord w, w, rfl, M, hLM, hw⟩

/-- A framed link has a braid whose blackboard-framed closure it is. -/
theorem SpatialFramedLink.exists_framedClosure (F : SpatialFramedLink) :
    ∃ (n : ℕ) (β : BraidGroup n), β.IsFramedClosure F := by
  obtain ⟨L, hL, hb⟩ := F.toLink.exists_isIsotopic_isBraided
  obtain ⟨G, rfl, hFG⟩ := F.exists_isIsotopic_toLink_eq hL
  obtain ⟨M, hMb, hMg, hGM⟩ := BraidTwist.exists_isIsotopic_blackboard hb
  obtain ⟨n, w, hw⟩ := hMb.exists_closureDiagram_isProjectionOf hMg
  exact ⟨n, BraidGroup.ofWord w, w, rfl, M, hw, (hFG.trans hGM).symm⟩

end Canon
