import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CarterSurface
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CellularUnique
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Destabilisation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isomorphism
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationFirst
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationSecond
import Canon.Other.Proofs.Lemmas.Knot.Virtual.MoveRealisationThird

/-!
# Links with virtually equivalent Gauss diagrams are stably equivalent

Every link with a given Gauss diagram destabilises to a cellular one, which is determined by the
diagram. A step between two Gauss diagrams is an isotopy of the cellular link of the first.
-/

noncomputable section

namespace Canon.LinkInThickenedSurface

variable {L L' : LinkInThickenedSurface}

/-- Isomorphic pairs are stably equivalent. -/
theorem IsIsomorphic.isStablyEquivalent (h : L.IsIsomorphic L') : L.IsStablyEquivalent L' :=
  .rel _ _ (Or.inr (Or.inl h))

/-- Each pair with a Gauss diagram is stably equivalent to a cellular one with the same
diagram. -/
theorem exists_isStablyEquivalent_isCellular (L : LinkInThickenedSurface) {G : GaussDiagram}
    (hG : G.IsGaussDiagramOf L.link) :
    ∃ L', L.IsStablyEquivalent L' ∧ L'.link.IsCellular ∧ G.IsGaussDiagramOf L'.link := by
  induction hn : L.descent using Nat.strong_induction_on generalizing L with | _ n ih =>
  by_cases hc : L.link.IsCellular
  · exact ⟨L, .refl _, hc, hG⟩
  obtain ⟨L₁, hd, hG₁⟩ := L.exists_isDestabilisation_of_not_isCellular G hG hc
  obtain ⟨L', hs, hc', hG'⟩ := ih _ (hn ▸ hd.descent_lt) L₁ hG₁ rfl
  exact ⟨L', .trans _ _ _ (.rel _ _ (Or.inr (Or.inr hd))) hs, hc', hG'⟩

/-- Links with virtually equivalent Gauss diagrams are stably equivalent. -/
theorem isStablyEquivalent_of_isVirtuallyEquivalent
    {G G' : GaussDiagram} (h : G.IsVirtuallyEquivalent G') (hL : G.IsGaussDiagramOf L.link)
    (hL' : G'.IsGaussDiagramOf L'.link) : L.IsStablyEquivalent L' := by
  have same : ∀ {L L' : LinkInThickenedSurface} {G G' : GaussDiagram},
      G.IsGaussDiagramOf L.link → G'.IsGaussDiagramOf L'.link → G.IsIso G' →
        L.IsStablyEquivalent L' := by
    intro L L' G G' hL hL' hi
    obtain ⟨L₁, hs₁, hc₁, hG₁⟩ := L.exists_isStablyEquivalent_isCellular hL
    obtain ⟨L₂, hs₂, hc₂, hG₂⟩ := L'.exists_isStablyEquivalent_isCellular hL'
    exact .trans _ _ _ hs₁ (.trans _ _ _
      (isIsomorphic_of_isCellular L₁ L₂ G G' hG₁ hG₂ hi hc₁ hc₂).isStablyEquivalent
      (.symm _ _ hs₂))
  induction h generalizing L L' with
  | rel x y hxy =>
    rcases hxy with hi | hmove
    · exact same hL hL' hi
    obtain ⟨L₁, hs, hc, hx⟩ := L.exists_isStablyEquivalent_isCellular hL
    obtain ⟨M, hiso, hy⟩ : ∃ M, L₁.link.IsIsotopic M ∧ y.IsGaussDiagramOf M :=
      hmove.elim (hx.exists_isotopic_of_firstMove hc) fun h =>
        h.elim (hx.exists_isotopic_of_secondMove hc) (hx.exists_isotopic_of_thirdMove hc)
    exact .trans _ _ _ hs (.trans _ _ _ (L₁.isIsomorphic_replaceLink hiso).isStablyEquivalent
      (same (L := L₁.replaceLink M hiso) hy hL' y.isIso_refl))
  | refl x => exact same hL hL' x.isIso_refl
  | symm x y _ ih => exact .symm _ _ (ih hL' hL)
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨K, hK⟩ := y.exists_linkInThickenedSurface
    exact .trans _ _ _ (ih₁ hL hK) (ih₂ hK hL')

end Canon.LinkInThickenedSurface
