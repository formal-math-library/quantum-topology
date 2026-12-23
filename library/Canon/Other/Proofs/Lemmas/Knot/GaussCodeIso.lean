import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles

/-!
# Isomorphism of codes and Gauss diagrams

A code is recovered from its Gauss diagram, so two codes are isomorphic exactly when their Gauss
diagrams are.
-/

namespace Canon

/-- A code is the one defined by its Gauss diagram. -/
theorem LinkDiagram.isIso_toLinkDiagram_gaussDiagram (D : LinkDiagram) :
    D.gaussDiagram.toLinkDiagram.IsIso D := by
  refine ⟨rfl, Equiv.refl _, fun _ => rfl, fun x => ?_⟩
  show D.gaussDiagram.edgeFun x = D.edge x
  rcases D.gaussDiagram.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [Canon.GaussDiagram.edgeFun_inEnd]
    exact (D.edge_inSlot v.1 v.2).symm
  · rw [Canon.GaussDiagram.edgeFun_outEnd]
    exact (D.edge_outSlot v.1 v.2).symm

/-- Isomorphic codes have the same Gauss diagram. -/
theorem LinkDiagram.IsIso.gaussDiagram {D D' : LinkDiagram} (h : D.IsIso D') :
    D.gaussDiagram.IsIso D'.gaussDiagram := by
  obtain ⟨hf, e, hs, he⟩ := h
  refine ⟨hf, e, hs, fun p => ?_⟩
  obtain ⟨c, b⟩ := p
  show D'.visitOfSlot (D'.edge (e c, D'.outSlot (e c) b)) =
    Prod.map e id (D.visitOfSlot (D.edge (c, D.outSlot c b)))
  have ho : D'.outSlot (e c) b = D.outSlot c b := by
    show (if b then (if D'.isPositive (e c) then 1 else 3) else 2) = _
    exact (hs c).symm ▸ rfl
  rw [ho]
  exact congrArg D'.visitOfSlot (he (c, D.outSlot c b)).symm

/-- Homeomorphic Gauss diagrams define isomorphic codes. -/
theorem GaussDiagram.IsIso.toLinkDiagram {G G' : GaussDiagram} (h : G.IsIso G') :
    G.toLinkDiagram.IsIso G'.toLinkDiagram := by
  obtain ⟨hf, e, hs, hn⟩ := h
  refine ⟨hf, e, hs, fun x => ?_⟩
  have hn' : ∀ v, G'.next.symm (Prod.map e id v) = Prod.map e id (G.next.symm v) := fun v => by
    rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
  have hi : ∀ v, G'.inEnd (Prod.map e id v) = Prod.map e id (G.inEnd v) := fun v => by
    simp [GaussDiagram.inEnd, hs]
  have ho : ∀ v, G'.outEnd (Prod.map e id v) = Prod.map e id (G.outEnd v) := fun v => by
    simp [GaussDiagram.outEnd, hs]
  show Prod.map e id (G.edgeFun x) = G'.edgeFun (Prod.map e id x)
  rcases G.eq_inEnd_or_outEnd x with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [← hi, GaussDiagram.edgeFun_inEnd, GaussDiagram.edgeFun_inEnd, hn', ho]
  · rw [← ho, GaussDiagram.edgeFun_outEnd, GaussDiagram.edgeFun_outEnd, hn, hi]

/-- Two codes are isomorphic exactly when their Gauss diagrams are homeomorphic. -/
theorem LinkDiagram.isIso_iff_gaussDiagram {D D' : LinkDiagram} :
    D.IsIso D' ↔ D.gaussDiagram.IsIso D'.gaussDiagram :=
  ⟨fun h => h.gaussDiagram, fun h =>
    ((LinkDiagram.IsIso.symm D.isIso_toLinkDiagram_gaussDiagram).trans h.toLinkDiagram).trans
      D'.isIso_toLinkDiagram_gaussDiagram⟩

end Canon
