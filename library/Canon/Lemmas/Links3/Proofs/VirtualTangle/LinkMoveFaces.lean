import Canon.Lemmas.Links3.Proofs.Virtual.VirtualCode
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Published3.VirtualTangle.MoveFaces

/-!
# Kinks, bigons and triangles of the codes of link diagrams

The code of a link diagram `Canon.UnorientedDiagram` is the code of a virtual tangle diagram without
ends, and names a corner of a face by one of its two slots. Its kinks, bigons and triangles are the
official ones.

## Main results

* `Published3.Links.LinkMoveFaces.isKink_iff`: kinks.
* `Published3.Links.LinkMoveFaces.isBigon_iff`: bigons.
* `Published3.Links.LinkMoveFaces.isTriangle_iff`: triangles.
-/

namespace Published3.Links.LinkMoveFaces

open VirtualStates VirtualTangleCode

variable (D : Canon.UnorientedDiagram)

/-- The sides of the faces of the code of a link diagram. -/
theorem isSide_iff (c d : Fin D.numCrossings) (s t : Fin 4) :
    (ofCode (closedTangle D)).IsSide ⟨c, s⟩ ⟨d, t⟩ ↔ D.edge (c, s + 1) = (d, t) :=
  (Eq.congr_left (pair_slotEquiv (closedTangle D) (.inl (c, s + 1)))).trans
    (((slotEquiv D.numCrossings 0).apply_eq_iff_eq (y := .inl (d, t))).trans
      Sum.inl_injective.eq_iff)

/-- Edges join their slots in both directions. -/
theorem edge_eq_iff {x y : Fin D.numCrossings × Fin 4} : D.edge x = y ↔ D.edge y = x :=
  ⟨fun h => h ▸ D.edge_edge x, fun h => h ▸ D.edge_edge y⟩

/-- Whether a slot lies on the over strand. -/
theorem isOver_eq (c : Fin D.numCrossings) (s : Fin 4) :
    (ofCode (closedTangle D)).isOver ⟨c, s⟩ = decide ((s : ℕ) % 2 = 1) := by
  revert s
  change ∀ s : Fin 4, (decide (s = 1 ∨ s = 3) == true) = _
  decide

/-- **Kinks.** -/
theorem isKink_iff (c : Fin D.numCrossings) (s : Fin 4) :
    D.IsKink c s ↔ (ofCode (closedTangle D)).IsKink ⟨c, s⟩ :=
  (edge_eq_iff D).trans (isSide_iff D c c s s).symm

/-- **Bigons.** -/
theorem isBigon_iff (c d : Fin D.numCrossings) (s t : Fin 4) :
    D.IsBigon c d s t ↔ (ofCode (closedTangle D)).IsBigon ⟨c, s + 3⟩ ⟨d, t⟩ := by
  have hs : s + 3 + 1 = s := by omega
  rw [VirtualTangleDiagram.IsBigon, isSide_iff, isSide_iff, VirtualTangleDiagram.rot, isOver_eq,
    isOver_eq, hs, decide_eq_decide, Canon.UnorientedDiagram.IsBigon,
    edge_eq_iff D (x := (d, t + 1))]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  omega

/-- **Triangles.** -/
theorem isTriangle_iff (a b c : Fin D.numCrossings) (s t u : Fin 4) :
    D.IsTriangle a b c s t u ↔
      (ofCode (closedTangle D)).IsTriangle ⟨a, s + 3⟩ ⟨b, t⟩ ⟨c, u⟩ := by
  have hs : s + 3 + 1 = s := by omega
  rw [VirtualTangleDiagram.IsTriangle, isSide_iff, isSide_iff, isSide_iff,
    VirtualTangleDiagram.rot, isOver_eq, isOver_eq, hs, decide_eq_true_eq, decide_eq_true_eq,
    Canon.UnorientedDiagram.IsTriangle]
  tauto

end Published3.Links.LinkMoveFaces
