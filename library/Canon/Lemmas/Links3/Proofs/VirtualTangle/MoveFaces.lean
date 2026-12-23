import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Knot.Tangle.CodeMoves
import Canon.Published3.VirtualTangle.MoveFaces

/-!
# The faces of the Reidemeister moves, on codes and on diagrams of virtual tangles

The faces at which a Reidemeister move applies are a monogon, a bigon and a triangle. On a code they
are given by the slots from which their sides leave; on a record by the corners between the sides.
The side that leaves a corner starts at the slot after it.

## Main results

* `Published3.Links.VirtualTangleCode.isKink_iff`: the faces with one side.
* `Published3.Links.VirtualTangleCode.isBigon_iff`: the faces with two sides.
* `Published3.Links.VirtualTangleCode.isTriangle_iff`: the faces with three sides.
-/

namespace Published3.Links.VirtualTangleCode

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b)

/-- The sides of the faces are the edges of the code. -/
theorem isSide_iff (c d : Fin D.numCrossings) (p q : Fin 4) :
    (ofCode D).IsSide ⟨c, p⟩ ⟨d, q⟩ ↔ D.edge (.inl (c, p + 1)) = .inl (d, q) := by
  have h := pair_slotEquiv D (.inl (c, p + 1))
  exact (Eq.congr_left h).trans ((slotEquiv D.numCrossings b).apply_eq_iff_eq (y := .inl (d, q)))

/-- The slots of the upper strand of a crossing are the odd ones. -/
theorem isOver_eq (c : Fin D.numCrossings) (p : Fin 4) :
    (ofCode D).isOver ⟨c, p⟩ = decide ((p : ℕ) % 2 = 1) := by
  have h : ∀ p : Fin 4, (decide (p = 1 ∨ p = 3) == true) = decide ((p : ℕ) % 2 = 1) := by decide
  exact h p

/-- **Kinks.** An edge of a code joins the slot `s` of a crossing to the next one exactly when the
record has a kink at the corner between them. -/
theorem isKink_iff (c : Fin D.numCrossings) (s : Fin 4) :
    (ofCode D).IsKink ⟨c, s⟩ ↔ D.IsKink c s :=
  (isSide_iff D c c s s).trans
    ⟨fun h => by rw [Canon.UnorientedVirtualTangleDiagram.IsKink, ← h, D.edge_edge],
      fun h => by rw [← h, D.edge_edge]⟩

/-- The side that leaves the corner before the slot `s` starts at this slot. -/
theorem isSide_add_three_iff (c d : Fin D.numCrossings) (s q : Fin 4) :
    (ofCode D).IsSide ⟨c, s + 3⟩ ⟨d, q⟩ ↔ D.edge (.inl (c, s)) = .inl (d, q) := by
  have h : ∀ s : Fin 4, s + 3 + 1 = s := by decide
  rw [isSide_iff, h]

/-- **Bigons.** A bigon of a code whose sides leave the crossing `c` at the slots `s` and `s + 3` is
a bigon of the record with a corner between these two slots. -/
theorem isBigon_iff (c d : Fin D.numCrossings) (s t : Fin 4) :
    (ofCode D).IsBigon ⟨c, s + 3⟩ ⟨d, t⟩ ↔ D.IsBigon c d s t := by
  have h : ∀ s t : Fin 4, decide ((((s + 3 + 1 : Fin 4) : ℕ) % 2) = 1) = decide ((t : ℕ) % 2 = 1) ↔
      (s : ℕ) % 2 = (t : ℕ) % 2 := by decide
  refine and_congr_right' (and_congr (isSide_add_three_iff D c d s t) (and_congr ?_ ?_))
  · rw [isSide_iff]
    exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [← h, D.edge_edge]⟩
  · exact (Eq.congr (isOver_eq D c _) (isOver_eq D d t)).trans (h s t)

/-- **Triangles.** A triangle of a code whose upper side leaves the crossing `a` at the slot `s` is
a triangle of the record whose first corner lies before this slot. -/
theorem isTriangle_iff (a e c : Fin D.numCrossings) (s t u : Fin 4) :
    (ofCode D).IsTriangle ⟨a, s + 3⟩ ⟨e, t⟩ ⟨c, u⟩ ↔ D.IsTriangle a e c s t u := by
  have h : ∀ s : Fin 4, decide ((((s + 3 + 1 : Fin 4) : ℕ) % 2) = 1) = true ↔ (s : ℕ) % 2 = 1 := by
    decide
  have h₁ : (ofCode D).isOver ((ofCode D).rot ⟨a, s + 3⟩) = true ↔ (s : ℕ) % 2 = 1 :=
    (Eq.congr_left (isOver_eq D a _)).trans (h s)
  have h₂ : (ofCode D).isOver ⟨e, t⟩ = true ↔ (t : ℕ) % 2 = 1 :=
    (Eq.congr_left (isOver_eq D e t)).trans decide_eq_true_iff
  rw [VirtualTangleDiagram.IsTriangle, Canon.UnorientedVirtualTangleDiagram.IsTriangle,
    isSide_add_three_iff, isSide_iff, isSide_iff, h₁, h₂]
  simp only [and_assoc]
  exact Iff.rfl

end Published3.Links.VirtualTangleCode
