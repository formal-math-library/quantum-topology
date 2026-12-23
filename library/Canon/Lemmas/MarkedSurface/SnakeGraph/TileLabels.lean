/-
The labels of the sides of the tiles of a snake graph.
-/
import Canon.MarkedSurface.SnakeGraph.Graph

/-!
# The labels of the tiles of a snake graph

A tile is glued from the two triangles at a crossed arc, and its sides are labelled by the arcs and
boundary segments on which the other sides of the triangles lie.  An edge shared by two tiles is the
third side of the triangle that they have in common, so both tiles give it the same label.

## Main results

* `MarkedSurface.CrossingPath.existsUnique_isTileEdge`: each side of a tile is one edge.
* `MarkedSurface.CrossingPath.edgeLabel_of_isTileEdge`: its label is read off that tile.
-/

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- Each side of a tile is exactly one edge of the snake graph. -/
theorem existsUnique_isTileEdge (j : Fin d) (i : Fin 4) : ∃! e, c.IsTileEdge j i e := by
  by_cases h : ∀ j' : Fin d, (j' : ℕ) + 1 = j → i ≠ c.sharedIn j' j
  · refine ⟨⟨(j, i), h⟩, Or.inl rfl, fun e he => ?_⟩
    obtain he | ⟨h1, h2, -⟩ := he
    · exact Subtype.ext he
    · exact absurd h2 (h _ h1)
  · push Not at h
    obtain ⟨j', hj, rfl⟩ := h
    have hne : ∀ t : Fin d, c.sharedOut j' j ≠ c.sharedIn t j' := fun t => by
      unfold sharedOut sharedIn
      split_ifs <;> decide
    refine ⟨⟨(j', c.sharedOut j' j), fun t _ => hne t⟩, Or.inr ⟨hj, rfl, rfl⟩, fun e he => ?_⟩
    obtain ⟨e, he'⟩ := e
    obtain rfl | ⟨h1, -, h2⟩ := he
    · exact absurd rfl (he' j' hj)
    · obtain rfl : e.1 = j' := Fin.ext (Nat.succ_injective (h1.trans hj.symm))
      exact Subtype.ext (Prod.ext rfl h2)

/-- **An edge of the snake graph has the label that each of its tiles gives it**: the arc or
boundary segment of the side of a triangle which the edge is. -/
theorem edgeLabel_of_isTileEdge {j : Fin d} {i : Fin 4} {e : c.SnakeEdge}
    (h : c.IsTileEdge j i e) :
    c.edgeLabel e = ![side (c.face j.castSucc) (c.exit j + 1),
      side (c.face j.castSucc) (c.exit j + 2), side (c.face j.succ) (c.entry j + 1),
      side (c.face j.succ) (c.entry j + 2)] i := by
  obtain h | ⟨h1, h2, h3⟩ := h
  · rw [edgeLabel, h]
  · have hf : c.face e.1.1.succ = c.face j.castSucc := congrArg c.face (Fin.ext h1)
    have hne := c.entry_ne_exit e.1.1 j h1
    have key : ∀ a b : Fin 3, a ≠ b → b ≠ a + 1 → b + 2 = a + 1 := by decide
    rw [edgeLabel, h2, h3, sharedOut, sharedIn, hf]
    split_ifs with h
    · simp [h, add_assoc]
    · simp [key _ _ hne h]

end MarkedSurface.CrossingPath
