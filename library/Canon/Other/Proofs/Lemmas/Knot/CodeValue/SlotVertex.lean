import Canon.Other.Proofs.Lemmas.Knot.CodeValue.MoveWords
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Confluence

/-!
# The vertex of a crossing seen from any of its slots

The four ways to read a crossing clockwise give one class of vertices.
-/

namespace Canon

namespace SlicedTangle

/-- The crossing with its lower ends bent outwards, turned once, is the crossing with both lower
ends bent up to the right. -/
theorem wordIsotopic_turn_crossing {κ : Type} (x y : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := NoCoupon κ) [] [y, x, y.flip, x.flip]
      [⟨[], .cup x, []⟩, ⟨[x], .cup x.flip, [x.flip]⟩, ⟨[x, x.flip, x], .cup y, [x.flip]⟩,
        ⟨[x, x.flip], .crossing x y o, [y.flip, x.flip]⟩, ⟨[], .cap x, [y, x, y.flip, x.flip]⟩]
      (crossingWord x y o) := by
  have hcap : IsPath (Coupon := NoCoupon κ) [x, x.flip] [⟨[], .cap x, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (((wordIsotopic_comm (Coupon := NoCoupon κ) hcap (s' := [x, y]) (t' := [y, x])
    (v := [⟨[], .crossing x y o, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.whisker []
    [y.flip, x.flip]).cast (s' := [x, x.flip, x, y, y.flip, x.flip])
    (t' := [y, x, y.flip, x.flip]) (by simp) (by simp)).appendLeft (u := [])
    (v := [⟨[], .cup x, []⟩, ⟨[x], .cup x.flip, [x.flip]⟩, ⟨[x, x.flip, x], .cup y, [x.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := (((wordIsotopic_comm (Coupon := NoCoupon κ) hcap (s' := []) (t' := [y, y.flip])
    (v := [⟨[], .cup y, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) [x]).symm.whisker []
    [x.flip]).cast (s' := [x, x.flip, x, x.flip]) (t' := [x, y, y.flip, x.flip]) (by simp)
    (by simp)).appendLeft (u := [])
    (v := [⟨[], .cup x, []⟩, ⟨[x], .cup x.flip, [x.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [y, x, y.flip, x.flip]) (v := [⟨[], .crossing x y o, [y.flip, x.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) x [] [x.flip]).appendLeft
    (u := []) (v := [⟨[], .cup x, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [y, x, y.flip, x.flip])
    (v := [⟨[x], .cup y, [x.flip]⟩, ⟨[], .crossing x y o, [y.flip, x.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append] at h₁ h₂ h₃
  simp only [crossingWord, cupsWord, List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.cons_append]
  exact h₁.trans (h₂.trans h₃)

end SlicedTangle

namespace LinkDiagram

open SlicedTangle CodeValue

variable (D : LinkDiagram) {κ : Type} [D.Colouring κ] (c : Fin D.numCrossings)

/-- The vertex of a crossing read clockwise from the slot `k`. -/
def slotVertex (k : Fin 4) : Vertex D.slotEnd where
  slots := [(c, k), (c, k + 3), (c, k + 2), (c, k + 1)]
  word := D.slotWord c k
  isPath := by simpa using D.isPath_slotWord c k

theorem cls_slotVertex_add_three (k : Fin 4) :
    (D.slotVertex c (k + 3)).cls = (D.slotVertex c k).cls := by
  refine ((Quotient.sound (Vertex.rot_turn (D.slotVertex c k) [(c, k)]
    [(c, k + 3), (c, k + 2), (c, k + 1)] rfl)).trans (Vertex.Iso.cls_eq ?_)).symm
  refine ⟨?_, ?_⟩
  · show [(c, k + 3), (c, k + 2), (c, k + 1), (c, k)] =
      [(c, k + 3), (c, k + 3 + 3), (c, k + 3 + 2), (c, k + 3 + 1)]
    have : ∀ j : Fin 4, j + 3 + 3 = j + 2 ∧ j + 3 + 2 = j + 1 ∧ j + 3 + 1 = j := by decide
    rw [(this k).1, (this k).2.1, (this k).2.2]
  · have h := (D.wordIsotopic_slotWord_turn c k).plain
    simpa [Vertex.turn, slotVertex, D.slotEnd_opposite, dualEnds, cupsWord, capsWord,
      Slice.whisker, Function.comp_def] using h

theorem cls_slotVertex_eq (k : Fin 4) : (D.slotVertex c k).cls = (D.slotVertex c 2).cls := by
  have h₀ := D.cls_slotVertex_add_three c 0
  have h₁ := D.cls_slotVertex_add_three c 1
  have h₂ := D.cls_slotVertex_add_three c 2
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  · exact h₁.trans h₂
  · exact h₂
  · rfl
  · exact h₀.trans (h₁.trans h₂)

/-- The vertex of a crossing is the one seen from any of its slots. -/
theorem cls_crossingVertex (k : Fin 4) :
    (D.crossingVertex c).cls = (D.slotVertex c k).cls := by
  have h : ∀ (k₀ : Fin 4) (a : Fin D.numCrossings × Fin 4) (B : List (Fin D.numCrossings × Fin 4))
      (hs : D.crossingSlots c = [a] ++ B), B ++ [a] = (D.slotVertex c k₀).slots →
      D.slotEnd (c, k₀) = (D.rightColour c, true) →
      D.slotEnd (c, k₀ + 3) = (D.leftColour c, true) →
      ((k₀ : ℕ) % 2 == 0) = D.isPositive c →
      (D.crossingVertex c).cls = (D.slotVertex c k).cls := by
    intro k₀ a B hs hB h₀ h₃ ho
    have hm := D.map_crossingSlots c
    rw [hs, List.map_append, List.map_cons, List.map_nil, List.singleton_append,
      List.cons.injEq] at hm
    rw [D.cls_slotVertex_eq c k, ← D.cls_slotVertex_eq c k₀]
    refine (Quotient.sound (Vertex.rot_turn (D.crossingVertex c) [a] B hs)).trans
      (Vertex.Iso.cls_eq ⟨hB, ?_⟩)
    have hw := (wordIsotopic_turn_crossing (D.leftColour c, true) (D.rightColour c, true)
      (D.isPositive c)).plain
    simpa [Vertex.turn, crossingVertex, slotVertex, slotWord, h₀, h₃, ho, hm.1, hm.2, dualEnds,
      cupsWord, capsWord, Slice.whisker, TangleEnd.flip] using hw
  cases hp : D.isPositive c
  · refine h 3 (c, 0) [(c, 3), (c, 2), (c, 1)] (by simp [crossingSlots, hp]) ?_ ?_ ?_ ?_ <;>
      simp [slotVertex, slotEnd, isOutgoing, rightColour, leftColour, hp,
        show D.colour (c, 2) = D.colour (c, 0) from D.colour_opposite c 0]
  · refine h 2 (c, 3) [(c, 2), (c, 1), (c, 0)] (by simp [crossingSlots, hp]) ?_ ?_ ?_ ?_ <;>
      simp [slotVertex, slotEnd, isOutgoing, rightColour, leftColour, hp,
        show D.colour (c, 3) = D.colour (c, 1) from D.colour_opposite c 1]

end LinkDiagram

end Canon
