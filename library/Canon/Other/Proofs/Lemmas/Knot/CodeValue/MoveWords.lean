import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turnable

/-!
# Words of crossings and of the three moves

A crossing with all four ends on the top line, read from any of them, and the identities of words
that stand behind the three moves.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u} {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}

open Generator


/-- Two strands cross and cross back. -/
theorem wordIsotopic_crossingPair (a b : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := NoCoupon κ) [a, b] [a, b]
      [⟨[], crossing a b o, []⟩, ⟨[], crossing b a !o, []⟩] [] :=
  .of_move (Or.inl (.crossingPair a b o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl

/-- The crossing of `x` from the lower left and `y` from the lower right, with its two lower ends
bent up to the right. -/
def crossingWord (x y : TangleEnd κ) (o : Bool) : List (Slice κ (NoCoupon κ)) :=
  cupsWord [x, y] ++ [⟨[], crossing x y o, [y.flip, x.flip]⟩]

theorem isPath_crossingWord (x y : TangleEnd κ) (o : Bool) :
    IsPath [] (crossingWord x y o) [y, x, y.flip, x.flip] := by
  simp [crossingWord, cupsWord, IsPath, Slice.whisker, Slice.src, Slice.tgt, Generator.src,
    Generator.tgt]

/-- A crossing turned by one end is a crossing again. -/
theorem wordIsotopic_crossingWord_turn (x y : TangleEnd κ) (o : Bool) :
    WordIsotopic [] [x, y.flip, x.flip, y]
      (⟨[], cup y.flip, []⟩ :: (crossingWord x y o).map (Slice.whisker · [y.flip] [y]) ++
        [⟨[], cap y.flip, [x, y.flip, x.flip, y]⟩])
      (crossingWord y.flip x !o) := by
  have h₁ := ((wordIsotopic_crossing_cap (Coupon := NoCoupon κ) y.flip x !o).symm.whisker []
    [y.flip, x.flip, y]).cast (s' := [y.flip, x, y, y.flip, x.flip, y])
    (t' := [x, y.flip, x.flip, y]) (by simp) (by simp) |>.appendLeft (u := [])
    (v := [⟨[], cup y.flip, []⟩, ⟨[y.flip], cup x, [y]⟩, ⟨[y.flip, x], cup y, [x.flip, y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [y.flip, x]) (t := [x, y.flip])
    (w := [⟨[], crossing y.flip x !o, []⟩]) (s' := []) (t' := [y, y.flip])
    (v := [⟨[], cup y, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.whisker []
    [x.flip, y]).cast (s' := [y.flip, x, x.flip, y]) (t' := [x, y.flip, y, y.flip, x.flip, y])
    (by simp) (by simp) |>.appendLeft (u := [])
    (v := [⟨[], cup y.flip, []⟩, ⟨[y.flip], cup x, [y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [x, y.flip, x.flip, y]) (v := [⟨[x], cap y.flip, [y.flip, x.flip, y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) y.flip [x] [x.flip, y]).appendLeft
    (u := []) (v := [⟨[], cup y.flip, []⟩, ⟨[y.flip], cup x, [y]⟩,
      ⟨[], crossing y.flip x !o, [x.flip, y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip, Bool.not_not] at h₁ h₂ h₃
  simp only [crossingWord, cupsWord, List.map_cons, List.map_nil, Slice.whisker,
    List.nil_append, List.cons_append, TangleEnd.flip_flip]
  exact h₁.trans (h₂.trans h₃)

/-- A crossing with two neighbouring ends closed up is a strand. -/
theorem plainIsotopic_curlWord (x : TangleEnd κ) (o : Bool) :
    PlainIsotopic [] [x, x.flip]
      (crossingWord x x o ++ [⟨[x], cap x, [x.flip]⟩]) [⟨[], cup x, []⟩] := by
  have h := (PlainIsotopic.refl (s := []) (t := [x, x.flip])
    (w := [(⟨[], cup x, []⟩ : Slice κ (NoCoupon κ))])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).append
    (((PlainIsotopic.uncurl x o).whisker [] [x.flip]).cast (s' := [x, x.flip])
      (t' := [x, x.flip]) rfl rfl)
  simpa [crossingWord, cupsWord, Slice.whisker] using h

/-- Attaching a crossing along both its lower ends puts it on top of the two strands. -/
theorem wordIsotopic_crossingWord_glue (x y : TangleEnd κ) (o : Bool) :
    WordIsotopic [x, y] [y, x]
      ((crossingWord x y o).map (Slice.whisker · [] [x, y]) ++
        (capsWord (dualEnds [x, y])).map (Slice.whisker · [y, x] []))
      [⟨[], crossing x y o, []⟩] := by
  have h₁ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [x, y]) (t := [y, x])
    (w := [⟨[], crossing x y o, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (isPath_capsWord_dual (Coupon := NoCoupon κ) [x, y]) []).cast
    (s' := [x, y, y.flip, x.flip, x, y]) (t' := [y, x]) (by simp) (by simp)).appendLeft
    (u := [x, y]) (v := (cupsWord [x, y]).map (Slice.whisker · [] [x, y]))
    (by simpa using (isPath_cupsWord (Coupon := NoCoupon κ) [x, y]).whisker [] [x, y])
  have h₂ := (wordIsotopic_cups_caps_right (Coupon := NoCoupon κ) [x, y]).appendRight
    (u := [y, x]) (v := [⟨[], crossing x y o, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [cupsWord, capsWord, dualEnds_cons, dualEnds_nil, List.map_cons, List.map_nil,
    Slice.whisker, List.append_nil, List.nil_append, List.cons_append,
    TangleEnd.flip_flip] at h₁ h₂
  simp only [crossingWord, cupsWord, capsWord, dualEnds_cons, dualEnds_nil, List.map_cons,
    List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append, TangleEnd.flip_flip]
  exact h₁.trans h₂

/-- Attaching a crossing along one lower end brings in a new strand next to the old one. -/
theorem wordIsotopic_crossingWord_glue_one (x z : TangleEnd κ) (o : Bool) :
    WordIsotopic [x] [z, x, z.flip]
      ((crossingWord x z o).map (Slice.whisker · [] [x]) ++ [⟨[z, x, z.flip], cap x.flip, []⟩])
      [⟨[x], cup z, []⟩, ⟨[], crossing x z o, [z.flip]⟩] := by
  have h₁ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [x, z]) (t := [z, x])
    (w := [⟨[], crossing x z o, []⟩]) (s' := [x.flip, x]) (t' := []) (v := [⟨[], cap x.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) [z.flip]).cast
    (s' := [x, z, z.flip, x.flip, x]) (t' := [z, x, z.flip]) (by simp) (by simp)).appendLeft
    (u := [x]) (v := [⟨[], cup x, [x]⟩, ⟨[x], cup z, [x.flip, x]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₂ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := []) (t := [z, z.flip])
    (w := [⟨[], cup z, []⟩]) (s' := [x.flip, x]) (t' := []) (v := [⟨[], cap x.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).whisker [x] []).cast
    (s' := [x, x.flip, x]) (t' := [x, z, z.flip]) (by simp) (by simp) |>.appendLeft
    (u := [x]) (v := [⟨[], cup x, [x]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [z, x, z.flip]) (v := [⟨[], crossing x z o, [z.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h₃ := (wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) x [] []).appendRight
    (u := [z, x, z.flip]) (v := [⟨[x], cup z, []⟩, ⟨[], crossing x z o, [z.flip]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append] at h₁ h₂ h₃
  simp only [crossingWord, cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
    List.cons_append]
  exact h₁.trans (h₂.trans h₃)

/-- The third move with the strand from the lower left on top, for either height of the other
two. -/
theorem wordIsotopic_triangle (a b c : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := NoCoupon κ) [a, b, c] [c, b, a]
      [⟨[], crossing a b true, [c]⟩, ⟨[b], crossing a c true, []⟩, ⟨[], crossing b c o, [a]⟩]
      [⟨[a], crossing b c o, []⟩, ⟨[], crossing a c true, [b]⟩, ⟨[c], crossing a b true, []⟩] := by
  have tri (a b c : TangleEnd κ) : WordIsotopic (Coupon := NoCoupon κ) [a, b, c] [c, b, a]
      [⟨[], crossing a b true, [c]⟩, ⟨[b], crossing a c true, []⟩, ⟨[], crossing b c true, [a]⟩]
      [⟨[a], crossing b c true, []⟩, ⟨[], crossing a c true, [b]⟩,
        ⟨[c], crossing a b true, []⟩] :=
    .of_move (Or.inl (.triangle a b c))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  cases o
  · have h₀ := (tri a c b).appendLeft (u := [a, b, c]) (v := [⟨[a], crossing b c false, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
      (u := [c, b, a]) (v := [⟨[], crossing b c false, [a]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have h₁ := ((wordIsotopic_crossingPair b c false).whisker [a] []).cast (s' := [a, b, c])
      (t' := [a, b, c]) rfl rfl |>.appendRight (u := [c, b, a])
      (v := [⟨[], crossing a b true, [c]⟩, ⟨[b], crossing a c true, []⟩,
        ⟨[], crossing b c false, [a]⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    have h₂ := ((wordIsotopic_crossingPair c b true).whisker [] [a]).cast (s' := [c, b, a])
      (t' := [c, b, a]) rfl rfl |>.appendLeft (u := [a, b, c])
      (v := [⟨[a], crossing b c false, []⟩, ⟨[], crossing a c true, [b]⟩,
        ⟨[c], crossing a b true, []⟩])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
      List.nil_append, List.cons_append, Bool.not_false, Bool.not_true] at h₀ h₁ h₂
    exact h₁.symm.trans (h₀.symm.trans h₂)
  · exact tri a b c

/-- Two crossings that undo one another, with the lower ends bent up, are two strands. -/
theorem wordIsotopic_bigonWord (x y : TangleEnd κ) (o : Bool) :
    WordIsotopic [] [x, y, y.flip, x.flip]
      (crossingWord x y o ++ [⟨[], crossing y x !o, [y.flip, x.flip]⟩]) (cupsWord [x, y]) := by
  have h := ((wordIsotopic_crossingPair x y o).whisker [] [y.flip, x.flip]).cast
    (s' := [x, y, y.flip, x.flip]) (t' := [x, y, y.flip, x.flip]) rfl rfl |>.appendLeft (u := [])
    (v := cupsWord [x, y]) (by simpa using isPath_cupsWord (Coupon := NoCoupon κ) [x, y])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append] at h
  simpa only [crossingWord, List.append_assoc, List.cons_append, List.nil_append] using h

end Canon.SlicedTangle

namespace Canon.LinkDiagram

open SlicedTangle

variable (D : LinkDiagram) {κ : Type} [D.Colouring κ]

theorem slotEnd_edge (x : Fin D.numCrossings × Fin 4) :
    D.slotEnd (D.edge x) = (D.slotEnd x).flip :=
  D.codeEdges.flip x

theorem slotEnd_opposite (c : Fin D.numCrossings) (k : Fin 4) :
    D.slotEnd (c, k + 2) = (D.slotEnd (c, k)).flip :=
  Prod.ext (D.colour_opposite c k) (D.isOutgoing_opposite (c, k))

theorem slotEnd_add_one (c : Fin D.numCrossings) (k : Fin 4) :
    D.slotEnd (c, k + 1) = (D.slotEnd (c, k + 3)).flip := by
  rw [← D.slotEnd_opposite]
  exact congrArg (fun j => D.slotEnd (c, j)) (by revert k; decide)

/-- The word of the crossing `c` seen from the slot `k`: its ends are those of the slots `k`,
`k + 3`, `k + 2`, `k + 1`, that is, clockwise. -/
def slotWord (c : Fin D.numCrossings) (k : Fin 4) : List (Slice κ (NoCoupon κ)) :=
  crossingWord (D.slotEnd (c, k + 3)) (D.slotEnd (c, k)) ((k : ℕ) % 2 == 0)

theorem isPath_slotWord (c : Fin D.numCrossings) (k : Fin 4) :
    IsPath [] (D.slotWord c k)
      [D.slotEnd (c, k), D.slotEnd (c, k + 3), D.slotEnd (c, k + 2), D.slotEnd (c, k + 1)] := by
  rw [D.slotEnd_opposite, D.slotEnd_add_one]
  exact isPath_crossingWord _ _ _

/-- Turning the word of a crossing gives the word seen from the next slot clockwise. -/
theorem wordIsotopic_slotWord_turn (c : Fin D.numCrossings) (k : Fin 4) :
    WordIsotopic []
      [D.slotEnd (c, k + 3), D.slotEnd (c, k + 2), D.slotEnd (c, k + 1), D.slotEnd (c, k)]
      (⟨[], .cup (D.slotEnd (c, k + 2)), []⟩ ::
          (D.slotWord c k).map (Slice.whisker · [D.slotEnd (c, k + 2)] [D.slotEnd (c, k)]) ++
        [⟨[], .cap (D.slotEnd (c, k + 2)),
          [D.slotEnd (c, k + 3), D.slotEnd (c, k + 2), D.slotEnd (c, k + 1), D.slotEnd (c, k)]⟩])
      (D.slotWord c (k + 3)) := by
  have e : ∀ j : Fin 4,
      j + 3 + 3 = j + 2 ∧ (((j + 3 : Fin 4) : ℕ) % 2 == 0) = !((j : ℕ) % 2 == 0) := by
    decide
  unfold slotWord
  rw [(e k).1, (e k).2, D.slotEnd_opposite, D.slotEnd_add_one]
  exact wordIsotopic_crossingWord_turn _ _ _

end Canon.LinkDiagram
