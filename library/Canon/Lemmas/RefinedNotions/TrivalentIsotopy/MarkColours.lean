/-
The colours of the strands at the crossings of a sliced picture.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadPlanar

/-!
# The colours of the strands at the crossings

The strands of a picture have colours, and a closed component has the colour of its number. So the
colour of a strand at a crossing tells to which closed component of the Gauss diagram the marks of
the crossing belong.

## Main definition

* `RefinedNotions.TrivalentIsotopy.colour`: the colour of the strand on which a mark lies.

## Main result

* `RefinedNotions.TrivalentIsotopy.IsNumbered.colour_of_mem`: the marks on a closed component have its
  colour.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {s t : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)} {c : ℕ}

/-- The colour of the strand on which a mark lies. -/
def colour (w : List (SimpleTangle Label Vertex)) : Mark → Label
  | Mark.over c => (crossed w)[c]?.elim .edge fun x => if x.2.2 then x.1.1 else x.2.1.1
  | Mark.under c => (crossed w)[c]?.elim .edge fun x => if x.2.2 then x.2.1.1 else x.1.1
  | _ => .edge

theorem colour_of_getElem? {a b : TangleEnd Label} {o : Bool}
    (h : (crossed w)[c]? = some (a, b, o)) :
    colour w (pieceMark o c) = a.1 ∧ colour w (legMark o c) = b.1 := by
  cases o <;> simp [colour, pieceMark, legMark, h]

/-- The colours of the strands fit a word. -/
theorem exists_fitsRows_colour {f : Mark → Label} {E : End → Label}
    (hE : ∀ n l, E (End.leg n l) = .edge)
    (hw : IsPath TangleEnd.flip Vertex.bot Vertex.top s w t)
    (hf : ∀ i a b o, (crossed w)[i]? = some (a, b, o) →
      f (pieceMark o (c + i)) = a.1 ∧ f (legMark o (c + i)) = b.1) :
    ∃ rs, FitsRows id (fun x _ => f x) E c w (s.map Prod.fst) rs ∧
      rs.getLastD (s.map Prod.fst) = t.map Prod.fst ∧
        ∀ k k', ClosesIn w (s.map Prod.fst :: rs) k k' → k' = k := by
  induction w generalizing s c with
  | nil =>
    obtain rfl : s = t := hw
    exact ⟨[], rfl, rfl, fun k k' ⟨i, l, r, h, _⟩ => by simp at h⟩
  | cons l w ih =>
    obtain ⟨rfl, hw⟩ := hw
    obtain ⟨rs, h1, h2, h3⟩ := ih (c := c + (crossed [l]).length) hw fun i a b o h => by
      rw [add_assoc]
      refine hf _ a b o ?_
      rwa [crossed_cons, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    refine ⟨_ :: rs, ⟨_, rs, rfl, ?_, h1⟩, by rwa [List.getLastD_cons], ?_⟩
    · obtain ⟨A, k | a | a | ⟨a, b, o⟩, B⟩ := l
      · exact ⟨A.map Prod.fst, B.map Prod.fst, _, _, by simp, by simp, ⟨rfl, rfl⟩,
          by simp [Layer.dom, Piece.dom, Vertex.bot, hE],
          by simp [Layer.cod, Piece.cod, Vertex.top, hE]⟩
      · exact ⟨A.map Prod.fst, B.map Prod.fst, _, _, by simp, by simp, ⟨a.1, rfl, rfl⟩,
          by simp [Layer.dom, Piece.dom, TangleEnd.flip], by simp [Layer.cod, Piece.cod]⟩
      · exact ⟨A.map Prod.fst, B.map Prod.fst, _, _, by simp, by simp, ⟨a.1, rfl, rfl⟩,
          by simp [Layer.dom, Piece.dom], by simp [Layer.cod, Piece.cod, TangleEnd.flip]⟩
      · obtain ⟨h4, h5⟩ : f (pieceMark o c) = a.1 ∧ f (legMark o c) = b.1 := hf 0 a b o rfl
        exact ⟨A.map Prod.fst, B.map Prod.fst, _, _, by simp, by simp, ⟨rfl, rfl⟩,
          by simp [Layer.dom, Piece.dom, h4, h5], by simp [Layer.cod, Piece.cod, h4, h5]⟩
    · rintro k k' ⟨i, l', r, h4, h5, h6⟩
      rcases i with _ | i
      · cases h4
        cases h5
        obtain ⟨A, a, B, rfl, rfl, h7⟩ := h6
        simp [Layer.dom, Piece.dom, TangleEnd.flip] at h7
        exact h7.symm
      · exact h3 k k' ⟨i, l', r, h4, h5, h6⟩

theorem eq_of_runs_id {β : Type*} {f : Mark → β} {a b : β} {m : List Mark}
    (h : Runs id (fun x _ => f x) a m b) {x : Mark} (hx : x ∈ m) : f x = a := by
  induction m generalizing a with
  | nil => exact absurd hx List.not_mem_nil
  | cons y m ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact (ih h.2 hx).trans h.1

/-- **The marks on the closed component number `k` have the colour of this component.** -/
theorem IsNumbered.colour_of_mem {w : Picture [] t} (hw : IsNumbered w) {k : ℕ}
    (hk : k < (gauss w).loops.length) {x : Mark} (hx : x ∈ (gauss w).loops[k]) :
    colour w.1 x = Label.loop k := by
  obtain ⟨rs, h1, h2, h3⟩ := exists_fitsRows_colour (f := colour w.1) (c := 0)
    (E := fun | End.tangle i => (t.map Prod.fst).getD i .edge | _ => .edge) (fun _ _ => rfl) w.2
    fun i a b o h => by simpa using colour_of_getElem? h
  obtain ⟨C, h4, h5⟩ := h1.exists_reads (fun _ => rfl) w.2 hw.nodup_numbers (h2.trans
    (List.ext_getElem (by simp [topRow]) fun i hi hi' => by
      have hi : i < t.length := by simpa using hi
      simp [topRow, hi]))
  obtain ⟨i, hi, h6⟩ := List.mem_iff_getElem.1
    (hw.getElem?_loops_iff.1 (List.getElem?_eq_getElem hk))
  have h7 := h4.2.get hi (h5.length_eq ▸ hi)
  rw [h3 _ _ (h5.get hi (h5.length_eq ▸ hi)), List.get_eq_getElem, h6] at h7
  exact eq_of_runs_id h7 hx

end RefinedNotions.TrivalentIsotopy
