/-
Annular tangles turned upside down.
-/
import Canon.PlanarAlgebra.Annular
import Canon.PlanarAlgebra.Star

/-!
# Annular tangles read from the bottom

Reflecting the slices of an annular tangle in a horizontal line, the hole staying a hole and
every label staying the same, gives an annular tangle again: the annular tangle read from its
bottom edge to its top edge.  It surrounds a tangle by the reflected picture, the tangle in
the hole being kept as it is; what was stacked above the hole comes below it.

## Main definitions

* `PlanarAlgebraB.AnnularTangle.upsideDown`: the reflected annular tangle.

## Main results

* `PlanarAlgebraB.Step.star_of_forall`: reflection takes the isotopy moves in which only the
  boxes with certain labels turn to such moves, when these labels are stable under adjoints.
* `PlanarAlgebraB.AnnularTangle.upsideDown_ofWord`: the reflected annular tangle of a list of
  slices.
-/

universe u

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- Reflection in a horizontal line turns an isotopy move in which only the boxes with labels
satisfying `p` turn into such a move, possibly read backwards, when `p` is stable under
adjoints. -/
theorem Step.star_of_forall [∀ k, Star (L k)] {p : Sigma L → Prop}
    (hp : ∀ (k : ℕ) (x : L k), p ⟨k, x⟩ → p ⟨k, Star.star x⟩) {w w' : List (Slice L)}
    (h : Step p w w') :
    Step p (starWord w) (starWord w') ∨ Step p (starWord w') (starWord w) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [starWord_append, ← List.append_assoc]
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, hx, rfl, rfl | rfl⟩
  · exact Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl, Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩
  · exact Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl, Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩
  · refine Or.inr ⟨starWord v, starWord u, _, _, rfl, rfl,
      Or.inr (Or.inl ⟨g.star, (Slice.star (0, t)).2, d, ?_, ?_⟩)⟩
    · rw [Slice.pos_star, Slice.bot_star]
      rcases t with c | y <;> rfl
    · rw [Slice.pos_star, Slice.top_star]
      rcases t with c | y <;> rfl
  · refine Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl,
      Or.inr (Or.inr ⟨i, k, Star.star x, hp k x hx, rfl, Or.inr ?_⟩)⟩
    rw [starWord_append, starWord_cons, starWord_map_cap, starWord_map_cup, List.reverse_reverse]
    simp [Slice.star, Slice.box]
  · refine Or.inl ⟨starWord v, starWord u, _, _, rfl, rfl,
      Or.inr (Or.inr ⟨i, k, Star.star x, hp k x hx, rfl, Or.inl ?_⟩)⟩
    rw [starWord_append, starWord_cons, starWord_map_cap, starWord_map_cup, List.reverse_reverse]
    simp [Slice.star, Slice.box]

variable (L) in
/-- The adjoint on the labels of the slices of an annular tangle that changes nothing: the hole
stays a hole and every label stays the same. -/
abbrev Holed.starId (k : ℕ) : Star (Holed L k) :=
  ⟨id⟩

/-- The holes of a reflected list of slices are those of the list, in the opposite order. -/
theorem holes_starWord (w : List (Slice (Holed L))) :
    holes (@starWord (Holed L) (Holed.starId L) w) = (holes w).reverse := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [@starWord_cons, holes_append, ih, holes_cons g w, List.reverse_append]
    congr 1
    rcases g with ⟨i, c | ⟨k, _ | x⟩⟩ <;> rfl

namespace AnnularTangle

variable {j k : ℕ}

/-- Two lists of slices with one hole that differ by an isotopy move give the same annular
tangle. -/
theorem ofWord_eq_of_step {w w' : List (Slice (Holed L))}
    (h : Valid false k w k ∧ holes w = [j]) (h' : Valid false k w' k ∧ holes w' = [j])
    (hs : Step (fun x => x.2.isSome) w w') : ofWord w h = ofWord w' h' :=
  Quot.sound hs

/-- The annular tangle reflected in a horizontal line: its slices are read from the bottom edge
to the top edge, the hole staying a hole and every label staying the same. -/
def upsideDown : AnnularTangle L j k → AnnularTangle L j k :=
  Quot.lift
    (fun w => ofWord (@starWord (Holed L) (Holed.starId L) w.1)
      ⟨@Valid.star (Holed L) (Holed.starId L) _ _ _ _ w.2.1,
        (holes_starWord w.1).trans (by rw [w.2.2]; rfl)⟩)
    fun _ _ h =>
      (@Step.star_of_forall (Holed L) (Holed.starId L) _ (fun _ _ hx => hx) _ _ h).elim
        (fun h' => ofWord_eq_of_step _ _ h') fun h' => (ofWord_eq_of_step _ _ h').symm

/-- The reflected annular tangle of a list of slices is given by the reflected list. -/
theorem upsideDown_ofWord (w : List (Slice (Holed L))) (h : Valid false k w k ∧ holes w = [j]) :
    (ofWord w h).upsideDown = ofWord (@starWord (Holed L) (Holed.starId L) w)
      ⟨@Valid.star (Holed L) (Holed.starId L) _ _ _ _ h.1,
        (holes_starWord w).trans (by rw [h.2]; rfl)⟩ :=
  rfl

end AnnularTangle

end PlanarAlgebraB
