/-
Adding a string on the right of a planar tangle is injective.
-/
import Canon.Lemmas.PlanarAlgebra.StringErasure.Rotation
import Canon.Lemmas.PlanarAlgebra.StringErasure.Closed
import Canon.Lemmas.PlanarAlgebra.Isotopy

/-!
# Adding a string to a planar tangle is injective

A tangle is recovered from the tangle with one more straight string on its right by erasing that
string.  On lists of slices, erasing a string is not a function: the string that joins the last
end point of the top edge to the last end point of the bottom edge has to be found, and after
isotopy moves it may wind through the tangle.  A decoration of a list of slices marks the pieces
of one string, with times that grow along it, and gives the list of slices left when the string
is erased.  Each isotopy move between two lists of slices takes the decorations of the one to
decorations of the other, and what is left differs by at most the same kind of move.  So the set
of tangles left when the last string is erased is well defined on tangles up to isotopy, and for
a tangle with an added string it is the tangle one started with.

## Main statements

* `PlanarAlgebraB.Erase.Erasure.of_step`, `PlanarAlgebraB.Erase.Erasure.of_step_symm`: decorations
  and isotopy moves.
* `PlanarAlgebraB.TangleB.eraseLast_addStrand`: erasing the added string gives the tangle back.
* `PlanarAlgebraB.TangleB.addStrand_injective`: adding a string on the right is injective.
-/

universe u

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

namespace Erase

namespace Erasure

/-- An isotopy move on a list of slices takes a decoration to a decoration between the same
rows; what is left after erasing the distinguished string is the same, or differs by an isotopy
move. -/
theorem of_step {w w' : List (Slice L)} {ρ ρ' : List Mark} {o : List (Slice L)}
    (hs : Step (fun _ => True) w w') (h : Erasure ρ w ρ' o) :
    ∃ o', Erasure ρ w' ρ' o' ∧ (o = o' ∨ Step (fun _ => True) o o') := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := hs
  obtain ⟨ρ₂, o₁₂, o₃, rfl, h12, h3⟩ := h.split
  obtain ⟨ρ₁, o₁, o₂, rfl, h1, h2⟩ := h12.split
  have key : ∃ o₂', Erasure ρ₁ l' ρ₂ o₂' ∧ (o₂ = o₂' ∨
      ((Snake o₂ ∧ o₂' = []) ∨ Exchange o₂ o₂' ∨ Rotation (fun _ => True) o₂ o₂')) := by
    rcases hl with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
    · obtain ⟨hadv, ho⟩ := h2.snake_left
      refine ⟨[], .nil hadv, ?_⟩
      rcases ho with rfl | ho
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ho, rfl⟩)
    · obtain ⟨hadv, ho⟩ := h2.snake_right
      refine ⟨[], .nil hadv, ?_⟩
      rcases ho with rfl | ho
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ho, rfl⟩)
    · obtain ⟨o₂', hE, ho⟩ := h2.exchange
      exact ⟨o₂', hE, ho.imp id fun h => Or.inr (Or.inl h)⟩
    · obtain ⟨j, rfl, hE⟩ := h2.box_turnWord
      exact ⟨_, hE, Or.inr (Or.inr (Or.inr ⟨j, k, x, trivial, rfl, Or.inl rfl⟩))⟩
    · obtain ⟨j, rfl, hE⟩ := h2.box_turnWord'
      exact ⟨_, hE, Or.inr (Or.inr (Or.inr ⟨j, k, x, trivial, rfl, Or.inr rfl⟩))⟩
  obtain ⟨o₂', hE, ho⟩ := key
  refine ⟨o₁ ++ o₂' ++ o₃, (h1.append hE).append h3, ?_⟩
  rcases ho with rfl | ho
  · exact Or.inl rfl
  · exact Or.inr ⟨o₁, o₃, o₂, o₂', rfl, rfl, ho⟩

/-- An isotopy move read backwards takes a decoration to a decoration between the same rows, if
the list of slices before the move fits on the first row; what is left after erasing the
distinguished string is the same, or differs by an isotopy move. -/
theorem of_step_symm {s : Bool} {c : ℕ} {w w' : List (Slice L)} {ρ ρ' : List Mark}
    {o' : List (Slice L)} (hw : Valid s ρ.length w c) (hs : Step (fun _ => True) w w')
    (h : Erasure ρ w' ρ' o') :
    ∃ o, Erasure ρ w ρ' o ∧ (o = o' ∨ Step (fun _ => True) o o') := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := hs
  obtain ⟨ρ₂, o₁₂, o₃, rfl, h12, h3⟩ := h.split
  obtain ⟨ρ₁, o₁, o₂', rfl, h1, h2⟩ := h12.split
  obtain ⟨c₂, huv, -⟩ := hw.of_append
  obtain ⟨c₁, hu, hvl⟩ := huv.of_append
  have hlen : ρ₁.length = c₁ := (h1.valid hu).2
  have key : ∃ o₂, Erasure ρ₁ l ρ₂ o₂ ∧ (o₂ = o₂' ∨
      ((Snake o₂ ∧ o₂' = []) ∨ Exchange o₂ o₂' ∨ Rotation (fun _ => True) o₂ o₂')) := by
    rcases hl with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
    · obtain ⟨hadv, rfl⟩ := nil_iff.1 h2
      have hi : i < ρ₁.length := by
        have h' : i ≤ c₁ ∧ (i + 1 + 2 ≤ c₁ - 0 + 2 ∧ c₁ - 0 + 2 - 2 + 0 = c₂) := hvl
        omega
      obtain ⟨o₂, hE, ho⟩ := of_snake_left (L := L) hadv hi
      refine ⟨o₂, hE, ?_⟩
      rcases ho with rfl | ho
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ho, rfl⟩)
    · obtain ⟨hadv, rfl⟩ := nil_iff.1 h2
      have hi : i < ρ₁.length := by
        have h' : i + 1 ≤ c₁ ∧ (i + 2 ≤ c₁ - 0 + 2 ∧ c₁ - 0 + 2 - 2 + 0 = c₂) := hvl
        omega
      obtain ⟨o₂, hE, ho⟩ := of_snake_right (L := L) hadv hi
      refine ⟨o₂, hE, ?_⟩
      rcases ho with rfl | ho
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨ho, rfl⟩)
    · obtain ⟨o₂, hE, ho⟩ := h2.exchange_symm
      exact ⟨o₂, hE, ho.imp id fun h => Or.inr (Or.inl h)⟩
    · have hi : i + k ≤ ρ₁.length := by
        have h' : (i + k ≤ c₁ ∧ shade s i = false) ∧ c₁ - k + k = c₂ := hvl
        omega
      obtain ⟨j, rfl, hE⟩ := of_turnWord (i := i) (k := k) (x := x) h2 hi
      exact ⟨_, hE, Or.inr (Or.inr (Or.inr ⟨j, k, x, trivial, rfl, Or.inl rfl⟩))⟩
    · have hi : i + k ≤ ρ₁.length := by
        have h' : (i + k ≤ c₁ ∧ shade s i = false) ∧ c₁ - k + k = c₂ := hvl
        omega
      obtain ⟨j, rfl, hE⟩ := of_turnWord' (i := i) (k := k) (x := x) h2 hi
      exact ⟨_, hE, Or.inr (Or.inr (Or.inr ⟨j, k, x, trivial, rfl, Or.inr rfl⟩))⟩
  obtain ⟨o₂, hE, ho⟩ := key
  refine ⟨o₁ ++ o₂ ++ o₃, (h1.append hE).append h3, ?_⟩
  rcases ho with rfl | ho
  · exact Or.inl rfl
  · exact Or.inr ⟨o₁, o₃, o₂, o₂', rfl, rfl, ho⟩

end Erasure

variable {s : Bool} {a b : ℕ}

variable (s a b) in
/-- The tangles left when the string that joins the last end point of the top edge to the last
end point of the bottom edge of a list of slices is erased, for all the ways of finding such a
string. -/
def erasures (w : List (Slice L)) : Set (TangleB L s a b) :=
  {τ | ∃ (t t' : ℚ) (o : List (Slice L)) (h : Valid s a o b),
    Erasure (List.replicate a Mark.free ++ [Mark.dn t]) w
      (List.replicate b Mark.free ++ [Mark.dn t']) o ∧ τ = TangleB.ofWord o h}

/-- Lists of slices that differ by an isotopy move leave the same tangles when the last string is
erased. -/
theorem erasures_eq_of_step {w w' : List (Slice L)} (hw : Valid s (a + 1) w (b + 1))
    (hw' : Valid s (a + 1) w' (b + 1)) (hs : Step (fun _ => True) w w') :
    erasures s a b w = erasures s a b w' := by
  have hlen : ∀ t : ℚ, (List.replicate a Mark.free ++ [Mark.dn t]).length = a + 1 := by
    intro t
    simp
  have hfree : ∀ (n : ℕ) (t : ℚ), nfree (List.replicate n Mark.free ++ [Mark.dn t]) = n := by
    intro n t
    simp
  ext τ
  constructor
  · rintro ⟨t, t', o, ho, hE, rfl⟩
    obtain ⟨o', hE', hoo⟩ := hE.of_step hs
    have hv := (hE'.valid (s := s) (c' := b + 1) (by rw [hlen]; exact hw')).1
    rw [hfree, hfree] at hv
    refine ⟨t, t', o', hv, hE', ?_⟩
    rcases hoo with rfl | hstep
    · rfl
    · exact TangleB.ofWord_eq_of_step ho hv hstep
  · rintro ⟨t, t', o', ho', hE', rfl⟩
    obtain ⟨o, hE, hoo⟩ := hE'.of_step_symm (s := s) (c := b + 1) (by rw [hlen]; exact hw) hs
    have hv := (hE.valid (s := s) (c' := b + 1) (by rw [hlen]; exact hw)).1
    rw [hfree, hfree] at hv
    refine ⟨t, t', o, hv, hE, ?_⟩
    rcases hoo with rfl | hstep
    · rfl
    · exact (TangleB.ofWord_eq_of_step hv ho' hstep).symm

/-- A list of slices that does not touch the last string leaves only its own tangle when the last
string is erased. -/
theorem erasures_of_valid {w : List (Slice L)} (hw : Valid s a w b) :
    erasures s a b w = {TangleB.ofWord w hw} := by
  ext τ
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, t', o, ho, hE, rfl⟩
    obtain ⟨W', B', e, hB, hE'⟩ := hE.strip (s := s) (c := b)
      (by rw [List.length_replicate]; exact hw)
    obtain ⟨rfl, -⟩ := List.append_inj' e (by rw [← hB.length_eq]; rfl)
    obtain rfl := hE'.eq_of_free (nmarked_replicate_free a) (nmarked_replicate_free b)
    rfl
  · rintro rfl
    have hE := Erasure.free_window (A := []) (A' := []) (B := [Mark.dn 0]) (B' := [Mark.dn 1]) hw
      .nil (.cons (.dn zero_lt_one) .nil) ⟨0, rfl⟩
    rw [List.length_nil, nfree_nil, map_shift_zero] at hE
    exact ⟨0, 1, w, hw, hE, rfl⟩

end Erase

namespace TangleB

variable {s : Bool} {a b : ℕ}

/-- The tangles left when the last string of a tangle, from the last end point of the top edge to
the last end point of the bottom edge, is erased. -/
def eraseLast : TangleB L s (a + 1) (b + 1) → Set (TangleB L s a b) :=
  Quot.lift (fun w => Erase.erasures s a b w.1) fun w w' h =>
    Erase.erasures_eq_of_step w.2 w'.2 h

/-- Erasing the string added on the right of a tangle gives the tangle back, and nothing else. -/
theorem eraseLast_addStrand (x : TangleB L s a b) : x.addStrand.eraseLast = {x} := by
  obtain ⟨⟨w, hw⟩⟩ := x
  exact Erase.erasures_of_valid hw

/-- Adding a straight string on the right of all others is injective on planar tangles up to
isotopy: the tangle is what is left when the added string is erased. -/
theorem addStrand_injective :
    Function.Injective (addStrand : TangleB L s a b → TangleB L s (a + 1) (b + 1)) := by
  intro x y hxy
  have h := congrArg eraseLast hxy
  rw [eraseLast_addStrand, eraseLast_addStrand] at h
  exact Set.singleton_eq_singleton_iff.1 h

end TangleB

end PlanarAlgebraB
