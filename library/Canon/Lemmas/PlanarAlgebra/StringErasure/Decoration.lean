/-
Decorations of a list of slices by the crossings of one distinguished string, and the list of
slices that is left when the distinguished string is erased.
-/
import Canon.PlanarAlgebra.Operations
import Canon.Lemmas.PlanarAlgebra.StringErasure.Marks
import Mathlib.Tactic.Linarith

/-!
# Erasing a distinguished string

A decoration of a list of slices gives a marked row between any two consecutive slices: each
slice is a cup, a cap or a box of free strings, or it is a turn of the distinguished string, and
all other strings run straight through it.  Times grow strictly along the distinguished string,
at its turns and along its straight pieces.  Erasing the distinguished string leaves the slices
that are not turns, each moved to the left by the number of marked strings on its left.

## Main definitions

* `PlanarAlgebraB.Erase.Loc`: the strings entering and leaving a slice of a given kind.
* `PlanarAlgebraB.Erase.Core`: a slice acting on a marked row, with what is left of it.
* `PlanarAlgebraB.Erase.Erasure`: `Erasure ρ w ρ' o` says that the list of slices `w` has a
  decoration from the row `ρ` to the row `ρ'`, and that `o` is left when the distinguished
  string is erased.

## Main statements

* `PlanarAlgebraB.Erase.Erasure.append`, `PlanarAlgebraB.Erase.Erasure.split`: decorations of a
  concatenation.
* `PlanarAlgebraB.Erase.Erasure.valid`: what is left of a valid list of slices is valid for the
  free strings.
-/

universe u

namespace PlanarAlgebraB.Erase

variable {L : ℕ → Type u}

/-- Adding an even number of strings on the left does not change the shading. -/
theorem shade_add_even (s : Bool) (n : ℕ) {m : ℕ} (hm : Even m) : shade s (n + m) = shade s n := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1 + (k + 1)) = n + (k + k) + 2 by omega, shade_add_two]
    exact ih

/-- `Loc κ T T' m`: a slice of kind `κ` takes the strings `T` of the row above it to the strings
`T'` of the row below it; `m` tells whether the slice is a turn of the distinguished string.  A
cup or a cap joins two free strings, or it is a turn at which time grows: the distinguished string
comes down one leg of a cup and goes up the other, it comes up one leg of a cap and goes down the
other.  The strings of a box are free. -/
inductive Loc : Bool ⊕ Sigma L → List Mark → List Mark → Bool → Prop
  | cup : Loc (Sum.inl false) [Mark.free, Mark.free] [] false
  | cupL {t₁ t₂ : ℚ} (h : t₁ < t₂) : Loc (Sum.inl false) [Mark.dn t₁, Mark.up t₂] [] true
  | cupR {t₁ t₂ : ℚ} (h : t₁ < t₂) : Loc (Sum.inl false) [Mark.up t₂, Mark.dn t₁] [] true
  | cap : Loc (Sum.inl true) [] [Mark.free, Mark.free] false
  | capL {t₁ t₂ : ℚ} (h : t₁ < t₂) : Loc (Sum.inl true) [] [Mark.dn t₂, Mark.up t₁] true
  | capR {t₁ t₂ : ℚ} (h : t₁ < t₂) : Loc (Sum.inl true) [] [Mark.up t₁, Mark.dn t₂] true
  | box (x : Sigma L) :
    Loc (Sum.inr x) (List.replicate x.1 Mark.free) (List.replicate x.1 Mark.free) false

namespace Loc

variable {κ : Bool ⊕ Sigma L} {T T' : List Mark} {m : Bool}

/-- The strings entering a slice are as many as its upper end points. -/
theorem length_top (h : Loc κ T T' m) (i : ℕ) : T.length = Slice.top ((i, κ) : Slice L) := by
  cases h <;> simp [Slice.top]

/-- The strings leaving a slice are as many as its lower end points. -/
theorem length_bot (h : Loc κ T T' m) (i : ℕ) : T'.length = Slice.bot ((i, κ) : Slice L) := by
  cases h <;> simp [Slice.bot]

/-- The strings entering a slice that is not a turn are free. -/
theorem top_eq_of_false (h : Loc κ T T' false) (i : ℕ) :
    T = List.replicate (Slice.top ((i, κ) : Slice L)) Mark.free := by
  cases h <;> simp [Slice.top, List.replicate]

/-- The strings leaving a slice that is not a turn are free. -/
theorem bot_eq_of_false (h : Loc κ T T' false) (i : ℕ) :
    T' = List.replicate (Slice.bot ((i, κ) : Slice L)) Mark.free := by
  cases h <;> simp [Slice.bot, List.replicate]

/-- Any slice may take free strings to free strings. -/
theorem of_free (κ : Bool ⊕ Sigma L) (i : ℕ) :
    Loc κ (List.replicate (Slice.top ((i, κ) : Slice L)) Mark.free)
      (List.replicate (Slice.bot ((i, κ) : Slice L)) Mark.free) false := by
  rcases κ with (_ | _) | x
  · exact cup
  · exact cap
  · exact box x

/-- No string entering a turn is free. -/
theorem nfree_top_of_true (h : Loc κ T T' true) : nfree T = 0 := by
  cases h <;> simp

/-- No string leaving a turn is free. -/
theorem nfree_bot_of_true (h : Loc κ T T' true) : nfree T' = 0 := by
  cases h <;> simp

/-- The marked strings entering a slice are even in number. -/
theorem even_nmarked_top (h : Loc κ T T' m) : Even (nmarked T) := by
  cases h <;> simp

/-- The marked strings leaving a slice are even in number. -/
theorem even_nmarked_bot (h : Loc κ T T' m) : Even (nmarked T') := by
  cases h <;> simp

/-- A slice may act earlier: if its entering strings are taken from a row above, it leaves
strings that lie above those it left before. -/
theorem early (h : Loc κ T T' m) {T₀ : List Mark} (h₀ : RowAdv T₀ T) :
    ∃ T₀', Loc κ T₀ T₀' m ∧ RowAdv T₀' T' := by
  cases h with
  | cup =>
    rw [show [Mark.free, Mark.free] = List.replicate 2 Mark.free from rfl] at h₀
    rw [h₀.eq_replicate_right]
    exact ⟨[], cup, .nil⟩
  | cupL h =>
    obtain ⟨a, _, ha, h2, rfl⟩ := List.forall₂_cons_right_iff.1 h₀
    obtain ⟨b, _, hb, h3, rfl⟩ := List.forall₂_cons_right_iff.1 h2
    obtain rfl := List.forall₂_nil_right_iff.1 h3
    cases ha with
    | dn ha => cases hb with | up hb => exact ⟨[], cupL (by linarith), .nil⟩
  | cupR h =>
    obtain ⟨a, _, ha, h2, rfl⟩ := List.forall₂_cons_right_iff.1 h₀
    obtain ⟨b, _, hb, h3, rfl⟩ := List.forall₂_cons_right_iff.1 h2
    obtain rfl := List.forall₂_nil_right_iff.1 h3
    cases ha with
    | up ha => cases hb with | dn hb => exact ⟨[], cupR (by linarith), .nil⟩
  | cap =>
    obtain rfl := List.forall₂_nil_right_iff.1 h₀
    exact ⟨_, cap, .cons .free (.cons .free .nil)⟩
  | @capL t₁ t₂ h =>
    obtain rfl := List.forall₂_nil_right_iff.1 h₀
    obtain ⟨u₁, h1, h2⟩ := exists_between h
    obtain ⟨u₂, h3, h4⟩ := exists_between h2
    exact ⟨_, capL h3, .cons (.dn h4) (.cons (.up h1) .nil)⟩
  | @capR t₁ t₂ h =>
    obtain rfl := List.forall₂_nil_right_iff.1 h₀
    obtain ⟨u₁, h1, h2⟩ := exists_between h
    obtain ⟨u₂, h3, h4⟩ := exists_between h2
    exact ⟨_, capR h3, .cons (.up h1) (.cons (.dn h4) .nil)⟩
  | box x =>
    rw [h₀.eq_replicate_right]
    exact ⟨_, box x, RowAdv.replicate_free _⟩

/-- A slice may act later: if the strings it leaves are taken from a row below, it may enter with
strings that lie below those it entered with before. -/
theorem late (h : Loc κ T T' m) {T₁' : List Mark} (h₁ : RowAdv T' T₁') :
    ∃ T₁, Loc κ T₁ T₁' m ∧ RowAdv T T₁ := by
  cases h with
  | cup =>
    obtain rfl := List.forall₂_nil_left_iff.1 h₁
    exact ⟨_, cup, .cons .free (.cons .free .nil)⟩
  | @cupL t₁ t₂ h =>
    obtain rfl := List.forall₂_nil_left_iff.1 h₁
    obtain ⟨u₁, h1, h2⟩ := exists_between h
    obtain ⟨u₂, h3, h4⟩ := exists_between h2
    exact ⟨_, cupL h3, .cons (.dn h1) (.cons (.up h4) .nil)⟩
  | @cupR t₁ t₂ h =>
    obtain rfl := List.forall₂_nil_left_iff.1 h₁
    obtain ⟨u₁, h1, h2⟩ := exists_between h
    obtain ⟨u₂, h3, h4⟩ := exists_between h2
    exact ⟨_, cupR h3, .cons (.up h4) (.cons (.dn h1) .nil)⟩
  | cap =>
    rw [show [Mark.free, Mark.free] = List.replicate 2 Mark.free from rfl] at h₁
    rw [h₁.eq_replicate_left]
    exact ⟨[], cap, .nil⟩
  | capL h =>
    obtain ⟨a, _, ha, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h₁
    obtain ⟨b, _, hb, h3, rfl⟩ := List.forall₂_cons_left_iff.1 h2
    obtain rfl := List.forall₂_nil_left_iff.1 h3
    cases ha with
    | dn ha => cases hb with | up hb => exact ⟨[], capL (by linarith), .nil⟩
  | capR h =>
    obtain ⟨a, _, ha, h2, rfl⟩ := List.forall₂_cons_left_iff.1 h₁
    obtain ⟨b, _, hb, h3, rfl⟩ := List.forall₂_cons_left_iff.1 h2
    obtain rfl := List.forall₂_nil_left_iff.1 h3
    cases ha with
    | up ha => cases hb with | dn hb => exact ⟨[], capR (by linarith), .nil⟩
  | box x =>
    rw [h₁.eq_replicate_left]
    exact ⟨_, box x, RowAdv.replicate_free _⟩

end Loc

/-- `Core g ρ ρ' o`: the slice `g` takes the marked row `ρ` to the marked row `ρ'`, the strings
on its two sides being the same in both rows, and `o` is what is left of the slice when the
distinguished string is erased: nothing if it is a turn, and else the slice with the number of
free strings on its left as its position.  A box has an even number of marked strings on its
left. -/
def Core (g : Slice L) (ρ ρ' : List Mark) (o : List (Slice L)) : Prop :=
  ∃ (A B T T' : List Mark) (m : Bool), ρ = A ++ (T ++ B) ∧ ρ' = A ++ (T' ++ B) ∧
    A.length = g.1 ∧ Loc g.2 T T' m ∧ (g.2.isRight = true → Even (nmarked A)) ∧
    o = if m then [] else [(nfree A, g.2)]

/-- `Erasure ρ w ρ' o`: the list of slices `w` has a decoration that starts with the marked row
`ρ` and ends with the marked row `ρ'`, and `o` is the list of slices left when the distinguished
string is erased.  Before each slice and at the end all strings move one row down, later in
time. -/
inductive Erasure : List Mark → List (Slice L) → List Mark → List (Slice L) → Prop
  | nil {ρ ρ' : List Mark} : RowAdv ρ ρ' → Erasure ρ [] ρ' []
  | cons {ρ ρa ρb ρ' : List Mark} {g : Slice L} {w og o : List (Slice L)} :
    RowAdv ρ ρa → Core g ρa ρb og → Erasure ρb w ρ' o → Erasure ρ (g :: w) ρ' (og ++ o)

namespace Erasure

variable {ρ ρ' ρ'' : List Mark} {w u v o : List (Slice L)}

/-- A decoration of the empty list is a step down the rows. -/
theorem nil_iff : Erasure ρ ([] : List (Slice L)) ρ' o ↔ RowAdv ρ ρ' ∧ o = [] :=
  ⟨fun h => by cases h with | nil h => exact ⟨h, rfl⟩, fun h => h.2 ▸ .nil h.1⟩

/-- A decoration of a list with a first slice. -/
theorem cons_iff {g : Slice L} :
    Erasure ρ (g :: w) ρ' o ↔ ∃ ρa ρb og o', RowAdv ρ ρa ∧ Core g ρa ρb og ∧
      Erasure ρb w ρ' o' ∧ o = og ++ o' :=
  ⟨fun h => by
    cases h with
    | cons h1 h2 h3 => exact ⟨_, _, _, _, h1, h2, h3, rfl⟩,
    fun ⟨_, _, _, _, h1, h2, h3, h4⟩ => h4 ▸ .cons h1 h2 h3⟩

/-- A decoration may start from an earlier row. -/
theorem adv_left {ρ₀ : List Mark} (h₀ : RowAdv ρ₀ ρ) (h : Erasure ρ w ρ' o) :
    Erasure ρ₀ w ρ' o := by
  cases h with
  | nil h => exact .nil (h₀.trans h)
  | cons h1 h2 h3 => exact .cons (h₀.trans h1) h2 h3

/-- Decorations of two lists of slices, the second starting where the first ends, make a
decoration of the concatenation. -/
theorem append {ρ₁ : List Mark} {o₁ o₂ : List (Slice L)} (h : Erasure ρ u ρ₁ o₁)
    (h' : Erasure ρ₁ v ρ' o₂) : Erasure ρ (u ++ v) ρ' (o₁ ++ o₂) := by
  induction h with
  | nil h => exact h'.adv_left h
  | cons h1 h2 _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons h1 h2 (ih h')

/-- A decoration may start from a later row that is still above its first slice. -/
theorem exists_adv_left (h : Erasure ρ w ρ' o) : ∃ ρ₁, RowAdv ρ ρ₁ ∧ Erasure ρ₁ w ρ' o := by
  cases h with
  | nil h =>
    obtain ⟨ρ₁, h1, h2⟩ := h.dense
    exact ⟨ρ₁, h1, .nil h2⟩
  | cons h1 h2 h3 =>
    obtain ⟨ρ₁, h4, h5⟩ := h1.dense
    exact ⟨ρ₁, h4, .cons h5 h2 h3⟩

/-- A decoration of a concatenation is made of decorations of the two lists. -/
theorem split (h : Erasure ρ (u ++ v) ρ' o) :
    ∃ ρ₁ o₁ o₂, o = o₁ ++ o₂ ∧ Erasure ρ u ρ₁ o₁ ∧ Erasure ρ₁ v ρ' o₂ := by
  induction u generalizing ρ o with
  | nil =>
    obtain ⟨ρ₁, h1, h2⟩ := h.exists_adv_left
    exact ⟨ρ₁, [], o, rfl, .nil h1, h2⟩
  | cons g u ih =>
    obtain ⟨ρa, ρb, og, o', h1, h2, h3, rfl⟩ := cons_iff.1 h
    obtain ⟨ρ₁, o₁, o₂, rfl, h4, h5⟩ := ih h3
    exact ⟨ρ₁, og ++ o₁, o₂, (List.append_assoc _ _ _).symm, .cons h1 h2 h4, h5⟩

/-- What is left of a valid list of slices when the distinguished string is erased is a valid
list of slices for the free strings, and the last row is as long as the list of slices says. -/
theorem valid {s : Bool} {c' : ℕ} (h : Erasure ρ w ρ' o) (hv : Valid s ρ.length w c') :
    Valid s (nfree ρ) o (nfree ρ') ∧ ρ'.length = c' := by
  induction h with
  | nil h =>
    have hv' : _ = c' := hv
    exact ⟨h.nfree_eq, by rw [← h.length_eq, hv']⟩
  | @cons ρ ρa ρb ρ' g w og o h1 h2 _ ih =>
    obtain ⟨hg, hv⟩ := hv
    obtain ⟨A, B, T, T', m, rfl, rfl, hA, hloc, hpar, rfl⟩ := h2
    obtain ⟨i, κ⟩ := g
    have hloc : Loc κ T T' m := hloc
    have hpar : κ.isRight = true → Even (nmarked A) := hpar
    have htop := hloc.length_top i
    have hbot := hloc.length_bot i
    have hlen : (A ++ (T' ++ B)).length = ρ.length - Slice.top ((i, κ) : Slice L)
        + Slice.bot ((i, κ) : Slice L) := by
      rw [h1.length_eq]
      simp only [List.length_append]
      omega
    rw [← hlen] at hv
    obtain ⟨ih1, ih2⟩ := ih hv
    refine ⟨?_, ih2⟩
    rw [h1.nfree_eq]
    cases m with
    | true =>
      have e : nfree (A ++ (T ++ B)) = nfree (A ++ (T' ++ B)) := by
        simp [hloc.nfree_top_of_true, hloc.nfree_bot_of_true]
      rw [e]
      exact ih1
    | false =>
      have eT := hloc.top_eq_of_false i
      have eT' := hloc.bot_eq_of_false i
      have e : nfree (A ++ (T ++ B)) - Slice.top ((nfree A, κ) : Slice L)
          + Slice.bot ((nfree A, κ) : Slice L) = nfree (A ++ (T' ++ B)) := by
        rw [eT, eT']
        simp only [nfree_append, nfree_replicate_free]
        rcases κ with (_ | _) | x <;> simp [Slice.top, Slice.bot] <;> omega
      refine ⟨?_, ?_⟩
      · have hA' : A.length = i := hA
        rw [eT]
        simp only [nfree_append, nfree_replicate_free]
        rcases κ with (_ | _) | x
        · show nfree A + 2 ≤ _
          simp [Slice.top]
        · show nfree A ≤ _
          omega
        · refine ⟨by simp [Slice.top], ?_⟩
          have hs : shade s i = false := hg.2
          rw [← hA', ← nfree_add_nmarked A, shade_add_even _ _ (hpar rfl)] at hs
          exact hs
      · rw [e]
        exact ih1

end Erasure

end PlanarAlgebraB.Erase
