import Canon.Lemmas.WKnot.ArrowDiagram
import Canon.Other.Proofs.FiniteType.WKnot.ArrowWord

/-!
# Arrow words and arrow diagrams on a long line

An arrow word lists the end points of the arrows along the line, with any names for the arrows.
An arrow diagram is the same list with the arrows numbered in the order of their tails.  A list of
end points is an arrow word exactly when numbering its arrows in this way gives an arrow diagram,
every arrow diagram comes from an arrow word, and two arrow words have the same diagram exactly
when they differ by the names of their arrows.

## Main definitions

* `Published3.Links.ArrowWord.letter`: end points as letters.

## Main results

* `Published3.Links.ArrowWord.isArrowWord_iff`: arrow words are the lists that give diagrams.
* `Published3.Links.ArrowWord.exists_ofWord_eq`: every arrow diagram comes from an arrow word.
* `Published3.Links.ArrowWord.ofWord_eq_iff`: equal diagrams are those of renamed words.
-/

namespace Published3.Links.ArrowWord

open Canon.FiniteType.WKnot

variable {ι κ : Type*}

/-- The letter of an end point: `Sum.inl a` for the tail of the arrow `a`, `Sum.inr a` for its
head. -/
def letter : EndPoint ι ≃ ι ⊕ ι where
  toFun e := match e with
    | (a, .tail) => .inl a
    | (a, .head) => .inr a
  invFun := Sum.elim (fun a => (a, .tail)) fun a => (a, .head)
  left_inv := by rintro ⟨a, _ | _⟩ <;> rfl
  right_inv := by rintro (a | a) <;> rfl

/-- The arrows in the order of their tails. -/
theorem tails_map_letter (w : List (EndPoint ι)) :
    WKnot.tails (w.map letter) = tails w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨a, _ | _⟩
    · exact congrArg (List.cons a) ih
    · exact ih

/-- The arrows whose heads are in a word. -/
theorem mem_heads_map_letter {w : List (EndPoint ι)} {a : ι} :
    a ∈ WKnot.heads (w.map letter) ↔ (a, ArrowEnd.head) ∈ w := by
  rw [WKnot.mem_heads]
  exact List.mem_map_of_injective letter.injective (a := (a, ArrowEnd.head))

/-- The arrow words are the words without repeated tails whose heads are a rearrangement of the
tails. -/
theorem valid_map_letter_iff {w : List (EndPoint ι)} :
    WKnot.Valid (w.map letter) ↔ IsArrowWord w := by
  constructor
  · intro h
    refine ⟨h.nodup.of_map _, fun a => ?_⟩
    rw [← mem_tails, ← mem_heads_map_letter, ← tails_map_letter]
    exact h.2.mem_iff.symm
  · intro h
    have ht : (WKnot.tails (w.map letter)).Nodup := (tails_map_letter w).symm ▸ h.nodup_tails
    have hh : (WKnot.heads (w.map letter)).Nodup :=
      (h.nodup.map letter.injective).filterMap fun x y a hx hy => by
        cases x <;> cases y <;> simp_all
    refine ⟨ht, (List.perm_ext_iff_of_nodup hh ht).2 fun a => ?_⟩
    rw [mem_heads_map_letter, tails_map_letter, mem_tails, h.tail_mem_iff]

variable [DecidableEq ι] [DecidableEq κ]

/-- **Arrow words.**  A list of end points is an arrow word exactly when numbering its arrows in
the order of their tails gives an arrow diagram. -/
theorem isArrowWord_iff {w : List (EndPoint ι)} :
    IsArrowWord w ↔ ∃ D : WKnot.ArrowDiagram, D.word = WKnot.renumber (w.map letter) := by
  rw [← valid_map_letter_iff, ← WKnot.isArrowWord_renumber_iff]
  exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨D, hD⟩ => hD ▸ D.isArrowWord⟩

/-- Every arrow diagram is the diagram of an arrow word. -/
theorem exists_ofWord_eq (D : WKnot.ArrowDiagram) :
    ∃ w : List (EndPoint ℕ), IsArrowWord w ∧ WKnot.ArrowDiagram.ofWord (w.map letter) = D := by
  have h : (D.word.map letter.symm).map letter = D.word := by simp
  refine ⟨D.word.map letter.symm, ?_, ?_⟩
  · rw [← valid_map_letter_iff, h]
    exact D.valid_word
  · rw [h, D.ofWord_word]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Renaming the arrows of a word, for end points and for letters. -/
theorem map_letter_rename (f : ι → κ) (w : List (EndPoint ι)) :
    (rename f w).map letter = (w.map letter).map (Sum.map f f) := by
  rw [rename, List.map_map, List.map_map]
  exact List.map_congr_left fun e _ => by rcases e with ⟨a, _ | _⟩ <;> rfl

/-- **Arrow diagrams.**  Two arrow words have the same arrow diagram exactly when one is the other
with its arrows renamed. -/
theorem ofWord_eq_iff [Nonempty κ] {w : List (EndPoint ι)} {w' : List (EndPoint κ)}
    (h : IsArrowWord w) (h' : IsArrowWord w') :
    WKnot.ArrowDiagram.ofWord (w.map letter) = WKnot.ArrowDiagram.ofWord (w'.map letter) ↔
      ∃ f : ι → κ, Set.InjOn f {a | a ∈ tails w} ∧ w' = rename f w := by
  have hv := valid_map_letter_iff.2 h
  have hv' := valid_map_letter_iff.2 h'
  constructor
  · intro he
    have hr : (renumber w).map letter = (renumber w').map letter := by
      have := congrArg WKnot.ArrowDiagram.word he
      rw [WKnot.ArrowDiagram.word_ofWord hv, WKnot.ArrowDiagram.word_ofWord hv',
        WKnot.renumber_eq_map, WKnot.renumber_eq_map, tails_map_letter, tails_map_letter] at this
      rw [renumber, renumber, map_letter_rename, map_letter_rename]
      exact this
    replace hr := List.map_injective_iff.2 letter.injective hr
    let g : ℕ → κ := fun i => (tails w').getD i (Classical.arbitrary κ)
    have hg : rename g (renumber w') = w' := by
      rw [renumber, rename, rename, List.map_map]
      refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
      have hlt := List.idxOf_lt_length_iff.2 (h'.mem_tails_fst he)
      exact Prod.ext (by simp [g, hlt]) rfl
    have hw : w' = rename (fun a => g ((tails w).idxOf a)) w := by
      rw [← hg, ← hr, renumber, rename, rename, rename, List.map_map]
      rfl
    refine ⟨_, ?_, hw⟩
    have ht := congrArg tails hw
    rw [tails_rename] at ht
    exact List.inj_on_of_nodup_map (ht ▸ h'.nodup_tails)
  · rintro ⟨f, hf, rfl⟩
    rw [map_letter_rename, WKnot.ArrowDiagram.ofWord_map]
    intro a ha b hb
    rw [hv.mem_arrows_iff, tails_map_letter] at ha hb
    exact hf ha hb

end Published3.Links.ArrowWord
