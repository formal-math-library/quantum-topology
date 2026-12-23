/-
Words with blanks as the 1-cells of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.ThinCells
import Canon.StatementNotions.Dicategory.HomBicategory
import Mathlib.Data.List.ReduceOption

/-!
# Words with blanks

A dicategory object of categories with one 0-cell. Its 1-cells are the words of letters and blanks,
composed by writing one after the other, and there is one 2-cell between two words with the same
letters. A blank is the identity 1-cell, although writing it changes a word.

## Main definitions

* `StatementNotions.Blanks.dicategory`: the dicategory object.
* `StatementNotions.Blanks.ofWord`: a word as a 1-morphism.
* `StatementNotions.Blanks.ends`, `StatementNotions.Blanks.isoEnds`: the two words of a 2-morphism or of
  a 3-morphism.
-/

noncomputable section

open CategoryTheory FieldTheoryResults ConcreteTwoCategory ThinDicategory

namespace StatementNotions.Blanks

/-- Words of letters and blanks, related if they have the same letters. -/
abbrev words : SubunitalSemigroup where
  carrier := List (Option Bool)
  mul := (· ++ ·)
  le v w := v.reduceOption = w.reduceOption
  e := [none]
  mul_assoc := List.append_assoc
  le_refl _ := rfl
  le_trans := .trans
  mul_le_left c h := by rw [List.reduceOption_append, List.reduceOption_append, h]
  mul_le_right c _ _ h := by rw [List.reduceOption_append, List.reduceOption_append, h]
  e_mul_le _ := rfl
  mul_e_le w := by rw [List.reduceOption_append]; exact List.append_nil _

/-- Words with blanks as a dicategory object of categories. -/
def dicategory : Dicategory cat.{0, 0} :=
  ThinDicategory.dicategory words (fun _ => rfl) fun w => (words.mul_e_le w).symm

variable {a b : ZeroCell dicategory}

/-- A word as a 1-morphism. -/
def ofWord (a b : ZeroCell dicategory) (w : List (Option Bool)) : HomBicategory dicategory a b :=
  ⟨(⟨w⟩ : Discrete words.carrier), rfl, rfl⟩

/-- The word of a 1-morphism. -/
def word (D : HomBicategory dicategory a b) : List (Option Bool) :=
  Discrete.as (α := words.carrier) D.1

/-- The source and the target of a 2-morphism as words. -/
def ends {D E : HomBicategory dicategory a b} (h : D ⟶ E) :
    List (Option Bool) × List (Option Bool) :=
  (Discrete.as (α := Cell₂ words) h.1).1

/-- A 2-morphism goes from the word of its source to the word of its target. -/
theorem ends_eq {D E : HomBicategory dicategory a b} (h : D ⟶ E) : ends h = (word D, word E) :=
  Prod.ext (congrArg (Discrete.as (α := words.carrier)) h.2.1)
    (congrArg (Discrete.as (α := words.carrier)) h.2.2)

/-- The source and the target of the 2-morphisms between which a 3-morphism goes, as words. -/
def isoEnds {D E : HomBicategory dicategory a b} {h k : D ⟶ E} (_ : h ≅ k) :
    List (Option Bool) × List (Option Bool) :=
  ends h

end StatementNotions.Blanks
