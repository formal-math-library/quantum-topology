/-
A dicategory object whose 2-cells are words.
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.FieldTheoryResults.Dicategory

/-!
# Words as 2-cells

A dicategory object of categories with one 0-cell and one 1-cell. Its 2-cells are the words in two
letters, composed by writing one after the other, and there is exactly one morphism between any two
words. So the order in which 2-cells are composed can be read off, although all orders are
isomorphic.

## Main definitions

* `StatementNotions.Words.dicategory`: the dicategory object.
-/

noncomputable section

namespace StatementNotions.Words

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory BraidedDicategory

/-- A word in two letters. -/
structure Word where
  /-- The letters. -/
  letters : List Bool

/-- There is exactly one morphism between any two words. -/
instance : Category Word where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The isomorphism between two words. -/
abbrev wordIso (v w : Word) : v ≅ w := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- Words are written one after the other. -/
instance : MonoidalCategory Word where
  tensorObj v w := ⟨v.letters ++ w.letters⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorUnit := ⟨[]⟩
  associator _ _ _ := wordIso _ _
  leftUnitor _ := wordIso _ _
  rightUnitor _ := wordIso _ _

/-- Two words written in either order are isomorphic. -/
instance : BraidedCategory Word where
  braiding _ _ := wordIso _ _

/-- Any two morphisms of words with the same ends are equal. -/
theorem hom_eq {v w : (cells Word).C₂.carrier} (f g : v ⟶ w) : f = g := rfl

/-- All diagrams of words commute. -/
theorem coherent :
    VerticalCoherence (transformations Word) ∧ CompositionCoherence (transformations Word) ∧
      AssociatorCoherence (transformations Word) ∧ PentagonCoherence (transformations Word) ∧
      PassCoherence (transformations Word) ∧ SwitchIdentityCoherence (transformations Word) ∧
      IdentityExpansionCoherence (transformations Word) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    constructor <;> intro <;> intros <;> first | exact hom_eq _ _ | exact Subsingleton.elim _ _

/-- A family of words is invertible. -/
theorem isInvertibleFamily (u : (cells Word).C₁ ⟶ (cells Word).C₂) :
    IsInvertibleFamily (transformations Word) u :=
  ⟨u, toPoint_ext _ _, toPoint_ext _ _, fun _ => wordIso _ _, fun _ => wordIso _ _,
    isTwoIso_of_natural fun _ => hom_eq _ _, isTwoIso_of_natural fun _ => hom_eq _ _,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨hom_eq _ _, hom_eq _ _⟩⟩

/-- Words as 2-cells of a dicategory object of categories. -/
def dicategory : Dicategory cat.{0, 0} where
  toTransformations := transformations Word
  leftId_invertible := isInvertibleFamily _
  rightId_invertible := isInvertibleFamily _
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

end StatementNotions.Words
