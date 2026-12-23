/-
Lengths as the 2-cells of a dicategory object.
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.StatementNotions.Dicategory.Companions

/-!
# Lengths of 2-cells

A dicategory object of categories with one 0-cell and one 1-cell. Its 2-cells are natural numbers,
their lengths, which add under composition, and there is exactly one morphism between any two
lengths. An identity has length `1`, so the length of a composite shows how many 2-cells it is
composed of, although all of them are isomorphic.

## Main definitions

* `StatementNotions.Lengths.dicategory`: the dicategory object.
* `StatementNotions.Lengths.length`, `StatementNotions.Lengths.lengths`: the length of a 2-morphism, and
  the lengths of two isomorphic ones.

## Main results

* `StatementNotions.Lengths.length_assocOne`: all associators have the same length.
-/

noncomputable section

namespace StatementNotions.Lengths

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory BraidedDicategory HomBicategory

/-- The length of a 2-cell. -/
structure Length where
  /-- The number. -/
  val : ℕ

/-- There is exactly one morphism between any two lengths. -/
instance : Category Length where
  Hom _ _ := PUnit
  id _ := ⟨⟩
  comp _ _ := ⟨⟩

/-- The isomorphism between two lengths. -/
abbrev lengthIso (m n : Length) : m ≅ n := ⟨⟨⟩, ⟨⟩, rfl, rfl⟩

/-- Lengths add, and the unit has length `1`. -/
instance : MonoidalCategory Length where
  tensorObj m n := ⟨m.val + n.val⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorUnit := ⟨1⟩
  associator _ _ _ := lengthIso _ _
  leftUnitor _ := lengthIso _ _
  rightUnitor _ := lengthIso _ _

instance : BraidedCategory Length where
  braiding _ _ := lengthIso _ _

/-- Any two morphisms of lengths with the same ends are equal. -/
theorem hom_eq {m n : (cells Length).C₂.carrier} (f g : m ⟶ n) : f = g := rfl

/-- All diagrams of lengths commute. -/
theorem coherent : VerticalCoherence (transformations Length) ∧
    CompositionCoherence (transformations Length) ∧ AssociatorCoherence (transformations Length) ∧
      PentagonCoherence (transformations Length) ∧ PassCoherence (transformations Length) ∧
        SwitchIdentityCoherence (transformations Length) ∧
          IdentityExpansionCoherence (transformations Length) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    constructor <;> intro <;> intros <;> first | exact hom_eq _ _ | exact Subsingleton.elim _ _

/-- A family of lengths is invertible. -/
theorem isInvertibleFamily (u : (cells Length).C₁ ⟶ (cells Length).C₂) :
    IsInvertibleFamily (transformations Length) u :=
  ⟨u, toPoint_ext _ _, toPoint_ext _ _, fun _ => lengthIso _ _, fun _ => lengthIso _ _,
    isTwoIso_of_natural fun _ => hom_eq _ _, isTwoIso_of_natural fun _ => hom_eq _ _,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨hom_eq _ _, hom_eq _ _⟩⟩

/-- Lengths as 2-cells of a dicategory object of categories. -/
def dicategory : Dicategory cat.{0, 0} where
  toTransformations := transformations Length
  leftId_invertible := isInvertibleFamily _
  rightId_invertible := isInvertibleFamily _
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

/-! ### Morphisms -/

variable {a b c d : ZeroCell dicategory}

instance : Subsingleton (ZeroCell dicategory) := inferInstanceAs (Subsingleton (Discrete PUnit))

instance : Subsingleton (HomBicategory dicategory a b) :=
  inferInstanceAs (Subsingleton {_D : Discrete PUnit // _})

/-- The length of a 2-morphism. -/
def length {D E : HomBicategory dicategory a b} (f : D ⟶ E) : ℕ := Length.val f.1

/-- The lengths of the two 2-morphisms between which an isomorphism goes. -/
def lengths {D E : HomBicategory dicategory a b} {f g : D ⟶ E} (_ : f ≅ g) : ℕ × ℕ :=
  (length f, length g)

/-- All associators have the same length, as there is only one 1-morphism. -/
theorem length_assocOne (D : HomBicategory dicategory a b) (F : HomBicategory dicategory b c)
    (G : HomBicategory dicategory c d) (X : HomBicategory dicategory a a) :
    length (assocOne D F G) = length (assocOne X X X) := by
  obtain rfl := Subsingleton.elim a b
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim a d
  obtain rfl := Subsingleton.elim D X
  obtain rfl := Subsingleton.elim D F
  obtain rfl := Subsingleton.elim D G
  rfl

end StatementNotions.Lengths
