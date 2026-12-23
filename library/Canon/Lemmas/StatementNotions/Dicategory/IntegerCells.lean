/-
The integers as the 3-cells of a dicategory object.
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.FieldTheoryResults.Dicategory
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# The integers as the 3-cells of a dicategory object

The integers give a dicategory object of categories with one 0-cell, one 1-cell and one 2-cell. Its
3-cells are the integers, composed by addition, and all isomorphisms of cells are zero.

## Main definitions

* `StatementNotions.IntegerCells.dicategory`: the dicategory object.
-/

noncomputable section

namespace StatementNotions.IntegerCells

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory BraidedDicategory

/-- The object of a category whose morphisms are the integers. -/
inductive Point : Type
  | point

instance : Category Point where
  Hom _ _ := ℤ
  id _ := (0 : ℤ)
  comp m n := (m + n : ℤ)
  id_comp n := zero_add n
  comp_id n := add_zero n
  assoc := add_assoc

/-- The integer of a morphism. -/
def val {x y : Point} (f : x ⟶ y) : ℤ := f

instance : MonoidalCategory Point where
  tensorObj _ _ := .point
  tensorHom f g := (val f + val g : ℤ)
  whiskerLeft _ _ _ g := val g
  whiskerRight f _ := val f
  tensorUnit := .point
  associator _ _ _ := Iso.refl _
  leftUnitor _ := ⟨(0 : ℤ), (0 : ℤ), rfl, rfl⟩
  rightUnitor _ := ⟨(0 : ℤ), (0 : ℤ), rfl, rfl⟩
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := add_add_add_comm (val f₁) (val f₂) (val g₁) (val g₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := by
    change val f + val g + val h + 0 = 0 + (val f + (val g + val h))
    ring
  leftUnitor_naturality f := (add_zero (val f)).trans (zero_add (val f)).symm
  rightUnitor_naturality f := (add_zero (val f)).trans (zero_add (val f)).symm
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : BraidedCategory Point where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := (add_zero (val f)).trans (zero_add (val f)).symm
  braiding_naturality_left f _ := (add_zero (val f)).trans (zero_add (val f)).symm
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- All diagrams of zeros commute. -/
theorem coherent :
    VerticalCoherence (transformations Point) ∧ CompositionCoherence (transformations Point) ∧
      AssociatorCoherence (transformations Point) ∧ PentagonCoherence (transformations Point) ∧
      PassCoherence (transformations Point) ∧ SwitchIdentityCoherence (transformations Point) ∧
      IdentityExpansionCoherence (transformations Point) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact rfl

/-- A family of 2-cells whose morphisms are zero is invertible. -/
theorem isInvertibleFamily (u : (transformations Point).C₁ ⟶ (transformations Point).C₂)
    (h : ∀ {D E} (f : D ⟶ E), val (Hom.map u f) = 0) :
    IsInvertibleFamily (transformations Point) u :=
  have key {D E} (f : D ⟶ E) : val (Hom.map u f) + val (Hom.map u f) + 0 = 0 + 0 := by rw [h]; rfl
  ⟨u, toPoint_ext _ _, toPoint_ext _ _, fun _ => Iso.refl _, fun _ => Iso.refl _,
    isTwoIso_of_natural fun f => key f, isTwoIso_of_natural fun f => key f,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨rfl, rfl⟩⟩

/-- The integers as the 3-cells of a dicategory object of categories. -/
def dicategory : Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := transformations Point
  leftId_invertible := isInvertibleFamily _ fun _ => rfl
  rightId_invertible := isInvertibleFamily _ fun _ => rfl
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

end StatementNotions.IntegerCells
