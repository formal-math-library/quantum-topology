/-
Charges as the 2-cells of a dicategory object.
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.StatementNotions.Dicategory.Companions
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Charges of 2-cells

A dicategory object of categories with one 0-cell and one 1-cell. Its 2-cells are natural numbers,
their charges, which add under composition. The 3-cells from a charge to itself are the integers,
composed by addition, and there are none between different charges. All isomorphisms of cells are
zero.

## Main definitions

* `StatementNotions.Charges.dicategory`: the dicategory object.
* `StatementNotions.Charges.ofCharge`, `StatementNotions.Charges.number`: the 2-morphism of a charge, and
  the integer of a 3-morphism.
-/

noncomputable section

namespace StatementNotions.Charges

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory BraidedDicategory HomBicategory

/-- The charge of a 2-cell. -/
@[ext]
structure Charge where
  /-- The number. -/
  val : ℕ

/-- A morphism of charges: an integer, if they are equal. -/
@[ext]
structure Charge.Hom (m n : Charge) where
  /-- The integer. -/
  number : ℤ
  eq : m = n

instance : Category Charge where
  Hom := Charge.Hom
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.number + g.number, f.eq.trans g.eq⟩
  id_comp _ := Charge.Hom.ext (zero_add _)
  comp_id _ := Charge.Hom.ext (add_zero _)
  assoc _ _ _ := Charge.Hom.ext (add_assoc _ _ _)

/-- The integer zero as an isomorphism of equal charges. -/
abbrev zeroIso {m n : Charge} (h : m = n) : m ≅ n where
  hom := ⟨0, h⟩
  inv := ⟨0, h.symm⟩

/-- Charges add, and the unit has no charge. -/
instance : MonoidalCategory Charge where
  tensorObj m n := ⟨m.val + n.val⟩
  tensorHom f g := ⟨f.number + g.number, by rw [f.eq, g.eq]⟩
  whiskerLeft m _ _ g := ⟨g.number, by rw [g.eq]⟩
  whiskerRight f n := ⟨f.number, by rw [f.eq]⟩
  tensorUnit := ⟨0⟩
  associator m n k := zeroIso (Charge.ext (Nat.add_assoc _ _ _))
  leftUnitor m := zeroIso (Charge.ext (Nat.zero_add _))
  rightUnitor m := zeroIso (Charge.ext (Nat.add_zero _))
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := Charge.Hom.ext (add_add_add_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := Charge.Hom.ext <| by
    change f.number + g.number + h.number + 0 = 0 + (f.number + (g.number + h.number))
    rw [add_zero, zero_add, add_assoc]
  leftUnitor_naturality f := Charge.Hom.ext ((add_zero _).trans (zero_add _).symm)
  rightUnitor_naturality f := Charge.Hom.ext ((add_zero _).trans (zero_add _).symm)
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : BraidedCategory Charge where
  braiding _ _ := zeroIso (Charge.ext (Nat.add_comm _ _))
  braiding_naturality_right _ _ _ _ := Charge.Hom.ext ((add_zero _).trans (zero_add _).symm)
  braiding_naturality_left _ _ := Charge.Hom.ext ((add_zero _).trans (zero_add _).symm)
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- All diagrams of zeros commute. -/
theorem coherent :
    VerticalCoherence (transformations Charge) ∧ CompositionCoherence (transformations Charge) ∧
      AssociatorCoherence (transformations Charge) ∧ PentagonCoherence (transformations Charge) ∧
      PassCoherence (transformations Charge) ∧ SwitchIdentityCoherence (transformations Charge) ∧
      IdentityExpansionCoherence (transformations Charge) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact rfl

/-- The left identities are invertible. -/
theorem leftId_invertible :
    IsInvertibleFamily (transformations Charge) (transformations Charge).leftId :=
  ⟨(transformations Charge).leftId, toPoint_ext _ _, toPoint_ext _ _, fun _ => Iso.refl _,
    fun _ => Iso.refl _, isTwoIso_of_natural fun _ => rfl, isTwoIso_of_natural fun _ => rfl,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨rfl, rfl⟩⟩

/-- The right identities are invertible. -/
theorem rightId_invertible :
    IsInvertibleFamily (transformations Charge) (transformations Charge).rightId :=
  ⟨(transformations Charge).rightId, toPoint_ext _ _, toPoint_ext _ _, fun _ => Iso.refl _,
    fun _ => Iso.refl _, isTwoIso_of_natural fun _ => rfl, isTwoIso_of_natural fun _ => rfl,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => ⟨rfl, rfl⟩⟩

/-- Charges as the 2-cells of a dicategory object of categories. -/
def dicategory : Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := transformations Charge
  leftId_invertible := leftId_invertible
  rightId_invertible := rightId_invertible
  vertical := coherent.1
  composition := coherent.2.1
  associator := coherent.2.2.1
  pentagon := coherent.2.2.2.1
  pass := coherent.2.2.2.2.1
  switchIdentity := coherent.2.2.2.2.2.1
  identityExpansion := coherent.2.2.2.2.2.2

/-! ### Morphisms -/

/-- The only 0-cell. -/
abbrev base : ZeroCell dicategory := (⟨⟨⟩⟩ : Discrete PUnit)

/-- The only 1-morphism. -/
def loop : HomBicategory dicategory base base := ⟨(⟨⟨⟩⟩ : Discrete PUnit), rfl, rfl⟩

/-- The 2-morphism of a charge. -/
def ofCharge (n : ℕ) : loop ⟶ loop := ⟨(⟨n⟩ : Charge), rfl, rfl⟩

variable {D E : HomBicategory dicategory base base} {f g : D ⟶ E}

/-- The integer of a 3-morphism. -/
def number (α : f ⟶ g) : ℤ := Charge.Hom.number α.1

theorem number_ext {α β : f ⟶ g} (h : number α = number β) : α = β := Subtype.ext (Charge.Hom.ext h)

end StatementNotions.Charges
