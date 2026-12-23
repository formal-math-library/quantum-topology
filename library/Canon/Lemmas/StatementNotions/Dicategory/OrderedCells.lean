/-
An ordered commutative monoid as the 2-cells of a dicategory object.
-/
import Canon.Lemmas.FieldTheoryResults.BraidedDicategory
import Canon.FieldTheoryResults.Dicategory
import Mathlib.Algebra.Order.Group.Nat

/-!
# An ordered commutative monoid as the 2-cells of a dicategory object

An ordered commutative monoid `A` gives a dicategory object of categories with one 0-cell and one
1-cell. Its 2-cells are the elements of `A`, composed by addition, and its 3-cells the inequalities.

## Main definitions

* `StatementNotions.OrderedCells.dicategory A`: the dicategory object.
-/

noncomputable section

namespace StatementNotions.OrderedCells

open CategoryTheory FieldTheoryResults ConcreteTwoCategory Dicategory BraidedDicategory

/-- The elements of an ordered monoid, as the objects of a category. -/
@[ext]
structure Element (A : Type) where
  /-- The element. -/
  val : A

variable (A : Type) [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]

instance : Category (Element A) where
  Hom x y := PLift (x.val ≤ y.val)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance : Quiver.IsThin (Element A) := fun x y =>
  inferInstanceAs (Subsingleton (PLift (x.val ≤ y.val)))

instance : MonoidalCategory (Element A) where
  tensorObj x y := ⟨x.val + y.val⟩
  tensorHom f g := ⟨add_le_add f.down g.down⟩
  whiskerLeft x _ _ g := ⟨add_le_add_right g.down x.val⟩
  whiskerRight f y := ⟨add_le_add_left f.down y.val⟩
  tensorUnit := ⟨0⟩
  associator x y z := eqToIso (Element.ext (add_assoc x.val y.val z.val))
  leftUnitor x := eqToIso (Element.ext (zero_add x.val))
  rightUnitor x := eqToIso (Element.ext (add_zero x.val))

instance : BraidedCategory (Element A) where
  braiding x y := eqToIso (Element.ext (add_comm x.val y.val))

/-- All diagrams of inequalities commute. -/
theorem coherent :
    VerticalCoherence (transformations (Element A)) ∧
      CompositionCoherence (transformations (Element A)) ∧
      AssociatorCoherence (transformations (Element A)) ∧
      PentagonCoherence (transformations (Element A)) ∧
      PassCoherence (transformations (Element A)) ∧
      SwitchIdentityCoherence (transformations (Element A)) ∧
      IdentityExpansionCoherence (transformations (Element A)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

/-- The family of the element `0` is invertible. -/
theorem isInvertibleFamily (u : (transformations (Element A)).C₁ ⟶ (transformations (Element A)).C₂)
    (h : ∀ D, Hom.obj u D = (⟨0⟩ : Element A)) :
    IsInvertibleFamily (transformations (Element A)) u :=
  have e (D) : (Hom.obj u D).val + (Hom.obj u D).val = 0 := by
    rw [h D]
    exact add_zero 0
  ⟨u, toPoint_ext _ _, toPoint_ext _ _, fun D => eqToIso (Element.ext (e D)),
    fun D => eqToIso (Element.ext (e D)), isTwoIso_of_natural fun _ => Subsingleton.elim _ _,
    isTwoIso_of_natural fun _ => Subsingleton.elim _ _, fun _ => isEqToHom_point _,
    fun _ => isEqToHom_point _, fun _ => isEqToHom_point _, fun _ => isEqToHom_point _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- An ordered commutative monoid as the 2-cells of a dicategory object of categories. -/
def dicategory : Dicategory ConcreteTwoCategory.cat.{0, 0} where
  toTransformations := transformations (Element A)
  leftId_invertible := isInvertibleFamily A _ fun _ => rfl
  rightId_invertible := isInvertibleFamily A _ fun _ => rfl
  vertical := (coherent A).1
  composition := (coherent A).2.1
  associator := (coherent A).2.2.1
  pentagon := (coherent A).2.2.2.1
  pass := (coherent A).2.2.2.2.1
  switchIdentity := (coherent A).2.2.2.2.2.1
  identityExpansion := (coherent A).2.2.2.2.2.2

end StatementNotions.OrderedCells
