/-
Dicategory objects with thin 2-cells from preordered semigroups.
-/
import Canon.Lemmas.FieldTheoryResults.ThinDicategory
import Canon.FieldTheoryResults.Dicategory

/-!
# Dicategory objects with thin 2-cells

A preordered semigroup with an element that is a unit up to the preorder gives a dicategory object
of categories with one 0-cell, the elements as 1-cells and the inequalities as 2-cells.

## Main definitions

* `FieldTheoryResults.ThinDicategory.dicategory`: the dicategory object.
-/

noncomputable section

namespace FieldTheoryResults.ThinDicategory

open CategoryTheory ConcreteTwoCategory Dicategory

variable (S : SubunitalSemigroup)

/-- All diagrams of inequalities commute. -/
theorem coherent :
    VerticalCoherence (transformations S) ∧ CompositionCoherence (transformations S) ∧
      AssociatorCoherence (transformations S) ∧ PentagonCoherence (transformations S) ∧
      PassCoherence (transformations S) ∧ SwitchIdentityCoherence (transformations S) ∧
      IdentityExpansionCoherence (transformations S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals constructor <;> intro <;> intros <;> exact Subsingleton.elim _ _

variable {S} in
/-- A family of inequalities that hold in both directions is invertible. -/
theorem isInvertibleFamily (u : (cells S).C₁ ⟶ (cells S).C₂)
    (h : ∀ D, S.le (Hom.obj u D).as.1.2 (Hom.obj u D).as.1.1) :
    IsInvertibleFamily (transformations S) u :=
  ⟨toDiscrete (fun D => (⟨((Hom.obj u D).as.1.2, (Hom.obj u D).as.1.1), h D⟩ : Cell₂ S))
      (fun m => by obtain rfl := Discrete.ext (Discrete.eq_of_hom m); rfl),
    discrete_ext _ _ fun _ => rfl, discrete_ext _ _ fun _ => rfl,
    fun _ => cellIso _ rfl, fun _ => cellIso _ rfl, isTwoIso_discrete, isTwoIso_discrete,
    fun _ => isEqToHom_discrete _, fun _ => isEqToHom_discrete _,
    fun _ => isEqToHom_discrete _, fun _ => isEqToHom_discrete _,
    fun _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A preordered semigroup with a unit up to the preorder as a dicategory object of categories. -/
def dicategory (h : ∀ a, S.le a (S.mul S.e a)) (h' : ∀ a, S.le a (S.mul a S.e)) :
    Dicategory cat.{0, 0} where
  toTransformations := transformations S
  leftId_invertible := isInvertibleFamily _ fun D => h D.as
  rightId_invertible := isInvertibleFamily _ fun D => h' D.as
  vertical := (coherent S).1
  composition := (coherent S).2.1
  associator := (coherent S).2.2.1
  pentagon := (coherent S).2.2.2.1
  pass := (coherent S).2.2.2.2.1
  switchIdentity := (coherent S).2.2.2.2.2.1
  identityExpansion := (coherent S).2.2.2.2.2.2

end FieldTheoryResults.ThinDicategory
