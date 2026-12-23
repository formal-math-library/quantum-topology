import Canon.TensorCat.BraidedModule

/-!
# The one-point braided module category

Every braided monoidal category acts on the category with one object and one morphism, and the
identities make this a braided module category.

* `PointModule.action`: the action; `PointModule.braided`: the braided module category.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalRightAction

namespace PointModule

variable (A : Type u) [Category.{v} A] [MonoidalCategory A]

/-- The action on the category with one object. -/
@[reducible]
def action : MonoidalRightAction A (Discrete PUnit.{u + 1}) where
  actionObj d _ := d
  actionHomLeft f _ := f
  actionHomRight d {_ _} _ := 𝟙 d
  actionHom f _ := f
  actionAssocIso d _ _ := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- The braided module category with one object. -/
def braided [BraidedCategory A] :
    letI := action A
    TensorCat.BraidedModuleCategory A (Discrete PUnit.{u + 1}) :=
  letI := action A
  { aut := fun _ _ => Iso.refl _
    aut_naturality := fun _ _ => Subsingleton.elim _ _
    aut_action := fun _ _ _ => Subsingleton.elim _ _
    aut_tensor := fun _ _ _ => Subsingleton.elim _ _ }

end PointModule
