import Canon.TensorCat.DrinfeldCenter
import Canon.Lemmas.DrinfeldCenter.Dual
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Sets acting on free sets over a commutative monoid

A module category whose full centre is known: the category of sets acts by products on the free
sets over a commutative monoid `N`, and every set carries exactly one half-braiding, the swap.

* `TensorCat.FullCentreWitness.FreeActSet N`: the free sets over `N`, given by their bases.
* `TensorCat.FullCentreWitness.setCentre X`, `setAlgebra X`: a set with the swap, and a monoid as
  an algebra of the centre of sets.
-/

namespace TensorCat.FullCentreWitness

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open DrinfeldCenter (forget halfBraiding)

/-- The free sets over a commutative monoid, with their bases. -/
structure FreeActSet (N : Type) [CommMonoid N] where
  /-- The basis. -/
  basis : Type

variable {N : Type} [CommMonoid N]

instance : Category (FreeActSet N) where
  Hom X Y := X.basis → N × Y.basis
  id X x := (1, x)
  comp f g x := ((f x).1 * (g (f x).2).1, (g (f x).2).2)
  id_comp f := by funext x; simp
  comp_id f := by funext x; simp
  assoc f g h := by funext x; exact Prod.ext (mul_assoc _ _ _) rfl

/-- Sets act on free sets by multiplying the basis. -/
@[reducible]
def FreeActSet.action : MonoidalLeftAction (Type) (FreeActSet N) where
  actionObj c m := ⟨c × m.basis⟩
  actionHomLeft f m := fun p => (1, (f p.1, p.2))
  actionHomRight c _ _ g := fun p => ((g p.2).1, (p.1, (g p.2).2))
  actionHom f g := fun p => ((g p.2).1, (f p.1, (g p.2).2))
  actionAssocIso c d m :=
    { hom := fun p => (1, (p.1.1, (p.1.2, p.2)))
      inv := fun p => (1, ((p.1, p.2.1), p.2.2))
      hom_inv_id := funext fun _ => Prod.ext (one_mul 1) rfl
      inv_hom_id := funext fun _ => Prod.ext (one_mul 1) rfl }
  actionUnitIso m :=
    { hom := fun p => (1, p.2)
      inv := fun p => (1, (PUnit.unit, p))
      hom_inv_id := funext fun _ => Prod.ext (one_mul 1) rfl
      inv_hom_id := funext fun _ => Prod.ext (one_mul 1) rfl }
  actionHom_def f g := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  actionHomRight_id c m := rfl
  id_actionHomLeft c m := rfl
  actionHom_comp f₁ f₂ g₁ g₂ := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  actionAssocIso_hom_naturality f g h := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  actionUnitIso_hom_naturality f := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  whiskerLeft_actionHomLeft c _ _ f m := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  whiskerRight_actionHomLeft c f m := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  associator_actionHom a b c m := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  leftUnitor_actionHom c m := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl
  rightUnitor_actionHom c m := funext fun _ => Prod.ext (by simp [CategoryStruct.comp]) rfl

attribute [local instance] FreeActSet.action

/-- A set with its swap, in the centre of the category of sets. -/
abbrev setCentre (X : Type) : DrinfeldCenter (Type) :=
  show DrinfeldCenter (Type) from (Center.ofBraided (Type)).obj X

/-- Every half-braiding of a set at another is the swap. -/
theorem halfBraiding_apply (Z : DrinfeldCenter (Type)) (U : Type) (z : (forget (Type)).obj Z)
    (u : U) : (halfBraiding Z U).hom (z, u) = (u, z) := by
  let f : 𝟙_ (Type) ⟶ U := ↾fun _ => u
  let p : (forget (Type)).obj Z ⊗ 𝟙_ (Type) := (z, PUnit.unit)
  have h := ConcreteCategory.congr_hom (DrinfeldCenter.halfBraiding_naturality Z f) p
  have h1 : (halfBraiding Z (𝟙_ (Type))).hom p = _ := ConcreteCategory.congr_hom
    (HalfBraiding.β_tensorUnit_hom_eq (show Center (Type) from Z).2) p
  exact h.trans (congrArg (fun w => (f ▷ _) w) h1)

/-- A map of sets commutes with all half-braidings. -/
theorem comm_of_sets {Z Z' : DrinfeldCenter (Type)}
    (f : (forget (Type)).obj Z ⟶ (forget (Type)).obj Z') (U : Type) :
    f ▷ U ≫ (halfBraiding Z' U).hom = (halfBraiding Z U).hom ≫ U ◁ f := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  obtain ⟨z, u⟩ := p
  exact (halfBraiding_apply Z' U (f z) u).trans
    (congrArg (fun w => (U ◁ f) w) (halfBraiding_apply Z U z u)).symm

/-- A monoid as an algebra of the centre of sets. -/
noncomputable abbrev setAlgebra (X : Type) [Monoid X] : MonObj (setCentre X) where
  one := DrinfeldCenter.homMk (X := 𝟙_ _) (↾fun _ : PUnit => (1 : X)) (comm_of_sets _)
  mul := DrinfeldCenter.homMk (X := setCentre X ⊗ setCentre X)
    (↾fun p : X × X => p.1 * p.2) (comm_of_sets _)
  one_mul := (forget (Type)).map_injective
    (ConcreteCategory.hom_ext _ _ fun p => _root_.one_mul (M := X) p.2)
  mul_one := (forget (Type)).map_injective
    (ConcreteCategory.hom_ext _ _ fun p => _root_.mul_one (M := X) p.1)
  mul_assoc := (forget (Type)).map_injective
    (ConcreteCategory.hom_ext _ _ fun p => _root_.mul_assoc (G := X) p.1.1 p.1.2 p.2)

end TensorCat.FullCentreWitness
