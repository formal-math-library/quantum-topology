import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Graded sets with an action

Sets graded by the group of order three and carrying an action of it that keeps the degree form a
braided category, `(x, y) ↦ (|x| • y, x)`, that is not symmetric.

* `GradedAction`: the category.
* `GradedAction.group`: the group graded by itself, a monoid object.
* `GradedAction.torsor`: the group in degree zero, acting on itself by translations.
-/

open CategoryTheory MonoidalCategory

/-- A set with a degree in the group of order three and an action that keeps the degree. -/
structure GradedAction where
  /-- The elements. -/
  carrier : Type
  /-- The degree. -/
  deg : carrier → ZMod 3
  /-- The action. -/
  act : ZMod 3 → carrier → carrier
  /-- The action keeps the degree. -/
  deg_act : ∀ g x, deg (act g x) = deg x
  /-- Zero acts trivially. -/
  act_zero : ∀ x, act 0 x = x
  /-- A sum acts by the two in turn. -/
  act_add : ∀ g h x, act (g + h) x = act g (act h x)

namespace GradedAction

/-- A map that keeps degrees and commutes with the actions. -/
@[ext]
structure Hom (X Y : GradedAction) where
  /-- The map. -/
  map : X.carrier → Y.carrier
  /-- It keeps degrees. -/
  deg_map : ∀ x, Y.deg (map x) = X.deg x
  /-- It commutes with the actions. -/
  map_act : ∀ g x, map (X.act g x) = Y.act g (map x)

instance : Category GradedAction where
  Hom := Hom
  id X := ⟨fun x => x, fun _ => rfl, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.map (f.map x), fun x => (g.deg_map _).trans (f.deg_map x),
    fun a x => (congrArg g.map (f.map_act a x)).trans (g.map_act a _)⟩

theorem hom_ext {X Y : GradedAction} {f g : X ⟶ Y} (h : ∀ x, f.map x = g.map x) : f = g :=
  Hom.ext (funext h)

/-- An isomorphism from a bijection that keeps degrees and commutes with the actions. -/
def isoMk {X Y : GradedAction} (e : X.carrier ≃ Y.carrier) (hd : ∀ x, Y.deg (e x) = X.deg x)
    (ha : ∀ g x, e (X.act g x) = Y.act g (e x)) : X ≅ Y where
  hom := ⟨e, hd, ha⟩
  inv := ⟨e.symm, fun y => by rw [← hd, e.apply_symm_apply],
    fun g y => e.injective (by rw [ha, e.apply_symm_apply, e.apply_symm_apply])⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

/-- The product, with added degrees and the diagonal action. -/
abbrev tensor (X Y : GradedAction) : GradedAction where
  carrier := X.carrier × Y.carrier
  deg p := X.deg p.1 + Y.deg p.2
  act g p := (X.act g p.1, Y.act g p.2)
  deg_act g p := by rw [X.deg_act, Y.deg_act]
  act_zero p := by rw [X.act_zero, Y.act_zero]
  act_add g h p := by rw [X.act_add, Y.act_add]

instance : MonoidalCategoryStruct GradedAction where
  tensorObj := tensor
  whiskerLeft X _ _ f := ⟨fun p => (p.1, f.map p.2),
    fun p => congrArg (X.deg p.1 + ·) (f.deg_map p.2),
    fun g p => congrArg (Prod.mk (X.act g p.1)) (f.map_act g p.2)⟩
  whiskerRight f Y := ⟨fun p => (f.map p.1, p.2),
    fun p => congrArg (· + Y.deg p.2) (f.deg_map p.1),
    fun g p => congrArg (·, Y.act g p.2) (f.map_act g p.1)⟩
  tensorUnit := ⟨Unit, fun _ => 0, fun _ x => x, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  associator _ _ _ := isoMk (Equiv.prodAssoc _ _ _) (fun _ => (add_assoc _ _ _).symm)
    fun _ _ => rfl
  leftUnitor _ := isoMk (Equiv.punitProd _) (fun _ => (zero_add _).symm) fun _ _ => rfl
  rightUnitor _ := isoMk (Equiv.prodPUnit _) (fun _ => (add_zero _).symm) fun _ _ => rfl

instance : MonoidalCategory GradedAction :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := fun _ _ => hom_ext fun _ => rfl)
    (id_tensorHom := fun _ _ _ _ => hom_ext fun _ => rfl)
    (tensorHom_id := fun _ _ => hom_ext fun _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext fun _ => rfl)
    (associator_naturality := fun _ _ _ => hom_ext fun _ => rfl)
    (leftUnitor_naturality := fun _ => hom_ext fun _ => rfl)
    (rightUnitor_naturality := fun _ => hom_ext fun _ => rfl)
    (pentagon := fun _ _ _ _ => hom_ext fun _ => rfl)
    (triangle := fun _ _ => hom_ext fun _ => rfl)

instance : BraidedCategory GradedAction where
  braiding X Y := isoMk
    { toFun := fun p => (Y.act (X.deg p.1) p.2, p.1)
      invFun := fun q => (q.2, Y.act (-X.deg q.2) q.1)
      left_inv := fun p => by simp [← Y.act_add, Y.act_zero]
      right_inv := fun q => by simp [← Y.act_add, Y.act_zero] }
    (fun p => (congrArg (· + X.deg p.1) (Y.deg_act _ p.2)).trans (add_comm _ _))
    (fun g p => Prod.ext (by
      change Y.act (X.deg (X.act g p.1)) (Y.act g p.2) = Y.act g (Y.act (X.deg p.1) p.2)
      rw [X.deg_act, ← Y.act_add, ← Y.act_add, add_comm]) rfl)
  braiding_naturality_right X Y Z f := hom_ext fun p =>
    Prod.ext (f.map_act (X.deg p.1) p.2).symm rfl
  braiding_naturality_left {X Y} f Z := hom_ext fun p =>
    Prod.ext (congrArg (Z.act · p.2) (f.deg_map p.1)) rfl
  hexagon_forward X Y Z := hom_ext fun _ => rfl
  hexagon_reverse X Y Z := hom_ext fun p =>
    Prod.ext (Prod.ext (Z.act_add _ _ p.2.2) rfl) rfl

/-- The group graded by itself, with the trivial action. -/
abbrev group : GradedAction where
  carrier := ZMod 3
  deg x := x
  act _ x := x
  deg_act _ _ := rfl
  act_zero _ := rfl
  act_add _ _ _ := rfl

/-- The group in degree zero, acting on itself by translations. -/
abbrev torsor : GradedAction where
  carrier := ZMod 3
  deg _ := 0
  act g x := g + x
  deg_act _ _ := rfl
  act_zero := zero_add
  act_add g h x := add_assoc g h x

/-- The group is a monoid object by its addition. -/
instance : MonObj group where
  one := ⟨fun _ => (0 : ZMod 3), fun _ => rfl, fun _ _ => rfl⟩
  mul := ⟨fun p => (p.1 + p.2 : ZMod 3), fun _ => rfl, fun _ _ => rfl⟩
  one_mul := hom_ext fun p => zero_add (show ZMod 3 from p.2)
  mul_one := hom_ext fun p => add_zero (show ZMod 3 from p.1)
  mul_assoc := hom_ext fun p => add_assoc (show ZMod 3 from p.1.1) p.1.2 p.2

end GradedAction
