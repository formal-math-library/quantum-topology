import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Mathlib.CategoryTheory.Equivalence

/-!
# Actions carried along an equivalence

An action of a monoidal category on a category passes along an equivalence to any equivalent
category, and both functors of the equivalence are then linear.

## Main definitions

* `Canon.leftActionOfEquivalence`, `Canon.rightActionOfEquivalence`: the actions carried along;
* `Canon.leftLinearFunctorOfEquivalence`, `Canon.leftLinearInverseOfEquivalence` and their right
  analogues: the two functors of the equivalence as linear functors.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N] (e : M ≌ N)

/-- Acting on the unit of an equivalence and on its inverse gives inverse morphisms. -/
@[reassoc (attr := simp)]
theorem actionHomRight_unit_unitInv [MonoidalLeftAction C M] (c : C) (m : M) :
    c ⊴ₗ e.unit.app m ≫ c ⊴ₗ e.unitInv.app m = 𝟙 _ := by
  rw [← MonoidalLeftAction.actionHomRight_comp]
  simp

@[reassoc (attr := simp)]
theorem actionHomRight_unitInv_unit [MonoidalLeftAction C M] (c : C) (m : M) :
    c ⊴ₗ e.unitInv.app m ≫ c ⊴ₗ e.unit.app m = 𝟙 _ := by
  rw [← MonoidalLeftAction.actionHomRight_comp]
  simp

/-- The left action carried along an equivalence: an object `c` sends `n` to the image of
`c ⊙ₗ m`, for `m` the object corresponding to `n`. -/
@[instance_reducible]
def leftActionOfEquivalence [MonoidalLeftAction C M] : MonoidalLeftAction C N where
  actionObj c n := e.functor.obj (c ⊙ₗ e.inverse.obj n)
  actionHomLeft f n := e.functor.map (f ⊵ₗ e.inverse.obj n)
  actionHomRight c _ _ g := e.functor.map (c ⊴ₗ e.inverse.map g)
  actionHom f g := e.functor.map (f ⊙ₗₘ e.inverse.map g)
  actionAssocIso a b n :=
    e.functor.mapIso
      { hom := (αₗ a b (e.inverse.obj n)).hom ≫ a ⊴ₗ e.unit.app (b ⊙ₗ e.inverse.obj n)
        inv := a ⊴ₗ e.unitInv.app (b ⊙ₗ e.inverse.obj n) ≫ (αₗ a b (e.inverse.obj n)).inv
        hom_inv_id := by simp
        inv_hom_id := by simp }
  actionUnitIso n := e.functor.mapIso (λₗ (e.inverse.obj n)) ≪≫ e.counitIso.app n
  actionHom_def f g := by
    simp [← Functor.map_comp, MonoidalLeftAction.actionHom_def]
  actionHomRight_id c n := by simp
  id_actionHomLeft c n := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [MonoidalLeftAction.actionHom_comp]
  actionAssocIso_hom_naturality {a a' b b' n n'} f g h := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp]
    congr 1
    simp [MonoidalLeftAction.actionHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.actionHomRight_comp]
  actionUnitIso_hom_naturality {n n'} f := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      Functor.map_comp_assoc]
    simp
  whiskerLeft_actionHomLeft c _ _ f n := by
    simp [← Functor.map_comp, MonoidalLeftAction.actionHomRight_comp]
  whiskerRight_actionHomLeft c f n := by
    simp [← Functor.map_comp, MonoidalLeftAction.action_exchange_assoc]
  associator_actionHom a b c n := by
    simp [← Functor.map_comp, MonoidalLeftAction.actionHomRight_comp]
  leftUnitor_actionHom c n := by
    simp
  rightUnitor_actionHom c n := by
    simp [← Functor.map_comp]
    simp [MonoidalLeftAction.actionHomRight_comp]

/-- The functor of the equivalence is linear for the action carried along it. -/
@[instance_reducible]
def leftLinearFunctorOfEquivalence [MonoidalLeftAction C M] :
    letI := leftActionOfEquivalence (C := C) e
    e.functor.LeftLinear C :=
  letI := leftActionOfEquivalence (C := C) e
  leftLinearOfIso
    (fun c m ↦ e.functor.mapIso
      { hom := c ⊴ₗ e.unitInv.app m
        inv := c ⊴ₗ e.unit.app m
        hom_inv_id := by simp [← MonoidalLeftAction.actionHomRight_comp]
        inv_hom_id := by simp [← MonoidalLeftAction.actionHomRight_comp] })
    (fun f m ↦ by
      change e.functor.map _ ≫ _ = _
      simp [← Functor.map_comp, MonoidalLeftAction.action_exchange])
    (fun c _ _ f ↦ by
      change e.functor.map _ ≫ _ = _
      simp [← Functor.map_comp, ← MonoidalLeftAction.actionHomRight_comp])
    (fun a b m ↦ by
      change e.functor.map _ ≫ _ = e.functor.map _ ≫ e.functor.map _ ≫ _
      simp [← Functor.map_comp, ← MonoidalLeftAction.actionHomRight_comp])
    (fun m ↦ by
      change e.functor.map _ ≫ _ = e.functor.map _ ≫ _
      simp [Equivalence.counit_app_functor])

/-- The inverse of the equivalence is linear for the action carried along it. -/
@[instance_reducible]
def leftLinearInverseOfEquivalence [MonoidalLeftAction C M] :
    letI := leftActionOfEquivalence (C := C) e
    e.inverse.LeftLinear C :=
  letI := leftActionOfEquivalence (C := C) e
  leftLinearOfIso (fun c n ↦ e.unitIso.app (c ⊙ₗ e.inverse.obj n))
    (fun f n ↦ by
      change _ = _ ≫ e.inverse.map (e.functor.map _)
      simp)
    (fun c _ _ f ↦ by
      change _ = _ ≫ e.inverse.map (e.functor.map _)
      simp)
    (fun a b n ↦ by
      change _ ≫ e.inverse.map (e.functor.map _) = _
      simp
      rfl)
    (fun n ↦ by
      change _ = _ ≫ e.inverse.map (e.functor.map _ ≫ _)
      simp)

@[reassoc (attr := simp)]
theorem actionHomLeft_unit_unitInv [MonoidalRightAction C M] (m : M) (c : C) :
    e.unit.app m ⊵ᵣ c ≫ e.unitInv.app m ⊵ᵣ c = 𝟙 _ := by
  rw [← MonoidalRightAction.comp_actionHomLeft]
  simp

@[reassoc (attr := simp)]
theorem actionHomLeft_unitInv_unit [MonoidalRightAction C M] (m : M) (c : C) :
    e.unitInv.app m ⊵ᵣ c ≫ e.unit.app m ⊵ᵣ c = 𝟙 _ := by
  rw [← MonoidalRightAction.comp_actionHomLeft]
  simp

/-- The right action carried along an equivalence: an object `c` sends `n` to the image of
`m ⊙ᵣ c`, for `m` the object corresponding to `n`. -/
@[instance_reducible]
def rightActionOfEquivalence [MonoidalRightAction C M] : MonoidalRightAction C N where
  actionObj n c := e.functor.obj (e.inverse.obj n ⊙ᵣ c)
  actionHomLeft g c := e.functor.map (e.inverse.map g ⊵ᵣ c)
  actionHomRight n _ _ f := e.functor.map (e.inverse.obj n ⊴ᵣ f)
  actionHom g f := e.functor.map (e.inverse.map g ⊙ᵣₘ f)
  actionAssocIso n a b :=
    e.functor.mapIso
      { hom := (αᵣ (e.inverse.obj n) a b).hom ≫ e.unit.app (e.inverse.obj n ⊙ᵣ a) ⊵ᵣ b
        inv := e.unitInv.app (e.inverse.obj n ⊙ᵣ a) ⊵ᵣ b ≫ (αᵣ (e.inverse.obj n) a b).inv
        hom_inv_id := by simp
        inv_hom_id := by simp }
  actionUnitIso n := e.functor.mapIso (ρᵣ (e.inverse.obj n)) ≪≫ e.counitIso.app n
  actionHom_def g f := by
    simp [← Functor.map_comp, MonoidalRightAction.actionHom_def]
  actionHomRight_id c n := by simp
  id_actionHomLeft c n := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [MonoidalRightAction.actionHom_comp]
  actionAssocIso_hom_naturality {n n' a a' b b'} h f g := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp]
    congr 1
    simp [MonoidalRightAction.actionHom_def, MonoidalCategory.tensorHom_def,
      ← MonoidalRightAction.action_exchange, MonoidalRightAction.comp_actionHomLeft]
    simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
      MonoidalRightAction.action_exchange]
  actionUnitIso_hom_naturality {n n'} f := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
      Functor.map_comp_assoc]
    simp
  actionHomRight_whiskerRight f c n := by
    simp [← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft]
  whiskerRight_actionHomLeft c _ _ f n := by
    simp [← Functor.map_comp, MonoidalRightAction.action_exchange_assoc]
  actionHom_associator a b c n := by
    simp [← Functor.map_comp, MonoidalRightAction.comp_actionHomLeft]
  actionHom_leftUnitor c n := by
    simp [← Functor.map_comp]
    simp [MonoidalRightAction.comp_actionHomLeft]
  actionHom_rightUnitor c n := by
    simp

/-- The functor of the equivalence is linear for the right action carried along it. -/
@[instance_reducible]
def rightLinearFunctorOfEquivalence [MonoidalRightAction C M] :
    letI := rightActionOfEquivalence (C := C) e
    e.functor.RightLinear C :=
  letI := rightActionOfEquivalence (C := C) e
  rightLinearOfIso
    (fun m c ↦ e.functor.mapIso
      { hom := e.unitInv.app m ⊵ᵣ c
        inv := e.unit.app m ⊵ᵣ c
        hom_inv_id := by simp
        inv_hom_id := by simp })
    (fun m _ _ f ↦ by
      change e.functor.map _ ≫ _ = _
      simp [← Functor.map_comp, MonoidalRightAction.action_exchange])
    (fun f c ↦ by
      change e.functor.map _ ≫ _ = _
      simp [← Functor.map_comp, ← MonoidalRightAction.comp_actionHomLeft])
    (fun m a b ↦ by
      change e.functor.map _ ≫ _ = e.functor.map _ ≫ e.functor.map _ ≫ _
      simp [← Functor.map_comp, ← MonoidalRightAction.comp_actionHomLeft])
    (fun m ↦ by
      change e.functor.map _ ≫ _ = e.functor.map _ ≫ _
      simp [Equivalence.counit_app_functor])

/-- The inverse of the equivalence is linear for the right action carried along it. -/
@[instance_reducible]
def rightLinearInverseOfEquivalence [MonoidalRightAction C M] :
    letI := rightActionOfEquivalence (C := C) e
    e.inverse.RightLinear C :=
  letI := rightActionOfEquivalence (C := C) e
  rightLinearOfIso (fun n c ↦ e.unitIso.app (e.inverse.obj n ⊙ᵣ c))
    (fun n _ _ f ↦ by
      change _ = _ ≫ e.inverse.map (e.functor.map _)
      simp)
    (fun f c ↦ by
      change _ = _ ≫ e.inverse.map (e.functor.map _)
      simp)
    (fun n a b ↦ by
      change _ ≫ e.inverse.map (e.functor.map _) = _
      simp
      rfl)
    (fun n ↦ by
      change _ = _ ≫ e.inverse.map (e.functor.map _ ≫ _)
      simp)

end Canon
