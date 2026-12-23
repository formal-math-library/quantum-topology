/-
The action of the target category on functors over the Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Basic
import Canon.TensorCat.ModuleCategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The action on functors over the Drinfeld centre

The category `C` acts on `TensorCat.ModFunctor k P` by `(c ⊙ₗ G) x = c ⊗ G x`: the value of a
central object is moved across `c` with its half-braiding.

* `TensorCat.ModFunctor.actObj`: the functor `x ↦ c ⊗ G x` over the centre;
* `TensorCat.ModFunctor.leftAction`, `TensorCat.ModFunctor.actionLinear`: the action.
-/

universe w v₁ u₁ v₂ u₂

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory DrinfeldCenter Functor.LaxMonoidal Functor.OplaxMonoidal

namespace ModFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  {k : Type w} [Ring k] [Linear k C] [Linear k D]
  {P : DrinfeldCenter D ⥤ DrinfeldCenter C} [P.Monoidal]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The functor `x ↦ c ⊗ G x` over the centre. -/
def actObj (c : C) (G : ModFunctor k P) : ModFunctor k P where
  toFunctor := G.toFunctor ⋙ tensorLeft c
  additive := inferInstance
  linear := inferInstance
  iso Z x := (α_ ((value P).obj Z) c (G.toFunctor.obj x)).symm ≪≫
    whiskerRightIso (swap P Z c) (G.toFunctor.obj x) ≪≫
      α_ c ((value P).obj Z) (G.toFunctor.obj x) ≪≫ whiskerLeftIso c (G.iso Z x)
  iso_naturality_left {Z Z'} f x := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, swap_naturality_left,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, G.iso_naturality_left,
      MonoidalCategory.whiskerLeft_comp]
  iso_naturality_right Z {x x'} f := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      G.iso_naturality_right, MonoidalCategory.whiskerLeft_comp]
  iso_assoc Z Z' x := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, swap_tensor_left]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, G.iso_assoc Z Z' x]
    calc _ = 𝟙 _ ⊗≫ (value P).obj Z ◁ (swap P Z' c).hom ▷ G.toFunctor.obj x ⊗≫
            ((swap P Z c).hom ▷ ((value P).obj Z' ⊗ G.toFunctor.obj x) ≫
              (c ⊗ (value P).obj Z) ◁ (G.iso Z' x).hom) ⊗≫
            c ◁ (G.iso Z ((forget D).obj Z' ⊗ x)).hom := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  iso_unit x := by
    dsimp [-forget_obj_tensor, -forget_obj_unit]
    simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, swap_unit_left]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, G.iso_unit x]
    monoidal

/-- A morphism of `C` acts on functors over the centre. -/
def actHomLeft {c c' : C} (f : c ⟶ c') (G : ModFunctor k P) : actObj c G ⟶ actObj c' G :=
  homMk (fun x => f ▷ G.toFunctor.obj x)
    (fun g => whisker_exchange f (G.toFunctor.map g))
    (fun Z x => by
      dsimp [actObj, -forget_obj_tensor, -forget_obj_unit]
      simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        swap_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
        whisker_exchange])

/-- An object of `C` acts on morphisms of functors over the centre. -/
def actHomRight (c : C) {G G' : ModFunctor k P} (f : G ⟶ G') : actObj c G ⟶ actObj c G' :=
  homMk (fun x => c ◁ app f x)
    (fun g => by
      dsimp [actObj, -forget_obj_tensor, -forget_obj_unit]
      simp only [← MonoidalCategory.whiskerLeft_comp, app_naturality])
    (fun Z x => by
      dsimp [actObj, -forget_obj_tensor, -forget_obj_unit]
      simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, app_comm,
        MonoidalCategory.whiskerLeft_comp])

/-- The associativity isomorphism of the action. -/
def actAssoc (c c' : C) (G : ModFunctor k P) : actObj (c ⊗ c') G ≅ actObj c (actObj c' G) :=
  isoMk (fun x => α_ c c' (G.toFunctor.obj x))
    (fun g => associator_naturality_right c c' (G.toFunctor.map g))
    (fun Z x => by
      dsimp [actObj, -forget_obj_tensor, -forget_obj_unit]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
        Category.assoc, swap_tensor_right]
      monoidal)

/-- The unit isomorphism of the action. -/
def actUnit (G : ModFunctor k P) : actObj (𝟙_ C) G ≅ G :=
  isoMk (fun x => λ_ (G.toFunctor.obj x)) (fun g => leftUnitor_naturality (G.toFunctor.map g))
    (fun Z x => by
      dsimp [actObj, -forget_obj_tensor, -forget_obj_unit]
      simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc, swap_unit_right]
      monoidal)

/-- The action of `C` on functors over the centre: `(c ⊙ₗ G) x = c ⊗ G x`. -/
instance leftAction : MonoidalLeftAction C (ModFunctor k P) where
  actionObj := actObj
  actionHomLeft := actHomLeft
  actionHomRight := actHomRight
  actionAssocIso := actAssoc
  actionUnitIso := actUnit
  actionHom_def _ _ := rfl
  actionHomRight_id c G := hom_ext fun x => MonoidalCategory.whiskerLeft_id c _
  id_actionHomLeft c G := hom_ext fun x => id_whiskerRight c _
  actionHom_comp f₁ f₂ g₁ g₂ := hom_ext fun x => by
    change (f₁ ≫ f₂) ▷ _ ≫ _ ◁ (app g₁ x ≫ app g₂ x) =
      (f₁ ▷ _ ≫ _ ◁ app g₁ x) ≫ f₂ ▷ _ ≫ _ ◁ app g₂ x
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whisker_exchange_assoc]
  actionAssocIso_hom_naturality f g h := hom_ext fun x => by
    change ((f ⊗ₘ g) ▷ _ ≫ _ ◁ app h x) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ f ▷ _ ≫ _ ◁ (g ▷ _ ≫ _ ◁ app h x)
    simp [tensorHom_def]
  actionUnitIso_hom_naturality f := hom_ext fun x => (leftUnitor_naturality (app f x)).symm
  whiskerLeft_actionHomLeft c {c' c''} f G := hom_ext fun x => by
    change (c ◁ f) ▷ _ = (α_ _ _ _).hom ≫ c ◁ (f ▷ _) ≫ (α_ _ _ _).inv
    simp
  whiskerRight_actionHomLeft c'' f G := hom_ext fun x => by
    change (f ▷ c'') ▷ _ = (α_ _ _ _).hom ≫ f ▷ (c'' ⊗ _) ≫ (α_ _ _ _).inv
    simp
  associator_actionHom c₁ c₂ c₃ G := hom_ext fun x => by
    exact pentagon c₁ c₂ c₃ (G.toFunctor.obj x)
  leftUnitor_actionHom c G := hom_ext fun x => by
    change (λ_ c).hom ▷ _ = (α_ _ _ _).hom ≫ (λ_ _).hom
    monoidal
  rightUnitor_actionHom c G := hom_ext fun x => by
    change (ρ_ c).hom ▷ _ = (α_ _ _ _).hom ≫ c ◁ (λ_ _).hom
    monoidal

open MonoidalLeftAction

/-- The structure isomorphisms of `c ⊙ₗ G`. -/
theorem action_iso_hom (c : C) (G : ModFunctor k P) (Z : DrinfeldCenter D) (x : D) :
    ((c ⊙ₗ G).iso Z x).hom =
      (α_ ((value P).obj Z) c (G.toFunctor.obj x)).inv ≫
        (swap P Z c).hom ▷ G.toFunctor.obj x ≫ (α_ c _ _).hom ≫ c ◁ (G.iso Z x).hom := rfl

/-- The action on functors over the centre is bilinear. -/
instance actionLinear : ActionLinear k C (ModFunctor k P) where
  add_actionHomLeft f g _ := hom_ext fun _ => MonoidalPreadditive.add_whiskerRight (f := f) (g := g)
  actionHomRight_add _ _ _ f g := hom_ext fun x =>
    MonoidalPreadditive.whiskerLeft_add (app f x) (app g x)
  smul_actionHomLeft r _ _ f _ := hom_ext fun _ => MonoidalLinear.smul_whiskerRight r f _
  actionHomRight_smul r _ _ _ f := hom_ext fun x => MonoidalLinear.whiskerLeft_smul _ r (app f x)

end ModFunctor

end TensorCat
