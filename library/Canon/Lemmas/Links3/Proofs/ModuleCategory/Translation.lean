import Canon.Other.Proofs.Lemmas.Category.FreeModuleCategory.Translation
import Canon.Published3.ModuleCategory.ObjectModuleFunctor

/-!
# Module endofunctors of a free module category

If `c ↦ c ⊙ₗ m` is an equivalence of `C` with the module category `M`, then the proofs have for each
object `a` a module endofunctor of `M` with the value `a` at `m`. It carries the official module
functor of `m` to that of `a`.

## Main result

* `Published3.Links.FreeModuleCategory.nonempty_comp_translation_iso`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Published3.Links.FreeModuleCategory

universe w v u v' u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u'}
  [Category.{v'} M] [MonoidalLeftAction C M]

section

variable (m : M) [(actionRight C m).IsEquivalence]

/-- The coordinate of `x ⊙ₗ m` is `x`. -/
noncomputable def coordAction (x : C) : (actionRight C m).inv.obj (x ⊙ₗ m) ≅ x :=
  (actionRight C m).asEquivalence.unitIso.symm.app x

theorem coordAction_naturality {x y : C} (f : x ⟶ y) :
    (actionRight C m).inv.map (f ⊵ₗ m) ≫ (coordAction m y).hom = (coordAction m x).hom ≫ f :=
  (actionRight C m).asEquivalence.unitIso.inv.naturality f

/-- Acting with the coordinate of `x ⊙ₗ m`. -/
theorem coordAction_action (x : C) :
    (coordAction m x).hom ⊵ₗ m = (Canon.coordIso C m (x ⊙ₗ m)).hom :=
  (actionRight C m).asEquivalence.counit_app_functor x |>.symm

/-- Coordinates are compatible with the action. -/
theorem coordAction_tensor (c x : C) :
    (coordAction m (c ⊗ x)).hom = (actionRight C m).inv.map (αₗ c x m).hom ≫
      (Canon.coordμ m c (x ⊙ₗ m)).inv ≫ c ◁ (coordAction m x).hom := by
  refine (actionRight C m).map_injective ?_
  show (coordAction m (c ⊗ x)).hom ⊵ₗ m = ((actionRight C m).inv.map (αₗ c x m).hom ≫
      (Canon.coordμ m c (x ⊙ₗ m)).inv ≫ c ◁ (coordAction m x).hom) ⊵ₗ m
  have h : (Canon.coordμ m c (x ⊙ₗ m)).inv ⊵ₗ m ≫ (αₗ c _ m).hom ≫
      c ⊴ₗ (Canon.coordIso C m (x ⊙ₗ m)).hom = (Canon.coordIso C m (c ⊙ₗ x ⊙ₗ m)).hom := by
    rw [← Canon.coordμ_hom_comp, inv_hom_actionHomLeft_assoc]
  rw [coordAction_action, comp_actionHomLeft, comp_actionHomLeft, whiskerLeft_actionHomLeft,
    coordAction_action, reassoc_of% h, ← Category.assoc, Canon.coordIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end

variable [Preadditive M] [Linear k M] [Preadditive C] [Linear k C] (m : M)
  [(actionRight C m).IsEquivalence] [(actionRight C m).Additive]
  [Functor.Linear k (actionRight C m)] (a : M) [(actionRight C a).Additive]
  [Functor.Linear k (actionRight C a)] [Limits.PreservesFiniteColimits (actionRight C a)]

/-- **The module endofunctor with the value `a` at the generator `m`** carries the official module
functor `c ↦ c ⊙ₗ m` to the official module functor `c ↦ c ⊙ₗ a`. -/
theorem nonempty_comp_translation_iso :
    letI := Canon.ModuleFunctor.compLeftLinear (C := C) ((objectModuleFunctor C M).obj m).toFunctor
      (Canon.translation (k := k) (C := C) m a).functor
    Nonempty ((⟨((objectModuleFunctor C M).obj m).toFunctor ⋙
      (Canon.translation (k := k) (C := C) m a).functor⟩ : ModuleFunctor C C M) ≅
        (objectModuleFunctor C M).obj a) := by
  let := Canon.ModuleFunctor.compLeftLinear (C := C) ((objectModuleFunctor C M).obj m).toFunctor
    (Canon.translation (k := k) (C := C) m a).functor
  refine ⟨ModuleFunctor.isoMk (NatIso.ofComponents
    (fun x => (actionRight C a).mapIso (coordAction m x)) fun {x y} f => ?_) fun c x => ?_⟩
  · show (actionRight C m).inv.map (f ⊵ₗ m) ⊵ₗ a ≫ (coordAction m y).hom ⊵ₗ a =
      (coordAction m x).hom ⊵ₗ a ≫ f ⊵ₗ a
    rw [← comp_actionHomLeft, coordAction_naturality, comp_actionHomLeft]
  · show (coordAction m (c ⊗ x)).hom ⊵ₗ a ≫ (αₗ c x a).hom =
      ((actionRight C m).inv.map (αₗ c x m).hom ⊵ₗ a ≫ (Canon.coordμ m c (x ⊙ₗ m)).inv ⊵ₗ a ≫
        (αₗ c _ a).hom) ≫ c ⊴ₗ (coordAction m x).hom ⊵ₗ a
    rw [coordAction_tensor, comp_actionHomLeft, comp_actionHomLeft, whiskerLeft_actionHomLeft]
    simp

end Published3.Links.FreeModuleCategory
