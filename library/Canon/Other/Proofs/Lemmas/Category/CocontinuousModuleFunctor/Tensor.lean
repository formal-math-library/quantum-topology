import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Composition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction

/-!
# Module functors into the acting category tensored with a module category

A cocontinuous module functor `φ` from `M` to `C` and an object `l` of a `C`-module category `L`
give the module functor `m ↦ φ m ⊙ₗ l` from `M` to `L`. This is a balanced functor over `C`,
cocontinuous and linear in each variable.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  (hL : ∀ l : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C l : C ⥤ L))

/-- The bifunctor sending `φ` and `l` to `m ↦ φ m ⊙ₗ l`. -/
noncomputable def tensorShrink : ShrinkHoms (CocontinuousModuleFunctor k C M C) ⥤ L ⥤
    ShrinkHoms (CocontinuousModuleFunctor k C M L) :=
  (ShrinkHoms.equivalence _).inverse ⋙ compFunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj (actFunctor hL) ⋙
      (Functor.whiskeringRight _ _ _).obj (ShrinkHoms.equivalence _).functor

theorem app_tensorShrink_map {X X' : ShrinkHoms (CocontinuousModuleFunctor k C M C)} (f : X ⟶ X')
    (l : L) (m : M) :
    app ((ShrinkHoms.inverse _).map (((tensorShrink hL).map f).app l)) m =
      app ((ShrinkHoms.inverse _).map f) m ⊵ₗ l :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

theorem app_tensorShrink_obj_map (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) {l l' : L}
    (g : l ⟶ l') (m : M) :
    app ((ShrinkHoms.inverse _).map (((tensorShrink hL).obj X).map g)) m =
      (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ⊴ₗ g :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

variable (hLl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))
  [HasColimitsOfSize.{v, v} C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [IsBilinearAction k C C] [IsBilinearAction k C L]

include hLl in
/-- The bifunctor is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_tensorShrink :
    IsCocontinuousBilinear k (tensorShrink (M := M) hL) := by
  have := fun c ↦ (hLl c).preservesColimits
  refine ⟨fun X ↦ ⟨⟨fun {l l' g g'} ↦ shrink_hom_ext fun m ↦ ?_⟩,
    ⟨fun {l l'} g r ↦ shrink_hom_ext fun m ↦ ?_⟩,
    preservesColimitsOfSize_of_evaluation _ fun m ↦ ?_⟩,
    fun l ↦ ⟨⟨fun {X X' f f'} ↦ shrink_hom_ext fun m ↦ ?_⟩,
    ⟨fun {X X'} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
    preservesColimitsOfSize_of_evaluation _ fun m ↦ ?_⟩⟩
  · have := (hLl ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)).additive
    exact (app_tensorShrink_obj_map hL X (g + g') m).trans
      (((MonoidalLeftAction.actionLeft L _).map_add).trans
      ((congrArg₂ (· + ·) (app_tensorShrink_obj_map hL X g m).symm
        (app_tensorShrink_obj_map hL X g' m).symm).trans (app_inverse_map_add _ _ m).symm))
  · have := (hLl ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)).linear
    exact (app_tensorShrink_obj_map hL X (r • g) m).trans
      (((MonoidalLeftAction.actionLeft L _).map_smul r g).trans
      ((congrArg (r • ·) (app_tensorShrink_obj_map hL X g m).symm).trans
        (app_inverse_map_smul r _ m).symm))
  · let e : MonoidalLeftAction.actionLeft L ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) ≅
      (tensorShrink hL).obj X ⋙ (ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙
        (evaluation M L).obj m :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦
        (Category.comp_id _).trans ((app_tensorShrink_obj_map hL X g m).symm.trans
          (Category.id_comp _).symm)
    exact preservesColimits_of_natIso e
  · have := (hL l).additive
    exact (app_tensorShrink_map hL (f + f') l m).trans
      ((congrArg (MonoidalLeftAction.actionRight C l).map (app_inverse_map_add f f' m)).trans
      (((MonoidalLeftAction.actionRight C l).map_add).trans
      ((congrArg₂ (· + ·) (app_tensorShrink_map hL f l m).symm
        (app_tensorShrink_map hL f' l m).symm).trans (app_inverse_map_add _ _ m).symm)))
  · have := (hL l).linear
    exact (app_tensorShrink_map hL (r • f) l m).trans
      ((congrArg (MonoidalLeftAction.actionRight C l).map (app_inverse_map_smul r f m)).trans
      (((MonoidalLeftAction.actionRight C l).map_smul r _).trans
      ((congrArg (r • ·) (app_tensorShrink_map hL f l m).symm).trans
        (app_inverse_map_smul r _ m).symm)))
  · refine ⟨fun {J} _ ↦ ?_⟩
    have := (hL l).preservesColimits
    have := preservesColimitsOfShape_evaluation (k := k) (C := C) (M := M) (L := C) (J := J) m
    let e : ((ShrinkHoms.equivalence _).inverse ⋙ forget k C M C ⋙ (evaluation M C).obj m) ⋙
        MonoidalLeftAction.actionRight C l ≅
      (tensorShrink hL).flip.obj l ⋙ (ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙
        (evaluation M L).obj m :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans ((app_tensorShrink_map hL f l m).symm.trans
          (Category.id_comp _).symm)
    exact preservesColimitsOfShape_of_natIso (J := J) e

omit [Preadditive L] [Linear k L] [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)] [HasColimitsOfSize.{v, v} C]
  [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [IsBilinearAction k C C] [IsBilinearAction k C L] in
/-- The compatibility of the balancing with the lineators. -/
theorem tensorBalance_comm (φ : CocontinuousModuleFunctor k C M C) (c : C) (l : L)
    (c' : C) (m : M) :
    let x := φ.obj.functor
    ((αₗ c' (x.obj m ⊗ c) l).inv ≫ ((α_ c' (x.obj m) c).inv ≫ μₗ x c' m ▷ c) ⊵ₗ l) ≫
        (αₗ (x.obj (c' ⊙ₗ m)) c l).hom =
      c' ⊴ₗ (αₗ (x.obj m) c l).hom ≫ (αₗ c' (x.obj m) (c ⊙ₗ l)).inv ≫
        μₗ x c' m ⊵ₗ (c ⊙ₗ l) := by
  intro x
  have h1 : ∀ {p q : C} (g : p ⟶ q), (g ▷ c) ⊵ₗ l ≫ (αₗ q c l).hom =
      (αₗ p c l).hom ≫ g ⊵ₗ (c ⊙ₗ l) := fun g ↦ by simp
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, Category.assoc, h1,
    ← cancel_epi (αₗ c' (x.obj m ⊗ c) l).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi ((α_ c' (x.obj m) c).hom ⊵ₗ l),
    MonoidalLeftAction.associator_actionHom_assoc, Iso.hom_inv_id_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  rfl

section Balanced

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]

/-- The balancing `(φ m ⊗ c) ⊙ₗ l ≅ φ m ⊙ₗ (c ⊙ₗ l)`. -/
noncomputable def tensorBalance (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (c : C)
    (l : L) :
    ((tensorShrink hL).obj (X ⊙ᵣ c)).obj l ≅ ((tensorShrink hL).obj X).obj (c ⊙ₗ l) :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M L)).mapIso (isoMk
    (F := comp (ShrinkHoms.fromShrinkHoms (X ⊙ᵣ c)) (actObj hL l))
    (G := comp (ShrinkHoms.fromShrinkHoms X) (actObj hL (c ⊙ₗ l)))
    (NatIso.ofComponents (fun m ↦ αₗ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) c l)
      fun {m m'} g ↦ by
        change ((ShrinkHoms.fromShrinkHoms X).obj.functor.map g ▷ c) ⊵ₗ l ≫ _ =
          _ ≫ (ShrinkHoms.fromShrinkHoms X).obj.functor.map g ⊵ₗ (c ⊙ₗ l)
        simp)
    fun c' m ↦ tensorBalance_comm (ShrinkHoms.fromShrinkHoms X) c l c' m)

omit [HasColimitsOfSize.{v, v} C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [IsBilinearAction k C C] [IsBilinearAction k C L] in
theorem app_tensorBalance_hom (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (c : C)
    (l : L) (m : M) :
    app ((ShrinkHoms.inverse _).map (tensorBalance hL X c l).hom) m =
      (αₗ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) c l).hom :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

/-- The balanced functor sending `φ` and `l` to `m ↦ φ m ⊙ₗ l`. -/
noncomputable def tensorBalanced : BalancedFunctor k C
    (ShrinkHoms (CocontinuousModuleFunctor k C M C)) L
    (ShrinkHoms (CocontinuousModuleFunctor k C M L)) where
  toFunctor := tensorShrink hL
  rightExactLinear_left X := IsCocontinuousLinear.isRightExactLinear k
    ((isCocontinuousBilinear_tensorShrink hL hLl).cocontinuousLinear_left X)
  rightExactLinear_right l := IsCocontinuousLinear.isRightExactLinear k
    ((isCocontinuousBilinear_tensorShrink hL hLl).cocontinuousLinear_right l)
  balance := tensorBalance hL
  balance_naturality_left {X X'} f c l := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m
    rw [app_tensorShrink_map, app_tensorBalance_hom, app_tensorBalance_hom, app_tensorShrink_map,
      shrinkHoms_inverse_rightActionHomLeft]
    exact (show ∀ {p q : C} (g : p ⟶ q), (g ▷ c) ⊵ₗ l ≫ (αₗ q c l).hom =
      (αₗ p c l).hom ≫ g ⊵ₗ (c ⊙ₗ l) from fun g ↦ by simp) _
  balance_naturality_middle X {c c'} f l := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m
    rw [app_tensorShrink_map, app_tensorBalance_hom, app_tensorBalance_hom,
      app_tensorShrink_obj_map, shrinkHoms_inverse_rightActionHomRight]
    exact (show ∀ y : C, (y ◁ f) ⊵ₗ l ≫ (αₗ y c' l).hom =
      (αₗ y c l).hom ≫ y ⊴ₗ (f ⊵ₗ l) from fun y ↦ by simp) _
  balance_naturality_right X c {l l'} g := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m
    rw [app_tensorShrink_obj_map, app_tensorBalance_hom, app_tensorBalance_hom,
      app_tensorShrink_obj_map]
    exact (show ∀ y : C, (y ⊗ c) ⊴ₗ g ≫ (αₗ y c l').hom =
      (αₗ y c l).hom ≫ y ⊴ₗ (c ⊴ₗ g) from fun y ↦ by
        rw [MonoidalLeftAction.tensor_actionHomRight]; simp) _
  pentagon X c c' l := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m ≫
        app ((ShrinkHoms.inverse _).map _) m
    rw [app_tensorBalance_hom, app_tensorShrink_obj_map, app_tensorShrink_map,
      app_tensorBalance_hom, app_tensorBalance_hom, shrinkHoms_inverse_rightAssoc_hom]
    exact (show ∀ y : C, (αₗ y (c ⊗ c') l).hom ≫ y ⊴ₗ (αₗ c c' l).hom =
      (α_ y c c').inv ⊵ₗ l ≫ (αₗ (y ⊗ c) c' l).hom ≫ (αₗ y c (c' ⊙ₗ l)).hom from fun y ↦ by
        rw [← MonoidalLeftAction.associator_actionHom,
          ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
          MonoidalLeftAction.id_actionHomLeft, Category.id_comp]) _
  triangle X l := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp]
    change app ((ShrinkHoms.inverse _).map _) m ≫ app ((ShrinkHoms.inverse _).map _) m =
      app ((ShrinkHoms.inverse _).map _) m
    rw [app_tensorBalance_hom, app_tensorShrink_obj_map, app_tensorShrink_map,
      shrinkHoms_inverse_rightUnit_hom]
    change _ = (ρ_ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)).hom ⊵ₗ l
    exact (MonoidalLeftAction.rightUnitor_actionHom _ l).symm

end Balanced

end Canon.CocontinuousModuleFunctor
