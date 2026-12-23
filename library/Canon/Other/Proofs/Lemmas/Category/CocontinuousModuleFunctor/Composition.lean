import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Bimodule
import Canon.Other.Proofs.Lemmas.Category.FreeModuleCategory.Translation

/-!
# Composition of cocontinuous module functors

Cocontinuous module functors compose, cocontinuously and linearly in each of the two variables on
their copies with small spaces of morphisms. Composed with the functors acting on a fixed object,
the module functors into the acting category give module functors into every module category.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  {K : Type u₄} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction C K]

/-- The composite of two cocontinuous module functors, the first applied first. -/
def comp (φ : CocontinuousModuleFunctor k C M L) (ψ : CocontinuousModuleFunctor k C L K) :
    CocontinuousModuleFunctor k C M K :=
  letI := ModuleFunctor.compLeftLinear (C := C) φ.obj.functor ψ.obj.functor
  of (φ.obj.functor ⋙ ψ.obj.functor) (φ.isCocontinuousLinear.comp ψ.isCocontinuousLinear)

/-- A morphism of the first factor of a composite. -/
def compMapLeft {φ φ' : CocontinuousModuleFunctor k C M L} (α : φ ⟶ φ')
    (ψ : CocontinuousModuleFunctor k C L K) : comp φ ψ ⟶ comp φ' ψ :=
  homMk (Functor.whiskerRight α.hom.natTrans ψ.obj.functor) fun c m ↦ by
    change (μₗ ψ.obj.functor c _ ≫ ψ.obj.functor.map _) ≫ ψ.obj.functor.map (app α (c ⊙ₗ m)) =
      c ⊴ₗ ψ.obj.functor.map (app α m) ≫ μₗ ψ.obj.functor c _ ≫ ψ.obj.functor.map _
    rw [Category.assoc, ← Functor.map_comp, app_μₗ, Functor.map_comp,
      μₗ_naturality_right_assoc]

/-- A morphism of the second factor of a composite. -/
def compMapRight (φ : CocontinuousModuleFunctor k C M L)
    {ψ ψ' : CocontinuousModuleFunctor k C L K} (β : ψ ⟶ ψ') : comp φ ψ ⟶ comp φ ψ' :=
  homMk (Functor.whiskerLeft φ.obj.functor β.hom.natTrans) fun c m ↦ by
    change (μₗ ψ.obj.functor c _ ≫ ψ.obj.functor.map (μₗ φ.obj.functor c m)) ≫
        app β (φ.obj.functor.obj (c ⊙ₗ m)) =
      c ⊴ₗ app β (φ.obj.functor.obj m) ≫ μₗ ψ'.obj.functor c _ ≫ ψ'.obj.functor.map _
    rw [Category.assoc, β.hom.natTrans.naturality, app_μₗ_assoc]

/-- Composition, as a bifunctor. -/
@[simps]
def compFunctor : CocontinuousModuleFunctor k C M L ⥤ CocontinuousModuleFunctor k C L K ⥤
    CocontinuousModuleFunctor k C M K where
  obj φ :=
    { obj := comp φ
      map := compMapRight φ
      map_id := fun _ ↦ hom_ext fun _ ↦ rfl
      map_comp := fun _ _ ↦ hom_ext fun _ ↦ rfl }
  map α :=
    { app := compMapLeft α
      naturality := fun _ _ β ↦ hom_ext fun m ↦ (β.hom.natTrans.naturality (app α m)).symm }
  map_id _ := NatTrans.ext (funext fun ψ ↦ hom_ext fun _ ↦ ψ.obj.functor.map_id _)
  map_comp _ _ := NatTrans.ext (funext fun ψ ↦ hom_ext fun _ ↦ ψ.obj.functor.map_comp _ _)

attribute [local instance] MonoidalCategory.selfLeftAction

variable [Preadditive C] [Linear k C]

/-- Acting on a fixed object, as a module functor out of the acting category. -/
def actObj (hL : ∀ l : L, IsCocontinuousLinear k (actionRight C l)) (l : L) :
    CocontinuousModuleFunctor k C C L :=
  letI := actionRightLeftLinear (C := C) l
  of (actionRight C l) (hL l)

/-- Acting, as a functor into module functors out of the acting category. -/
@[simps]
def actFunctor (hL : ∀ l : L, IsCocontinuousLinear k (actionRight C l)) :
    L ⥤ CocontinuousModuleFunctor k C C L where
  obj := actObj hL
  map {l l'} f := homMk
    { app := fun x ↦ x ⊴ₗ f
      naturality := fun _ _ g ↦ (action_exchange g f).symm }
    fun c x ↦ by
      change (αₗ c x l).inv ≫ (c ⊗ x) ⊴ₗ f = c ⊴ₗ (x ⊴ₗ f) ≫ (αₗ c x l').inv
      rw [tensor_actionHomRight]
      simp
  map_id _ := hom_ext fun x ↦ actionHomRight_id x _
  map_comp f g := hom_ext fun x ↦ actionHomRight_comp x f g

section Shrink

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C L K)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M K)]

variable (k C M L K) in
/-- Composition on the copies with small spaces of morphisms. -/
noncomputable def compShrink : ShrinkHoms (CocontinuousModuleFunctor k C M L) ⥤
    ShrinkHoms (CocontinuousModuleFunctor k C L K) ⥤
      ShrinkHoms (CocontinuousModuleFunctor k C M K) :=
  (ShrinkHoms.equivalence _).inverse ⋙ compFunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj (ShrinkHoms.equivalence _).inverse ⋙
      (Functor.whiskeringRight _ _ _).obj (ShrinkHoms.equivalence _).functor

omit [Preadditive C] [Linear k C] in
theorem app_compShrink_map {X X' : ShrinkHoms (CocontinuousModuleFunctor k C M L)} (f : X ⟶ X')
    (Y : ShrinkHoms (CocontinuousModuleFunctor k C L K)) (m : M) :
    app ((ShrinkHoms.inverse _).map (((compShrink k C M L K).map f).app Y)) m =
      (ShrinkHoms.fromShrinkHoms Y).obj.functor.map (app ((ShrinkHoms.inverse _).map f) m) :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

omit [Preadditive C] [Linear k C] in
theorem app_compShrink_obj_map (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    {Y Y' : ShrinkHoms (CocontinuousModuleFunctor k C L K)} (g : Y ⟶ Y') (m : M) :
    app ((ShrinkHoms.inverse _).map (((compShrink k C M L K).obj X).map g)) m =
      app ((ShrinkHoms.inverse _).map g) ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

variable [IsBilinearAction k C L] [IsBilinearAction k C K]
  [HasColimitsOfSize.{v, v} L] [HasColimitsOfSize.{v, v} K]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (actionLeft L c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (actionLeft K c)]

/-- Composition is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_compShrink :
    IsCocontinuousBilinear k (compShrink k C M L K) := by
  refine ⟨fun X ↦ ⟨⟨fun {Y Y' g g'} ↦ shrink_hom_ext fun m ↦ ?_⟩,
    ⟨fun {Y Y'} g r ↦ shrink_hom_ext fun m ↦ ?_⟩,
    preservesColimitsOfSize_of_evaluation _ fun m ↦ ?_⟩,
    fun Y ↦ ⟨⟨fun {X X' f f'} ↦ shrink_hom_ext fun m ↦ ?_⟩,
    ⟨fun {X X'} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
    preservesColimitsOfSize_of_evaluation _ fun m ↦ ?_⟩⟩
  · exact (app_compShrink_obj_map X (g + g') m).trans ((app_inverse_map_add g g' _).trans
      ((congrArg₂ (· + ·) (app_compShrink_obj_map X g m).symm
        (app_compShrink_obj_map X g' m).symm).trans (app_inverse_map_add _ _ m).symm))
  · exact (app_compShrink_obj_map X (r • g) m).trans ((app_inverse_map_smul r g _).trans
      ((congrArg (r • ·) (app_compShrink_obj_map X g m).symm).trans
        (app_inverse_map_smul r _ m).symm))
  · refine ⟨fun {J} _ ↦ ?_⟩
    have := preservesColimitsOfShape_evaluation (k := k) (C := C) (M := L) (L := K) (J := J)
      ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)
    let e : (ShrinkHoms.equivalence _).inverse ⋙ forget k C L K ⋙
        (evaluation L K).obj ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) ≅
      (compShrink k C M L K).obj X ⋙ (ShrinkHoms.equivalence _).inverse ⋙ forget k C M K ⋙
        (evaluation M K).obj m :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦
        (Category.comp_id _).trans ((app_compShrink_obj_map X g m).symm.trans
          (Category.id_comp _).symm)
    exact preservesColimitsOfShape_of_natIso (J := J) e
  · have := (ShrinkHoms.fromShrinkHoms Y).isCocontinuousLinear.additive
    exact (app_compShrink_map (f + f') Y m).trans
      ((congrArg (ShrinkHoms.fromShrinkHoms Y).obj.functor.map (app_inverse_map_add f f' m)).trans
      ((Functor.map_add _).trans ((congrArg₂ (· + ·) (app_compShrink_map f Y m).symm
        (app_compShrink_map f' Y m).symm).trans (app_inverse_map_add _ _ m).symm)))
  · have := (ShrinkHoms.fromShrinkHoms Y).isCocontinuousLinear.linear
    exact (app_compShrink_map (r • f) Y m).trans
      ((congrArg (ShrinkHoms.fromShrinkHoms Y).obj.functor.map (app_inverse_map_smul r f m)).trans
      ((Functor.map_smul _ r _).trans ((congrArg (r • ·) (app_compShrink_map f Y m).symm).trans
        (app_inverse_map_smul r _ m).symm)))
  · refine ⟨fun {J} _ ↦ ?_⟩
    have := preservesColimitsOfShape_evaluation (k := k) (C := C) (M := M) (L := L) (J := J) m
    let e : ((ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m) ⋙
        (ShrinkHoms.fromShrinkHoms Y).obj.functor ≅
      (compShrink k C M L K).flip.obj Y ⋙ (ShrinkHoms.equivalence _).inverse ⋙ forget k C M K ⋙
        (evaluation M K).obj m :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans ((app_compShrink_map f Y m).symm.trans
          (Category.id_comp _).symm)
    exact preservesColimitsOfShape_of_natIso (J := J) e

end Shrink

end Canon.CocontinuousModuleFunctor
