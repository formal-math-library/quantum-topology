import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Centering
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Tensor

/-!
# The tensor product of module functors with a bimodule category

For a `C`-`D`-bimodule category `M` and a `C`-`E`-bimodule category `L`, the balanced functor
`φ, l ↦ φ · ⊙ₗ l` into module functors from `M` to `L` is compatible with the actions of `D` and
`E`, and carries centred structures to the one of module functors.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v v₀ u₀ u₁ u₂ u₃ u₄ u₅

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]
  (hL : ∀ l : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C l : C ⥤ L))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BimoduleCategory k C D M]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
theorem tensorRight_comm (φ : CocontinuousModuleFunctor k C M C) (l : L) (e : E) (c : C) (m : M) :
    let x := φ.obj.functor
    ((BimoduleCategory.middle k c (x.obj m ⊙ₗ l) e).inv ≫
        ((αₗ c (x.obj m) l).inv ≫ μₗ x c m ⊵ₗ l) ⊵ᵣ e) ≫
          (BimoduleCategory.middle k (x.obj (c ⊙ₗ m)) l e).hom =
      c ⊴ₗ (BimoduleCategory.middle k (x.obj m) l e).hom ≫
        (αₗ c (x.obj m) (l ⊙ᵣ e)).inv ≫ μₗ x c m ⊵ₗ (l ⊙ᵣ e) := by
  intro x
  have h : (αₗ c (x.obj m) l).inv ⊵ᵣ e ≫ (BimoduleCategory.middle k (c ⊗ x.obj m) l e).hom =
      (BimoduleCategory.middle k c (x.obj m ⊙ₗ l) e).hom ≫
        c ⊴ₗ (BimoduleCategory.middle k (x.obj m) l e).hom ≫ (αₗ c (x.obj m) (l ⊙ᵣ e)).inv := by
    rw [← cancel_mono (αₗ c (x.obj m) (l ⊙ᵣ e)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [BimoduleCategory.pentagon_left, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Iso.inv_hom_id, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_comp_eq,
    ← reassoc_of% h]
  exact congrArg (_ ≫ ·) (BimoduleCategory.middle_naturality_left (μₗ x c m) l e)

/-- Acting on a tensor product from the left is acting on the module functor. -/
noncomputable def tensorLeftIso (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C))
    (l : L) :
    d ⊙ₗ ((tensorShrink hL).obj X).obj l ≅ ((tensorShrink hL).obj (d ⊙ₗ X)).obj l :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M L)).mapIso (isoMk
    (F := d ⊙ₗ comp (ShrinkHoms.fromShrinkHoms X) (actObj hL l))
    (G := comp (d ⊙ₗ ShrinkHoms.fromShrinkHoms X) (actObj hL l))
    (Iso.refl (MonoidalRightAction.actionRight M d ⋙
      (ShrinkHoms.fromShrinkHoms X).obj.functor ⋙ MonoidalLeftAction.actionRight C l))
    fun c m ↦ by
      let x := (ShrinkHoms.fromShrinkHoms X).obj.functor
      change (((αₗ c (x.obj (m ⊙ᵣ d)) l).inv ≫ μₗ x c (m ⊙ᵣ d) ⊵ₗ l) ≫
          x.map (BimoduleCategory.middle k c m d).inv ⊵ₗ l) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ (αₗ c (x.obj (m ⊙ᵣ d)) l).inv ≫
          (μₗ x c (m ⊙ᵣ d) ≫ x.map (BimoduleCategory.middle k c m d).inv) ⊵ₗ l
      rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
        MonoidalLeftAction.comp_actionHomLeft, Category.assoc])

/-- Acting on a tensor product from the right is acting on the object. -/
noncomputable def tensorRightIso (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (l : L)
    (e : E) :
    ((tensorShrink hL).obj X).obj l ⊙ᵣ e ≅ ((tensorShrink hL).obj X).obj (l ⊙ᵣ e) :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M L)).mapIso (isoMk
    (F := comp (ShrinkHoms.fromShrinkHoms X) (actObj hL l) ⊙ᵣ e)
    (G := comp (ShrinkHoms.fromShrinkHoms X) (actObj hL (l ⊙ᵣ e)))
    (NatIso.ofComponents
      (fun m ↦ BimoduleCategory.middle k ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) l e)
      fun _ ↦ BimoduleCategory.middle_naturality_left _ l e)
    fun c m ↦ tensorRight_comm (ShrinkHoms.fromShrinkHoms X) l e c m)

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m)] in
theorem app_tensorLeftIso_hom (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M C))
    (l : L) (m : M) :
    app ((ShrinkHoms.inverse _).map (tensorLeftIso hL d X l).hom) m = 𝟙 _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l)] in
theorem app_tensorRightIso_hom (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (l : L)
    (e : E) (m : M) : app ((ShrinkHoms.inverse _).map (tensorRightIso hL X l e).hom) m =
      (BimoduleCategory.middle k ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) l e).hom :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)] in
/-- Associating two left actions commutes with a right action. -/
theorem tensor_middle_balance (y c : C) (l : L) (e : E) :
    (αₗ y c l).hom ⊵ᵣ e ≫ (BimoduleCategory.middle k y (c ⊙ₗ l) e).hom =
      (BimoduleCategory.middle k (y ⊗ c) l e).hom ≫ (αₗ y c (l ⊙ᵣ e)).hom ≫
        y ⊴ₗ (BimoduleCategory.middle k c l e).inv := by
  rw [reassoc_of% (BimoduleCategory.pentagon_left (k := k) y c l e),
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]

variable (hLl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))
  [HasColimitsOfSize.{v, v} C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [∀ l : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C l : C ⥤ C)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [IsBilinearAction k C C] [IsBilinearAction k C L]

/-- The tensor product, as a balanced functor compatible with the two outer actions. -/
noncomputable def tensorBimoduleBalanced : BimoduleBalancedFunctor k D C E
    (ShrinkHoms (CocontinuousModuleFunctor k C M C)) L
    (ShrinkHoms (CocontinuousModuleFunctor k C M L)) where
  toBalancedFunctor := tensorBalanced hL hLl
  leftIso := tensorLeftIso hL
  rightIso := tensorRightIso hL
  leftIso_naturality_left {d d'} f X l := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square (app_congr (shrinkHoms_inverse_actionHomLeft f _) m)
      (app_tensorLeftIso_hom hL d' X l m) (app_tensorLeftIso_hom hL d X l m)
      ((app_tensorShrink_map hL _ l m).trans
        (congrArg (· ⊵ₗ l) (app_congr (shrinkHoms_inverse_actionHomLeft f X) m))) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  leftIso_naturality_middle d {X X'} f l := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square ((app_congr (shrinkHoms_inverse_actionHomRight d _) m).trans
        (app_tensorShrink_map hL f l (m ⊙ᵣ d)))
      (app_tensorLeftIso_hom hL d X' l m) (app_tensorLeftIso_hom hL d X l m)
      ((app_tensorShrink_map hL _ l m).trans
        (congrArg (· ⊵ₗ l) (app_congr (shrinkHoms_inverse_actionHomRight d f) m))) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  leftIso_naturality_right d X {l l'} f := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square ((app_congr (shrinkHoms_inverse_actionHomRight d _) m).trans
        (app_tensorShrink_obj_map hL X f (m ⊙ᵣ d)))
      (app_tensorLeftIso_hom hL d X l' m) (app_tensorLeftIso_hom hL d X l m)
      (app_tensorShrink_obj_map hL (d ⊙ₗ X) f m) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rightIso_naturality_left {X X'} f l e := shrink_hom_ext fun m ↦
    app_inverse_map_square ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ e) m).trans
        (congrArg (· ⊵ᵣ e) (app_tensorShrink_map hL f l m)))
      (app_tensorRightIso_hom hL X' l e m) (app_tensorRightIso_hom hL X l e m)
      (app_tensorShrink_map hL f _ m) (BimoduleCategory.middle_naturality_left _ l e)
  rightIso_naturality_middle X {l l'} f e := shrink_hom_ext fun m ↦
    app_inverse_map_square ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ e) m).trans
        (congrArg (· ⊵ᵣ e) (app_tensorShrink_obj_map hL X f m)))
      (app_tensorRightIso_hom hL X l' e m) (app_tensorRightIso_hom hL X l e m)
      (app_tensorShrink_obj_map hL X _ m) (BimoduleCategory.middle_naturality _ f e)
  rightIso_naturality_right X l {e e'} f := shrink_hom_ext fun m ↦
    app_inverse_map_square (app_congr (shrinkHoms_inverse_rightActionHomRight _ f) m)
      (app_tensorRightIso_hom hL X l e' m) (app_tensorRightIso_hom hL X l e m)
      (app_tensorShrink_obj_map hL X _ m) (BimoduleCategory.middle_naturality_right _ l f)
  leftIso_assoc d d' X l := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square (app_tensorLeftIso_hom hL (d ⊗ d') X l m)
      ((app_tensorShrink_map hL _ l m).trans
        (congrArg (· ⊵ₗ l) (app_congr (shrinkHoms_inverse_leftAssoc_hom d d' X) m)))
      (app_congr (shrinkHoms_inverse_leftAssoc_hom d d' _) m)
      ((app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
        ((app_congr (shrinkHoms_inverse_actionHomRight d _) m).trans
          (app_tensorLeftIso_hom hL d' X l (m ⊙ᵣ d)))
        (app_tensorLeftIso_hom hL d (d' ⊙ₗ X) l m))) ?_
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
  leftIso_unit X l := shrink_hom_ext fun m ↦ by
    refine (app_inverse_map_comp _ _ m).trans ((congrArg₂ (· ≫ ·)
      (app_tensorLeftIso_hom hL (𝟙_ D) X l m) ((app_tensorShrink_map hL _ l m).trans
        (congrArg (· ⊵ₗ l) (app_congr (shrinkHoms_inverse_leftUnit_hom X) m)))).trans ?_)
    refine (Category.id_comp _).trans (Eq.trans ?_
      (app_congr (shrinkHoms_inverse_leftUnit_hom (((tensorShrink hL).obj X).obj l)) m).symm)
    rfl
  rightIso_assoc X l e e' := shrink_hom_ext fun m ↦
    app_inverse_map_square (app_tensorRightIso_hom hL X l (e ⊗ e') m)
      (app_tensorShrink_obj_map hL X _ m) (app_congr (shrinkHoms_inverse_rightAssoc_hom _ e e') m)
      ((app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
        ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ e') m).trans
          (congrArg (· ⊵ᵣ e') (app_tensorRightIso_hom hL X l e m)))
        (app_tensorRightIso_hom hL X (l ⊙ᵣ e) e' m)))
      (BimoduleCategory.pentagon_right _ l e e')
  rightIso_unit X l := shrink_hom_ext fun m ↦
    (app_inverse_map_comp _ _ m).trans ((congrArg₂ (· ≫ ·)
      (app_tensorRightIso_hom hL X l (𝟙_ E) m) (app_tensorShrink_obj_map hL X _ m)).trans
        ((BimoduleCategory.triangle_right _ l).trans
          (app_congr (shrinkHoms_inverse_rightUnit_hom (E := E)
            (((tensorShrink hL).obj X).obj l)) m).symm))
  leftIso_balance d X c l := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square ((app_congr (shrinkHoms_inverse_actionHomRight d _) m).trans
        (app_tensorBalance_hom hL X c l (m ⊙ᵣ d)))
      (app_tensorLeftIso_hom hL d X (c ⊙ₗ l) m) (app_tensorLeftIso_hom hL d (X ⊙ᵣ c) l m)
      ((app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
        ((app_tensorShrink_map hL _ l m).trans
          (congrArg (· ⊵ₗ l) (app_shrinkMiddle_inv d X c m)))
        (app_tensorBalance_hom hL (d ⊙ₗ X) c l m))) ?_
    exact (Category.comp_id _).trans ((Category.id_comp _).trans
      ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ l)).trans
        (Category.id_comp _))).symm
  rightIso_balance X c l e := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ e) m).trans
        (congrArg (· ⊵ᵣ e) (app_tensorBalance_hom hL X c l m)))
      (app_tensorRightIso_hom hL X (c ⊙ₗ l) e m) (app_tensorRightIso_hom hL (X ⊙ᵣ c) l e m)
      ((app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
        (app_tensorBalance_hom hL X c (l ⊙ᵣ e) m) (app_tensorShrink_obj_map hL X _ m))) ?_
    exact tensor_middle_balance _ c l e
  leftIso_rightIso d X l e := shrink_hom_ext fun m ↦ by
    refine app_inverse_map_square ((app_congr (shrinkHoms_inverse_rightActionHomLeft _ e) m).trans
        (congrArg (· ⊵ᵣ e) (app_tensorLeftIso_hom hL d X l m)))
      (app_tensorRightIso_hom hL (d ⊙ₗ X) l e m) (app_shrinkMiddle_hom d _ e m)
      ((app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
        ((app_congr (shrinkHoms_inverse_actionHomRight d _) m).trans
          (app_tensorRightIso_hom hL X l e (m ⊙ᵣ d)))
        (app_tensorLeftIso_hom hL d X (l ⊙ᵣ e) m))) ?_
    exact ((congrArg (· ≫ _) (MonoidalRightAction.id_actionHomLeft e _)).trans
      (Category.id_comp _)).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

section Centred

variable {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
  {H : Z ⥤ DrinfeldCenter E} [H.Monoidal]
  (η : CenteredStructure k F G M) (η' : CenteredStructure k F H L)

omit [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C l : C ⥤ C)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [HasColimitsOfSize.{v, v} C] [HasColimitsOfSize.{v, v} L]
  [IsBilinearAction k C C] [IsBilinearAction k C L] in
theorem centringApp_tensor_act (a : Z) (φ : CocontinuousModuleFunctor k C M C) (l : L) (m : M) :
    (centringApp η η' a (comp φ (actObj hL l)) m).hom ≫
        (BimoduleCategory.middle k (φ.obj.functor.obj m) l (H.obj a).1).hom =
      (centringApp η (CenteredStructure.regular k F) a φ m).hom ⊵ₗ l ≫
        (αₗ (φ.obj.functor.obj m) (F.obj a).1 l).hom ≫
          φ.obj.functor.obj m ⊴ₗ (η'.iso a l).hom := by
  refine (cancel_epi (μₗ (comp φ (actObj hL l)).obj.functor (F.obj a).1 m ≫
    (comp φ (actObj hL l)).obj.functor.map (η.iso a m).hom)).1 ?_
  refine (Category.assoc _ _ _).trans ((μ_map_centringApp_assoc η η' a
    (comp φ (actObj hL l)) m _).trans ?_)
  change (η'.iso a (φ.obj.functor.obj m ⊙ₗ l)).hom ≫ _ =
    (((αₗ (F.obj a).1 (φ.obj.functor.obj m) l).inv ≫ μₗ φ.obj.functor (F.obj a).1 m ⊵ₗ l) ≫
      φ.obj.functor.map (η.iso a m).hom ⊵ₗ l) ≫ _
  rw [η'.iso_left_action]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    Category.assoc, μ_map_centringApp]
  rfl

/-- The tensor product carries the centred structures to that of module functors. -/
theorem tensorBimoduleBalanced_carriesCentering :
    (tensorBimoduleBalanced (D := D) (E := E) (M := M) hL hLl).CarriesCentering
      (centredStructure η (CenteredStructure.regular k F)) η' (centredStructure η η') := by
  intro a X l
  refine shrink_hom_ext fun m ↦ ?_
  refine (app_inverse_map_comp _ _ m).trans (Eq.trans ?_
    ((app_inverse_map_comp _ _ m).trans (congrArg (_ ≫ ·)
      ((app_inverse_map_comp _ _ m).trans
        (congrArg (_ ≫ ·) (app_inverse_map_comp _ _ m))))).symm)
  refine (congrArg₂ (· ≫ ·) (app_shrinkCentring_hom η η' a _ m)
    (app_tensorRightIso_hom hL X l _ m)).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      (app_tensorLeftIso_hom hL _ X l m) (congrArg₂ (· ≫ ·)
        ((app_tensorShrink_map hL _ l m).trans (congrArg (· ⊵ₗ l)
          (app_shrinkCentring_hom η (CenteredStructure.regular k F) a X m)))
        (congrArg₂ (· ≫ ·) (app_tensorBalance_hom hL X _ l m)
          (app_tensorShrink_obj_map hL X _ m)))).symm)
  exact (centringApp_tensor_act hL η η' a (ShrinkHoms.fromShrinkHoms X) l m).trans
    (Category.id_comp _).symm

end Centred

end Canon.CocontinuousModuleFunctor
