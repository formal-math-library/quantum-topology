import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Centering

/-!
# Evaluation of module functors

For a `C`-`D`-bimodule category `M` and a `C`-`E`-bimodule category `L`, evaluation is a balanced
functor from `M` and the module functors from `M` to `L` into `L`, compatible with the outer
actions, cocontinuous in each variable and carrying centred structures.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v v₀ u₀ u₁ u₂ u₃ u₄ u₅

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

variable (k C M L) in
/-- The bifunctor sending `m` and `φ` to `φ m`. -/
noncomputable def evalShrink : M ⥤ ShrinkHoms (CocontinuousModuleFunctor k C M L) ⥤ L :=
  ((ShrinkHoms.equivalence _).inverse ⋙ forget k C M L).flip

variable [IsBilinearAction k C L]

/-- Evaluation is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_evalShrink :
    IsCocontinuousBilinear k (evalShrink k C M L) := by
  refine ⟨fun m ↦ ⟨⟨fun {X Y f f'} ↦ app_inverse_map_add f f' m⟩,
    ⟨fun {X Y} f r ↦ app_inverse_map_smul r f m⟩, ⟨fun {J} _ ↦ ?_⟩⟩,
    fun X ↦ (ShrinkHoms.fromShrinkHoms X).isCocontinuousLinear⟩
  have := preservesColimitsOfShape_evaluation (k := k) (C := C) (M := M) (L := L) (J := J) m
  exact inferInstanceAs (PreservesColimitsOfShape J
    ((ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m))

variable [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]

variable (k C D E M L) in
/-- Evaluation, as a balanced functor compatible with the two outer actions. -/
noncomputable def evalBimoduleBalanced : BimoduleBalancedFunctor k C D E M
    (ShrinkHoms (CocontinuousModuleFunctor k C M L)) L where
  toFunctor := evalShrink k C M L
  rightExactLinear_left m := IsCocontinuousLinear.isRightExactLinear k
    (isCocontinuousBilinear_evalShrink.cocontinuousLinear_left m)
  rightExactLinear_right X := IsCocontinuousLinear.isRightExactLinear k
    (isCocontinuousBilinear_evalShrink.cocontinuousLinear_right X)
  balance m d X := Iso.refl ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj (m ⊙ᵣ d))
  balance_naturality_left {m m'} f d X :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  balance_naturality_middle m {d d'} f X :=
    ((Category.comp_id _).trans (app_congr (shrinkHoms_inverse_actionHomLeft f X) m).symm).trans
      (Category.id_comp _).symm
  balance_naturality_right m d {X X'} f :=
    ((Category.comp_id _).trans (app_congr (shrinkHoms_inverse_actionHomRight d f) m).symm).trans
      (Category.id_comp _).symm
  pentagon m d d' X := by
    refine (Category.id_comp _).trans ((app_congr (shrinkHoms_inverse_leftAssoc_hom d d' X) m).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm))
    rfl
  triangle m X :=
    (Category.id_comp _).trans ((app_congr (shrinkHoms_inverse_leftUnit_hom X) m).trans rfl)
  leftIso c m X := Functor.LeftLinear.μₗIso (ShrinkHoms.fromShrinkHoms X).obj.functor c m
  rightIso m X e := Iso.refl ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ⊙ᵣ e)
  leftIso_naturality_left f m X :=
    μₗ_naturality_left (ShrinkHoms.fromShrinkHoms X).obj.functor f m
  leftIso_naturality_middle c {_ _} g X :=
    μₗ_naturality_right (ShrinkHoms.fromShrinkHoms X).obj.functor c g
  leftIso_naturality_right c m {X X'} f :=
    (app_μₗ ((ShrinkHoms.inverse _).map f) c m).symm
  rightIso_naturality_left {m m'} g X e :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  rightIso_naturality_middle m {X X'} f e :=
    ((Category.comp_id _).trans
      (app_congr (shrinkHoms_inverse_rightActionHomLeft f e) m).symm).trans
        (Category.id_comp _).symm
  rightIso_naturality_right m X {e e'} f :=
    ((Category.comp_id _).trans
      (app_congr (shrinkHoms_inverse_rightActionHomRight X f) m).symm).trans
        (Category.id_comp _).symm
  leftIso_assoc c c' m X := μₗ_associativity (ShrinkHoms.fromShrinkHoms X).obj.functor c c' m
  leftIso_unit m X := (μₗ_unitality (ShrinkHoms.fromShrinkHoms X).obj.functor m).symm
  rightIso_assoc m X e e' := by
    refine (Category.id_comp _).trans
        ((app_congr (shrinkHoms_inverse_rightAssoc_hom X e e') m).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) ((Category.comp_id _).trans
        (MonoidalRightAction.id_actionHomLeft _ _))).trans (Category.comp_id _)).symm))
    rfl
  rightIso_unit m X :=
    (Category.id_comp _).trans ((app_congr (shrinkHoms_inverse_rightUnit_hom (E := E) X) m).trans
      rfl)
  leftIso_balance c m d X := by
    refine ((congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_id _ _)).trans
      (Category.id_comp _)).trans (Eq.trans ?_
        (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
    rfl
  rightIso_balance m d X e := by
    refine ((congrArg (· ≫ _) (MonoidalRightAction.id_actionHomLeft _ _)).trans
      (Category.id_comp _)).trans (Eq.trans ?_
        ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (app_shrinkMiddle_inv d X e m)).trans
          (Category.id_comp _))).trans (Category.id_comp _)).symm)
    rfl
  leftIso_rightIso c m X e := by
    let x := (ShrinkHoms.fromShrinkHoms X).obj.functor
    change μₗ x c m ⊵ᵣ e ≫ 𝟙 _ = (BimoduleCategory.middle k c (x.obj m) e).hom ≫ c ⊴ₗ 𝟙 _ ≫
      (BimoduleCategory.middle k c (x.obj m) e).inv ≫ μₗ x c m ⊵ᵣ e
    rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Iso.hom_inv_id_assoc]

/-- Evaluation carries the centred structures. -/
theorem evalBimoduleBalanced_carriesCentering
    {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
    {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]
    {H : Z ⥤ DrinfeldCenter E} [H.Monoidal]
    (η : CenteredStructure k F G M) (η' : CenteredStructure k F H L) :
    (evalBimoduleBalanced k C D E M L).CarriesCentering η (centredStructure η η') η' := by
  intro a m X
  refine (Category.comp_id _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    ((Category.id_comp _).trans (app_shrinkCentring_hom η η' a X m)))).symm)
  exact (μ_map_centringApp η η' a (ShrinkHoms.fromShrinkHoms X) m).symm

end Canon.CocontinuousModuleFunctor
