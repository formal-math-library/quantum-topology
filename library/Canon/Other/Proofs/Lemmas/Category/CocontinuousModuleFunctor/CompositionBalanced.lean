import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Composition

/-!
# Composition of module functors as a balanced functor of bimodule categories

For a `C`-`D`-bimodule category `M`, a `C`-`E`-bimodule category `L` and a `C`-`F`-bimodule
category `K`, composition of module functors from `M` to `L` and from `L` to `K` is balanced over
`E` and compatible with the actions of `D` and `F`. The comparisons have identity components.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂ u₃ u₄ u₅ u₆ u₇

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₅} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₆} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {F : Type u₇} [Category.{v} F] [MonoidalCategory F] [Preadditive F] [Linear k F]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  {L : Type u₃} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction E L] [BimoduleCategory k C E L]
  [∀ e : E, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight L e)]
  {K : Type u₄} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction C K]
  [MonoidalRightAction F K] [BimoduleCategory k C F K]
  [∀ f : F, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight K f)]

/-- A composite does not change when the middle action moves from one factor to the other. -/
noncomputable def compBalanceIso (φ : CocontinuousModuleFunctor k C M L) (e : E)
    (ψ : CocontinuousModuleFunctor k C L K) : comp (φ ⊙ᵣ e) ψ ≅ comp φ (e ⊙ₗ ψ) :=
  isoMk (Iso.refl (φ.obj.functor ⋙ MonoidalRightAction.actionRight L e ⋙ ψ.obj.functor))
    fun c m ↦ by
      change (μₗ ψ.obj.functor c (φ.obj.functor.obj m ⊙ᵣ e) ≫
          ψ.obj.functor.map (postcompμ e φ c m)) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ (μₗ ψ.obj.functor c (φ.obj.functor.obj m ⊙ᵣ e) ≫
            ψ.obj.functor.map (BimoduleCategory.middle k c (φ.obj.functor.obj m) e).inv) ≫
          ψ.obj.functor.map (μₗ φ.obj.functor c m ⊵ᵣ e)
      rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp, postcompμ,
        Functor.map_comp, Category.assoc]

/-- The outer left action passes to the first factor of a composite. -/
noncomputable def compLeftIso (d : D) (φ : CocontinuousModuleFunctor k C M L)
    (ψ : CocontinuousModuleFunctor k C L K) : d ⊙ₗ comp φ ψ ≅ comp (d ⊙ₗ φ) ψ :=
  isoMk (Iso.refl (MonoidalRightAction.actionRight M d ⋙ φ.obj.functor ⋙ ψ.obj.functor))
    fun c m ↦ by
      change ((μₗ ψ.obj.functor c _ ≫ ψ.obj.functor.map (μₗ φ.obj.functor c (m ⊙ᵣ d))) ≫
          ψ.obj.functor.map (φ.obj.functor.map (BimoduleCategory.middle k c m d).inv)) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ μₗ ψ.obj.functor c _ ≫ ψ.obj.functor.map (precompμ d φ c m)
      rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp, precompμ,
        Functor.map_comp, Category.assoc]

/-- The outer right action passes to the second factor of a composite. -/
noncomputable def compRightIso (φ : CocontinuousModuleFunctor k C M L)
    (ψ : CocontinuousModuleFunctor k C L K) (f : F) : comp φ ψ ⊙ᵣ f ≅ comp φ (ψ ⊙ᵣ f) :=
  isoMk (Iso.refl (φ.obj.functor ⋙ ψ.obj.functor ⋙ MonoidalRightAction.actionRight K f))
    fun c m ↦ by
      change ((BimoduleCategory.middle k c _ f).inv ≫
          (μₗ ψ.obj.functor c _ ≫ ψ.obj.functor.map (μₗ φ.obj.functor c m)) ⊵ᵣ f) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ postcompμ f ψ c (φ.obj.functor.obj m) ≫
          ψ.obj.functor.map (μₗ φ.obj.functor c m) ⊵ᵣ f
      rw [Category.comp_id, MonoidalLeftAction.actionHomRight_id, Category.id_comp, postcompμ,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc]

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C L K)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M K)]

omit [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C L K)] in
/-- Components of the balancing of composition are identities. -/
theorem app_compBalanceIso_hom (X : ShrinkHoms (CocontinuousModuleFunctor k C M L)) (e : E)
    (Y : ShrinkHoms (CocontinuousModuleFunctor k C L K)) (m : M) :
    app ((ShrinkHoms.inverse _).map ((ShrinkHoms.functor _).mapIso
      (compBalanceIso (ShrinkHoms.fromShrinkHoms X) e (ShrinkHoms.fromShrinkHoms Y))).hom) m =
      𝟙 _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map (compBalanceIso _ e _).hom)

omit [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C L K)] in
/-- Components of the left comparison of composition are identities. -/
theorem app_compLeftIso_hom (d : D) (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (Y : ShrinkHoms (CocontinuousModuleFunctor k C L K)) (m : M) :
    app ((ShrinkHoms.inverse _).map ((ShrinkHoms.functor _).mapIso
      (compLeftIso d (ShrinkHoms.fromShrinkHoms X) (ShrinkHoms.fromShrinkHoms Y))).hom) m =
      𝟙 _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map (compLeftIso d _ _).hom)

omit [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C L K)] in
/-- Components of the right comparison of composition are identities. -/
theorem app_compRightIso_hom (X : ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (Y : ShrinkHoms (CocontinuousModuleFunctor k C L K)) (f : F) (m : M) :
    app ((ShrinkHoms.inverse _).map ((ShrinkHoms.functor _).mapIso
      (compRightIso (ShrinkHoms.fromShrinkHoms X) (ShrinkHoms.fromShrinkHoms Y) f)).hom) m =
      𝟙 _ :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map (compRightIso _ _ f).hom)

/-- A square whose vertical sides are identities commutes when its horizontal sides agree. -/
private theorem comp_eq_comp_of_id {X : Type*} [Category X] {a b : X} {f g : a ⟶ b} {u : b ⟶ b}
    {w : a ⟶ a} (hu : u = 𝟙 b) (hw : w = 𝟙 a) (h : f = g) : f ≫ u = w ≫ g := by
  simp [hu, hw, h]

/-- A square commutes when its first side and the last two of the other are identities. -/
private theorem comp_eq_comp_comp_of_id {X : Type*} [Category X] {a b : X} {f g : a ⟶ b} {u : a ⟶ a}
    {v w : b ⟶ b} (hu : u = 𝟙 a) (hv : v = 𝟙 b) (hw : w = 𝟙 b) (h : f = g) :
    u ≫ f = g ≫ v ≫ w := by
  simp [hu, hv, hw, h]

/-- A pentagon of identities commutes. -/
private theorem comp_eq_comp_comp_of_all_id {X : Type*} [Category X] {a : X} {u v w x y : a ⟶ a}
    (hu : u = 𝟙 a) (hv : v = 𝟙 a) (hw : w = 𝟙 a) (hx : x = 𝟙 a) (hy : y = 𝟙 a) :
    u ≫ v = w ≫ x ≫ y := by
  simp [hu, hv, hw, hx, hy]

/-- A triangle with an identity side commutes when the other two agree. -/
private theorem comp_eq_of_id {X : Type*} [Category X] {a b : X} {f g : a ⟶ b} {u : a ⟶ a}
    (hu : u = 𝟙 a) (h : f = g) : u ≫ f = g := by
  simp [hu, h]

variable [IsBilinearAction k C L] [IsBilinearAction k C K]
  [HasColimitsOfSize.{v, v} L] [HasColimitsOfSize.{v, v} K]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft L c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft K c)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ l : L, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft E l : E ⥤ L)]
  [∀ n : K, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft F n : F ⥤ K)]

variable (k C D E F M L K) in
/-- Composition of module functors, balanced over the middle and compatible with both outer
actions. -/
noncomputable def compBalanced : BimoduleBalancedFunctor k D E F
    (ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (ShrinkHoms (CocontinuousModuleFunctor k C L K))
    (ShrinkHoms (CocontinuousModuleFunctor k C M K)) where
  toFunctor := compShrink k C M L K
  rightExactLinear_left X :=
    (isCocontinuousBilinear_compShrink.cocontinuousLinear_left X).isRightExactLinear k
  rightExactLinear_right Y :=
    (isCocontinuousBilinear_compShrink.cocontinuousLinear_right Y).isRightExactLinear k
  balance X e Y := (ShrinkHoms.functor (CocontinuousModuleFunctor k C M K)).mapIso
    (compBalanceIso (ShrinkHoms.fromShrinkHoms X) e (ShrinkHoms.fromShrinkHoms Y))
  balance_naturality_left {X X'} g e Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compBalanceIso_hom X' e Y m) (app_compBalanceIso_hom X e Y m) ?_
    rw [app_compShrink_map, app_compShrink_map,
      shrinkHoms_inverse_rightActionHomLeft]
    rfl
  balance_naturality_middle X {e e'} g Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compBalanceIso_hom X e' Y m) (app_compBalanceIso_hom X e Y m) ?_
    rw [app_compShrink_map, app_compShrink_obj_map,
      shrinkHoms_inverse_rightActionHomRight, shrinkHoms_inverse_actionHomLeft]
    rfl
  balance_naturality_right X e {Y Y'} g := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compBalanceIso_hom X e Y' m) (app_compBalanceIso_hom X e Y m) ?_
    rw [app_compShrink_obj_map, app_compShrink_obj_map,
      shrinkHoms_inverse_actionHomRight]
    rfl
  pentagon X e e' Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
    refine comp_eq_comp_comp_of_id (app_compBalanceIso_hom X (e ⊗ e') Y m)
      (app_compBalanceIso_hom (X ⊙ᵣ e) e' Y m) (app_compBalanceIso_hom X e (e' ⊙ₗ Y) m) ?_
    rw [app_compShrink_map, app_compShrink_obj_map, shrinkHoms_inverse_leftAssoc_hom,
      shrinkHoms_inverse_rightAssoc_hom]
    rfl
  triangle X Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp]
    change app _ m ≫ app _ m = app _ m
    refine comp_eq_of_id (app_compBalanceIso_hom X (𝟙_ E) Y m) ?_
    rw [app_compShrink_map, app_compShrink_obj_map, shrinkHoms_inverse_leftUnit_hom,
      shrinkHoms_inverse_rightUnit_hom]
    rfl
  leftIso d X Y := (ShrinkHoms.functor (CocontinuousModuleFunctor k C M K)).mapIso
    (compLeftIso d (ShrinkHoms.fromShrinkHoms X) (ShrinkHoms.fromShrinkHoms Y))
  rightIso X Y f := (ShrinkHoms.functor (CocontinuousModuleFunctor k C M K)).mapIso
    (compRightIso (ShrinkHoms.fromShrinkHoms X) (ShrinkHoms.fromShrinkHoms Y) f)
  leftIso_naturality_left {d d'} g X Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compLeftIso_hom d' X Y m) (app_compLeftIso_hom d X Y m) ?_
    rw [app_compShrink_map,
      shrinkHoms_inverse_actionHomLeft, shrinkHoms_inverse_actionHomLeft]
    rfl
  leftIso_naturality_middle d {X X'} g Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compLeftIso_hom d X' Y m) (app_compLeftIso_hom d X Y m) ?_
    rw [app_compShrink_map,
      shrinkHoms_inverse_actionHomRight, shrinkHoms_inverse_actionHomRight]
    exact app_compShrink_map g Y (m ⊙ᵣ d)
  leftIso_naturality_right d X {Y Y'} g := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compLeftIso_hom d X Y' m) (app_compLeftIso_hom d X Y m) ?_
    rw [app_compShrink_obj_map,
      shrinkHoms_inverse_actionHomRight]
    exact app_compShrink_obj_map X g (m ⊙ᵣ d)
  rightIso_naturality_left {X X'} g Y f := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compRightIso_hom X' Y f m) (app_compRightIso_hom X Y f m) ?_
    rw [app_compShrink_map,
      shrinkHoms_inverse_rightActionHomLeft]
    exact congrArg (· ⊵ᵣ f) (app_compShrink_map g Y m)
  rightIso_naturality_middle X {Y Y'} g f := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compRightIso_hom X Y' f m) (app_compRightIso_hom X Y f m) ?_
    rw [app_compShrink_obj_map,
      shrinkHoms_inverse_rightActionHomLeft, shrinkHoms_inverse_rightActionHomLeft]
    exact congrArg (· ⊵ᵣ f) (app_compShrink_obj_map X g m)
  rightIso_naturality_right X Y {f f'} g := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m
    refine comp_eq_comp_of_id (app_compRightIso_hom X Y f' m) (app_compRightIso_hom X Y f m) ?_
    rw [app_compShrink_obj_map,
      shrinkHoms_inverse_rightActionHomRight, shrinkHoms_inverse_rightActionHomRight]
    rfl
  leftIso_assoc d d' X Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
    refine comp_eq_comp_comp_of_id (app_compLeftIso_hom (d ⊗ d') X Y m) ?_
        (app_compLeftIso_hom d (d' ⊙ₗ X) Y m) ?_
    · rw [shrinkHoms_inverse_actionHomRight]
      exact app_compLeftIso_hom d' X Y (m ⊙ᵣ d)
    · rw [app_compShrink_map, shrinkHoms_inverse_leftAssoc_hom, shrinkHoms_inverse_leftAssoc_hom]
      rfl
  leftIso_unit X Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp]
    change app _ m ≫ app _ m = app _ m
    refine comp_eq_of_id (app_compLeftIso_hom (𝟙_ D) X Y m) ?_
    rw [app_compShrink_map, shrinkHoms_inverse_leftUnit_hom, shrinkHoms_inverse_leftUnit_hom]
    rfl
  rightIso_assoc X Y f f' := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
    refine comp_eq_comp_comp_of_id (app_compRightIso_hom X Y (f ⊗ f') m) ?_
        (app_compRightIso_hom X (Y ⊙ᵣ f) f' m) ?_
    · rw [shrinkHoms_inverse_rightActionHomLeft]
      exact (congrArg (· ⊵ᵣ f') (app_compRightIso_hom X Y f m)).trans
          (MonoidalRightAction.id_actionHomLeft _ _)
    · rw [app_compShrink_obj_map, shrinkHoms_inverse_rightAssoc_hom,
        shrinkHoms_inverse_rightAssoc_hom]
      rfl
  rightIso_unit X Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp]
    change app _ m ≫ app _ m = app _ m
    refine comp_eq_of_id (app_compRightIso_hom X Y (𝟙_ F) m) ?_
    rw [app_compShrink_obj_map, shrinkHoms_inverse_rightUnit_hom,
      shrinkHoms_inverse_rightUnit_hom]
    rfl
  leftIso_balance d X e Y := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
    refine comp_eq_comp_comp_of_all_id ?_ (app_compLeftIso_hom d X (e ⊙ₗ Y) m)
        (app_compLeftIso_hom d (X ⊙ᵣ e) Y m) ?_
      (app_compBalanceIso_hom (d ⊙ₗ X) e Y m)
    · rw [shrinkHoms_inverse_actionHomRight]
      exact app_compBalanceIso_hom X e Y (m ⊙ᵣ d)
    · rw [app_compShrink_map]
      exact (congrArg _ (app_shrinkMiddle_inv d X e m)).trans (CategoryTheory.Functor.map_id _ _)
  rightIso_balance X e Y f := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
    refine comp_eq_comp_comp_of_all_id ?_ (app_compRightIso_hom X (e ⊙ₗ Y) f m)
        (app_compRightIso_hom (X ⊙ᵣ e) Y f m)
      (app_compBalanceIso_hom X e (Y ⊙ᵣ f) m) ?_
    · rw [shrinkHoms_inverse_rightActionHomLeft]
      exact (congrArg (· ⊵ᵣ f) (app_compBalanceIso_hom X e Y m)).trans
          (MonoidalRightAction.id_actionHomLeft _ _)
    · rw [app_compShrink_obj_map]
      exact app_shrinkMiddle_inv e Y f _
  leftIso_rightIso d X Y f := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
    change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
    refine comp_eq_comp_comp_of_all_id ?_ (app_compRightIso_hom (d ⊙ₗ X) Y f m)
      (app_shrinkMiddle_hom d _ f m) ?_ (app_compLeftIso_hom d X (Y ⊙ᵣ f) m)
    · rw [shrinkHoms_inverse_rightActionHomLeft]
      exact (congrArg (· ⊵ᵣ f) (app_compLeftIso_hom d X Y m)).trans
          (MonoidalRightAction.id_actionHomLeft _ _)
    · rw [shrinkHoms_inverse_actionHomRight]
      exact app_compRightIso_hom X Y f (m ⊙ᵣ d)

end Canon.CocontinuousModuleFunctor
