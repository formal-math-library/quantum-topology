import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Centering
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Other.Proofs.Lemmas.Category.FreeModuleCategory.Translation

/-!
# The unit bimodule functor into module endofunctors

For a `C`-`D`-bimodule category `M`, sending an object of `D` to the right action of that object
is a cocontinuous bimodule functor from `D` into the module endofunctors of `M`. It carries the
regular centred structure to the one of module functors.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon.CocontinuousModuleFunctor

universe w v v₀ u₀ u₁ u₂ u₄

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]

omit [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)] in
/-- The pentagon of the middle isomorphisms and the associator of the right action, inverted. -/
theorem middle_inv_comp_actionAssocIso_inv (c : C) (m : M) (x d : D) :
    ((BimoduleCategory.middle k c (m ⊙ᵣ x) d).inv ≫
        (BimoduleCategory.middle k c m x).inv ⊵ᵣ d) ≫ (αᵣ (c ⊙ₗ m) x d).inv =
      c ⊴ₗ (αᵣ m x d).inv ≫ (BimoduleCategory.middle k c m (x ⊗ d)).inv := by
  have h := BimoduleCategory.pentagon_right (k := k) c m x d
  rw [← cancel_mono (BimoduleCategory.middle k c m (x ⊗ d)).hom,
    ← cancel_mono (c ⊴ₗ (αᵣ m x d).hom)]
  simp [h, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalLeftAction.actionHomRight_comp]

/-- Following the right action of `x` by that of `d` is the right action of `x ⊗ d`. -/
noncomputable def unitRightIso (x d : D) :
    (x ⊙ₗ idObj k C M) ⊙ᵣ d ≅ (x ⊗ d) ⊙ₗ idObj k C M :=
  isoMk (NatIso.ofComponents (fun m ↦ (αᵣ m x d).symm) fun {m m'} g ↦ by
      change (g ⊵ᵣ x) ⊵ᵣ d ≫ (αᵣ m' x d).inv = (αᵣ m x d).inv ≫ g ⊵ᵣ (x ⊗ d)
      simp [MonoidalRightAction.actionHomLeft_tensor])
    fun c m ↦ by
      change ((BimoduleCategory.middle k c (m ⊙ᵣ x) d).inv ≫
          μₗ (x ⊙ₗ idObj k C M).obj.functor c m ⊵ᵣ d) ≫ (αᵣ (c ⊙ₗ m) x d).inv =
        c ⊴ₗ (αᵣ m x d).inv ≫ μₗ ((x ⊗ d) ⊙ₗ idObj k C M).obj.functor c m
      rw [μₗ_action_idObj, μₗ_action_idObj]
      exact middle_inv_comp_actionAssocIso_inv c m x d

omit [Preadditive M] [Linear k M] [Preadditive D] [Linear k D] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)] in
/-- The associator of the right action at three objects, with inverses on one side. -/
theorem actionAssocIso_inv_comp_associator_inv (m : M) (x d d' : D) :
    (αᵣ m x (d ⊗ d')).inv ≫ m ⊴ᵣ (α_ x d d').inv =
      (αᵣ (m ⊙ᵣ x) d d').hom ≫ (αᵣ m x d).inv ⊵ᵣ d' ≫ (αᵣ m (x ⊗ d) d').inv := by
  have h := MonoidalRightAction.actionHom_associator x d d' m
  rw [← cancel_epi (αᵣ m x (d ⊗ d')).hom, ← cancel_epi (m ⊴ᵣ (α_ x d d').hom)]
  simp [reassoc_of% h, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.actionHomRight_comp]

omit [Preadditive M] [Linear k M] [Preadditive D] [Linear k D] [BimoduleCategory k C D M]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)] in
/-- The associator of the right action at three objects, with inverses on both sides. -/
theorem actionAssocIso_inv_comp_associator_hom (m : M) (c x d : D) :
    (αᵣ m c x).inv ⊵ᵣ d ≫ (αᵣ m (c ⊗ x) d).inv ≫ m ⊴ᵣ (α_ c x d).hom =
      (αᵣ (m ⊙ᵣ c) x d).inv ≫ (αᵣ m c (x ⊗ d)).inv := by
  have h := MonoidalRightAction.actionHom_associator c x d m
  rw [← cancel_mono (αᵣ m c (x ⊗ d)).hom, ← cancel_mono (αᵣ (m ⊙ᵣ c) x d).hom]
  simp [h, ← MonoidalRightAction.comp_actionHomLeft]

variable [LocallySmall.{v} (CocontinuousModuleFunctor k C M M)]

variable (k C D M) in
/-- The right actions of objects of `D`, as module endofunctors of `M`. -/
noncomputable def unitFunctor : D ⥤ ShrinkHoms (CocontinuousModuleFunctor k C M M) :=
  MonoidalLeftAction.actionRight D (ShrinkHoms.toShrinkHoms (idObj k C M))

/-- The comparison of the unit functor with the right actions. -/
noncomputable def shrinkUnitRightIso (x d : D) :
    (unitFunctor k C D M).obj x ⊙ᵣ d ≅ (unitFunctor k C D M).obj (x ⊗ d) :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M M)).mapIso (unitRightIso x d)

/-- Components of the unit functor on morphisms. -/
theorem app_unitFunctor_map {x y : D} (f : x ⟶ y) (m : M) :
    app ((ShrinkHoms.inverse _).map ((unitFunctor k C D M).map f)) m = m ⊴ᵣ f :=
  app_congr (shrinkHoms_inverse_actionHomLeft f
    (ShrinkHoms.toShrinkHoms (idObj k C M))) m

/-- Components of the comparison with the right actions. -/
theorem app_shrinkUnitRightIso_hom (x d : D) (m : M) :
    app ((ShrinkHoms.inverse _).map (shrinkUnitRightIso (k := k) (C := C) x d).hom) m =
      (αᵣ m x d).inv :=
  app_congr (shrinkHoms_inverse_map_functor_map (unitRightIso x d).hom) m

/-- Components of the comparison with the left actions. -/
theorem app_unitLeft_hom (c x : D) (m : M) :
    app ((ShrinkHoms.inverse _).map
      (αₗ c x (ShrinkHoms.toShrinkHoms (idObj k C M))).inv) m = (αᵣ m c x).inv :=
  app_congr (shrinkHoms_inverse_leftAssoc_inv c x (ShrinkHoms.toShrinkHoms (idObj k C M))) m

/-- The unit functor is linear over the regular right action. -/
@[instance_reducible]
noncomputable def unitRightLinear : (unitFunctor k C D M).RightLinear D :=
  rightLinearOfIso shrinkUnitRightIso
    (fun x {d d'} f ↦ shrink_hom_ext fun m ↦ by
      rw [Functor.map_comp, Functor.map_comp]
      change app _ m ≫ app _ m = app _ m ≫ app _ m
      rw [shrinkHoms_inverse_rightActionHomRight, app_shrinkUnitRightIso_hom,
        app_shrinkUnitRightIso_hom, app_unitFunctor_map]
      change (m ⊙ᵣ x) ⊴ᵣ f ≫ (αᵣ m x d').inv = (αᵣ m x d).inv ≫ m ⊴ᵣ (x ◁ f)
      simp)
    (fun {x x'} f d ↦ shrink_hom_ext fun m ↦ by
      rw [Functor.map_comp, Functor.map_comp]
      change app _ m ≫ app _ m = app _ m ≫ app _ m
      rw [shrinkHoms_inverse_rightActionHomLeft, app_shrinkUnitRightIso_hom,
        app_shrinkUnitRightIso_hom, app_unitFunctor_map]
      change app ((ShrinkHoms.inverse _).map ((unitFunctor k C D M).map f)) m ⊵ᵣ d ≫ _ =
        (αᵣ m x d).inv ≫ m ⊴ᵣ (f ▷ d)
      rw [app_unitFunctor_map]
      simp [MonoidalRightAction.actionHomRight_whiskerRight]
      rfl)
    (fun x d d' ↦ shrink_hom_ext fun m ↦ by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
      change app _ m ≫ app _ m = app _ m ≫ app _ m ≫ app _ m
      rw [shrinkHoms_inverse_rightAssoc_hom, shrinkHoms_inverse_rightActionHomLeft,
        app_shrinkUnitRightIso_hom, app_shrinkUnitRightIso_hom, app_unitFunctor_map]
      change (αᵣ m x (d ⊗ d')).inv ≫ m ⊴ᵣ (α_ x d d').inv = (αᵣ (m ⊙ᵣ x) d d').hom ≫
        app ((ShrinkHoms.inverse _).map (shrinkUnitRightIso x d).hom) m ⊵ᵣ d' ≫
          (αᵣ m (x ⊗ d) d').inv
      rw [app_shrinkUnitRightIso_hom]
      exact actionAssocIso_inv_comp_associator_inv m x d d')
    (fun x ↦ shrink_hom_ext fun m ↦ by
      rw [Functor.map_comp, shrinkHoms_inverse_rightUnit_hom]
      change (ρᵣ (m ⊙ᵣ x)).hom =
        app ((ShrinkHoms.inverse _).map (shrinkUnitRightIso x (𝟙_ D)).hom) m ≫
          app ((ShrinkHoms.inverse _).map ((unitFunctor k C D M).map (ρ_ x).hom)) m
      rw [app_shrinkUnitRightIso_hom, app_unitFunctor_map]
      change _ = (αᵣ m x (𝟙_ D)).inv ≫ m ⊴ᵣ (ρ_ x).hom
      simp [MonoidalRightAction.actionHom_rightUnitor])

/-- The unit functor is linear over the regular left action. -/
@[instance_reducible]
noncomputable def unitLeftLinear : (unitFunctor k C D M).LeftLinear D :=
  actionRightLeftLinear (C := D) (ShrinkHoms.toShrinkHoms (idObj k C M))

variable [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  [HasColimitsOfSize.{v, v} M] [IsBilinearAction k C M]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft M c)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]

variable (k C D M) in
/-- The right actions of `D` as a bimodule functor into module endofunctors of `M`. -/
noncomputable def unitBimoduleFunctor :
    BimoduleFunctor k D D D (ShrinkHoms (CocontinuousModuleFunctor k C M M)) where
  toFunctor := unitFunctor k C D M
  rightExactLinear := isRightExactLinear_precomp_right _
  leftLinear := unitLeftLinear
  rightLinear := unitRightLinear
  μ_middle c x d := shrink_hom_ext fun m ↦ by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      shrinkHoms_inverse_rightActionHomLeft, shrinkHoms_inverse_actionHomRight]
    change app ((ShrinkHoms.inverse _).map
          (αₗ c x (ShrinkHoms.toShrinkHoms (idObj k C M))).inv) m ⊵ᵣ d ≫
        app ((ShrinkHoms.inverse _).map (shrinkUnitRightIso (c ⊗ x) d).hom) m ≫
          app ((ShrinkHoms.inverse _).map ((unitFunctor k C D M).map (α_ c x d).hom)) m =
      app ((ShrinkHoms.inverse _).map (shrinkMiddle c ((unitFunctor k C D M).obj x) d).hom) m ≫
        app ((ShrinkHoms.inverse _).map (shrinkUnitRightIso x d).hom) (m ⊙ᵣ c) ≫
          app ((ShrinkHoms.inverse _).map
            (αₗ c (x ⊗ d) (ShrinkHoms.toShrinkHoms (idObj k C M))).inv) m
    rw [app_unitLeft_hom, app_unitLeft_hom, app_shrinkUnitRightIso_hom,
      app_shrinkUnitRightIso_hom, app_shrinkMiddle_hom, app_unitFunctor_map]
    exact (actionAssocIso_inv_comp_associator_hom m c x d).trans (Category.id_comp _).symm

omit [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)] [IsBilinearAction k C M] in
variable (k C D M) in
/-- The unit functor is cocontinuous. -/
theorem preservesColimits_unitFunctor :
    PreservesColimitsOfSize.{v, v} (unitFunctor k C D M) :=
  preservesColimits_precomp_right _

variable {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {F : Z ⥤ DrinfeldCenter C} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D} [G.Monoidal]

omit [LocallySmall.{v} (CocontinuousModuleFunctor k C M M)] [MonoidalPreadditive D]
  [MonoidalLinear k D] [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)] [HasColimitsOfSize.{v, v} M]
  [IsBilinearAction k C M]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft M c)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)] in
/-- The comparison of the two actions on the identity functor is trivial. -/
theorem centringApp_idObj (η : CenteredStructure k F G M) (a : Z) (m : M) :
    (centringApp η η a (idObj k C M) m).hom = 𝟙 _ := by
  refine (cancel_epi (μₗ (idObj k C M).obj.functor (F.obj a).1 m ≫
    (idObj k C M).obj.functor.map (η.iso a m).hom)).1
      ((Category.assoc _ _ _).trans ((μ_map_centringApp η η a (idObj k C M) m).trans ?_))
  change (η.iso a m).hom = (𝟙 _ ≫ (η.iso a m).hom) ≫ 𝟙 _
  exact ((Category.comp_id _).trans (Category.id_comp _)).symm

/-- The unit carries the regular centred structure to the one of module functors. -/
theorem unitBimoduleFunctor_isCentered (η : CenteredStructure k F G M) :
    (unitBimoduleFunctor k C D M).IsCentered (CenteredStructure.regular k G)
      (centredStructure η η) := fun a x ↦ shrink_hom_ext fun m ↦ by
  rw [Functor.map_comp, Functor.map_comp]
  change app ((ShrinkHoms.inverse _).map (αₗ (G.obj a).1 x _).inv) m ≫
      app ((ShrinkHoms.inverse _).map ((unitFunctor k C D M).map ((G.obj a).2.β x).hom)) m =
    app ((ShrinkHoms.inverse _).map
        (shrinkCentring η η a ((unitFunctor k C D M).obj x)).hom) m ≫
      app ((ShrinkHoms.inverse _).map (shrinkUnitRightIso x (G.obj a).1).hom) m
  rw [app_unitLeft_hom, app_unitFunctor_map, app_shrinkUnitRightIso_hom, app_shrinkCentring_hom]
  refine Eq.trans ?_ (congrArg (· ≫ _) (centringApp_precomp η η a x (idObj k C M) m).symm)
  rw [centringApp_idObj]
  change _ = ((_ ≫ m ⊴ᵣ ((G.obj a).2.β x).hom ≫ (αᵣ m x (G.obj a).1).hom) ≫ 𝟙 _) ≫ _
  rw [Category.comp_id]
  exact ((Category.assoc _ _ _).trans (congrArg (fun t ↦ _ ≫ t) ((Category.assoc _ _ _).trans
    ((congrArg (fun t ↦ _ ≫ t) (Iso.hom_inv_id _)).trans (Category.comp_id _))))).symm

end Canon.CocontinuousModuleFunctor
