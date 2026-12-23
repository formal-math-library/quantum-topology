import Canon.Other.Proofs.HigherCategory.TensorMorita.Zigzag
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Evaluation
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.TensorBimodule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Unit
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BimoduleExtension

/-!
# The zigzag of evaluation

For a `C`-`D`-bimodule category `M`, let the unit send `d` to the right action of `d` and let the
counit extend evaluation along a balanced functor out of `M` and its module functors into `C`.
Then the zigzag at `M` is the identity, by evaluation of endofunctors.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Proposition 3.2.1;
Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Proposition 5.19.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

section Action

variable {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [Category M]
  [MonoidalLeftAction C M] {x x' y y' : C}

/-- A commuting square, with two sides inverted, acted on an object. -/
theorem actionHomLeft_inv_square (i : y ≅ x) (j : y' ≅ x') (n : M) {f : x ⟶ x'} {g : y ⟶ y'}
    (h : g ≫ j.hom = i.hom ≫ f) : f ⊵ₗ n ≫ j.inv ⊵ₗ n = i.inv ⊵ₗ n ≫ g ⊵ₗ n := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft]
  exact congrArg (· ⊵ₗ n) (CommSq.vert_inv ⟨h⟩).w

/-- A commuting triangle, with two sides inverted, acted on an object. -/
theorem actionHomLeft_inv_triangle (i : y ≅ x) (j : y' ≅ x) (n : M) {g : y ⟶ y'}
  (h : g ≫ j.hom = i.hom) :
    i.inv ⊵ₗ n ≫ g ⊵ₗ n = j.inv ⊵ₗ n := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, (Iso.eq_comp_inv j).2 h, Iso.inv_hom_id_assoc]

/-- A comparison with a tensor product on the right, acted on an object. -/
theorem actionHomLeft_inv_rightAssoc (i : y ≅ x) {c : C} (j : y' ≅ x ⊗ c) (n : M) {r : y ⊗ c ⟶ y'}
    (h : r ≫ j.hom = i.hom ▷ c) :
    (αₗ x c n).hom ≫ i.inv ⊵ₗ (c ⊙ₗ n) ≫ (αₗ y c n).inv ≫ r ⊵ₗ n = j.inv ⊵ₗ n := by
  rw [(Iso.eq_comp_inv j).2 h]
  simp [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalCategory.comp_whiskerRight_assoc]

/-- A comparison with a tensor product on the left, acted on an object. -/
theorem actionHomLeft_inv_leftAssoc (i : y ≅ x) {c : C} (j : y' ≅ x')
  (n : M) {r : c ⊗ y ⟶ y'} {μ : c ⊗ x ⟶ x'}
    (h : r ≫ j.hom = c ◁ i.hom ≫ μ) :
    c ⊴ₗ i.inv ⊵ₗ n ≫ (αₗ c y n).inv ≫ r ⊵ₗ n =
      ((αₗ c x n).inv ≫ μ ⊵ₗ n) ≫ j.inv ⊵ₗ n := by
  have e : c ⊴ₗ i.inv ⊵ₗ n ≫ (αₗ c y n).inv = (αₗ c x n).inv ≫ (c ◁ i.inv) ⊵ₗ n := by
    rw [← cancel_mono (αₗ c y n).hom]
    simp
  rw [(Iso.eq_comp_inv j).2 h, reassoc_of% e, Category.assoc, Category.assoc,
    ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Action

variable {k : Type w} [CommRing k]
  {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [HasColimitsOfSize.{v, v} C]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft C c : C ⥤ C)]
  [IsBilinearAction k C C]
  {D : Type (max u v)} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]
  {M : Type (max u v)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M] [IsBilinearAction k C M]
  [HasColimitsOfSize.{v, v} M]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft M c)]
  [∀ d : D, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft D m : D ⥤ M)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M M)]
  {Q : Type (max u v)} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction C Q] [MonoidalRightAction C Q] [BimoduleCategory k C C Q]
  (hMr : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))
  (hMl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M c))
  {T : BimoduleBalancedFunctor k C D C M (ShrinkHoms (CocontinuousModuleFunctor k C M C)) Q}
  (X : BimoduleExtension T (evalBimoduleBalanced k C D C M C))

/-- The zigzag at `M`, which evaluates endofunctors. -/
noncomputable def evalZigzag :
    BimoduleZigzagRightData (tensorBimoduleBalanced (D := D) (E := D) (M := M) hMr hMl) T
      (unitBimoduleFunctor k C D M) X.G :=
  ⟨evalBimoduleBalanced k C D D M M,
    fun n' φ n => (MonoidalLeftAction.actionRight C n).mapIso (X.iso n' φ).symm,
    fun n d => Iso.refl (n ⊙ᵣ d),
    ⟨fun {a b} f φ n =>
       actionHomLeft_inv_square (X.iso a φ) (X.iso b φ) n (X.iso_naturality_left f φ),
     fun n' {φ ψ} f n =>
       (congrArg (· ≫ _) (app_tensorShrink_map hMr f n n')).trans
         (actionHomLeft_inv_square (X.iso n' φ) (X.iso n' ψ) n (X.iso_naturality_right n' f)),
     fun n' φ {a b} f =>
       (congrArg (· ≫ _) (app_tensorShrink_obj_map hMr φ f n')).trans
         (MonoidalLeftAction.action_exchange (X.iso n' φ).inv f),
     fun n' c φ n => Eq.trans
       (actionHomLeft_inv_triangle (X.iso (n' ⊙ᵣ c) φ) (X.iso n' (c ⊙ₗ φ)) n
         ((X.iso_balance n' c φ).trans (Category.comp_id _)))
       ((Category.id_comp _).trans
         ((congrArg (· ≫ _) (app_tensorLeftIso_hom hMr c φ n n')).trans (Category.id_comp _))).symm,
     fun n' φ d n =>
       (congrArg (· ≫ _) (app_tensorBalance_hom hMr φ d n n')).trans
         (actionHomLeft_inv_rightAssoc (X.iso n' φ) (X.iso n' (φ ⊙ᵣ d)) n
           ((Category.assoc _ _ _).trans
             ((X.iso_rightAction n' φ d).trans (Category.comp_id _)))),
     fun d n' φ n =>
       actionHomLeft_inv_leftAssoc (X.iso n' φ) (X.iso (d ⊙ₗ n') φ) n
         ((Category.assoc _ _ _).trans (X.iso_leftAction d n' φ)),
     fun n' φ n c => Eq.trans
       (BimoduleCategory.middle_naturality_left (X.iso n' φ).inv n c)
       ((Category.id_comp _).trans
         (congrArg (· ≫ _) (app_tensorRightIso_hom hMr φ n c n'))).symm,
     fun {a b} f d => (Category.comp_id _).trans (Category.id_comp _).symm,
     fun n {a b} f =>
       ((Category.comp_id _).trans (app_unitFunctor_map f n)).trans (Category.id_comp _).symm,
     fun n d' d => by
       refine (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (app_unitLeft_hom d' d n)
         (Category.id_comp _)).trans ?_)
       exact Iso.inv_hom_id _,
     fun c n d => by
       refine (Category.comp_id _).trans ?_
       change μₗ (ShrinkHoms.fromShrinkHoms ((unitFunctor k C D M).obj d)).obj.functor c n =
         c ⊴ₗ 𝟙 _ ≫ (BimoduleCategory.middle k c n d).inv
       rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp]
       exact μₗ_action_idObj d c n,
     fun n d d' => by
       refine (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (app_shrinkUnitRightIso_hom d d' n)
         (Category.id_comp _)).trans ?_)
       exact (Iso.inv_hom_id _).trans (MonoidalRightAction.id_actionHomLeft _ _).symm⟩⟩

end Canon.CocontinuousModuleFunctor
