import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.StringNet.DaggerPivotal
import Canon.Lemmas.StringNet.StateInner
import Canon.Lemmas.StringNet.StateRebase
import Canon.Lemmas.StringNet.VertexMoveUnitary

/-!
# Turning vertices is unitary

In a unitary fusion category with the spherical structure of its dagger, turning a vertex around
keeps the inner product of morphisms out of the unit object. So the change of the first sides of
the faces keeps the inner product of the state space.

## Main results

* `StringNet.daggerInner_turnEquiv`: turning one group of legs keeps the inner product.
* `StringNet.stateInner_stateRebase`: the change of first sides keeps the inner product.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- Turning the first factor around to the end keeps the inner product. -/
theorem daggerInner_turnEquiv (A W : C) (u v : 𝟙_ C ⟶ A ⊗ W) :
    daggerInner (turnEquiv A W u) (turnEquiv A W v) = daggerInner u v := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  dsimp only
  rw [← comp_dagger_eq_daggerInner_smul, ← comp_dagger_eq_daggerInner_smul]
  obtain ⟨g, hg⟩ := rightAdjointMate_surjective
    (Pivotal.bendLeft A (Aᘁ : C) u ≫ dagger (Pivotal.bendLeft A (Aᘁ : C) v))
  have hl : turnEquiv A W u ≫ dagger (turnEquiv A W v) = PivotalCategoryB.leftTrace g := by
    rw [turnEquiv_apply, turnEquiv_apply, dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
      dagger_pivotalCoevaluation hU, Category.assoc, ← comp_whiskerRight_assoc, ← hg,
      rightAdjointMate_comp_evaluation, PivotalCategoryB.leftTrace, pivotalCoevaluation,
      Category.assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hr : u ≫ dagger v = PivotalCategoryB.rightTrace g := by
    conv_lhs =>
      rw [← Pivotal.coevaluation_comp_whiskerLeft_bendLeft A (Aᘁ : C) u,
        ← Pivotal.coevaluation_comp_whiskerLeft_bendLeft A (Aᘁ : C) v]
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, hU, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← hg,
      coevaluation_comp_rightAdjointMate_assoc, PivotalCategoryB.rightTrace, pivotalEvaluation,
      comp_whiskerRight, Category.assoc]
  rw [hl, hr, IsSpherical.leftTrace_eq_rightTrace]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion ℂ C] [IsCStarFusion C] [MonoidalCategory C] in
/-- A unitary keeps the inner product. -/
theorem daggerInner_comp_iso_hom [MonoidalCategory C] {S X Y : C} (e : X ≅ Y)
    (he : dagger e.hom = e.inv) (u v : S ⟶ X) :
    daggerInner (u ≫ e.hom) (v ≫ e.hom) = daggerInner u v := by
  unfold daggerInner
  rw [dagger_comp, he, Category.assoc, Iso.hom_inv_id_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include hU in
/-- Turning the first legs of a vertex keeps the inner product. -/
theorem daggerInner_turnList {L : Type t} (A : L → C) {K K' : List L} (L₁ L₂ : List L)
    (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) (u v : 𝟙_ C ⟶ listObj A K) :
    daggerInner (turnList A L₁ L₂ e₁ e₂ u) (turnList A L₁ L₂ e₁ e₂ v) = daggerInner u v := by
  have h1 : dagger (castIso A e₁ ≪≫ appIso A L₁ L₂).hom = (castIso A e₁ ≪≫ appIso A L₁ L₂).inv :=
    dagger_trans_hom (dagger_castIso_hom _ _) (dagger_appIso_hom _ _ _)
  have h2 : dagger ((appIso A L₂ L₁).symm ≪≫ (castIso A e₂).symm).hom =
      ((appIso A L₂ L₁).symm ≪≫ (castIso A e₂).symm).inv := by
    refine dagger_trans_hom ?_ ?_
    · rw [Iso.symm_hom, Iso.symm_inv, ← dagger_appIso_hom, dagger_dagger]
    · rw [Iso.symm_hom, Iso.symm_inv, ← dagger_castIso_hom A e₂, dagger_dagger]
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [daggerInner_comp_iso_hom _ h2, daggerInner_turnEquiv hU, daggerInner_comp_iso_hom _ h1]

variable {D V E F : Type t} [Finite D] [Fintype F] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base base' : F → D}

include hU in
/-- The change of the first sides of the faces keeps the inner product of the state space. -/
theorem stateInner_stateRebase (h : ∀ f, M.face (base f) = M.face (base' f))
    (x z : labelSumSpace ℂ C M o base) :
    stateInner (stateRebase ℂ o h x) (stateRebase ℂ o h z) = stateInner x z := by
  refine stateInner_map_of_pure (L := (stateRebase ℂ o h).toLinearMap) (fun l ψ l₁ χ => ?_) x z
  simp only [LinearEquiv.coe_coe, stateRebase_labelIncl_labelTprod,
    stateInner_labelIncl_labelTprod]
  by_cases hl : l = l₁
  · subst hl
    rw [stateBra_labelIncl_self, stateBra_labelIncl_self]
    exact Finset.prod_congr rfl fun f _ => daggerInner_turnList hU _ _ _ _ _ _ _
  · rw [stateBra_labelIncl_of_ne hl, stateBra_labelIncl_of_ne hl]

end StringNet
