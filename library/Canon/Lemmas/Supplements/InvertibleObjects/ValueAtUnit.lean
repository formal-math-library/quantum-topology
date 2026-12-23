import Canon.Lemmas.FurtherTheory.LinearFunctors.Action
import Canon.Lemmas.FurtherTheory.LinearFunctors.FreeModule

/-!
# Linear functors and their values at the unit

A monoidal functor `f : A ⟶ B` makes `B` a module over `A`.  A linear functor from `A` to `B` sends
`a` to `f a ⊗ x`, where `x` is its value at the unit.

## Main results

* `Supplements.InvertibleObjects.areNaturallyEquivalent_underlying`
* `Supplements.InvertibleObjects.exists_isEquivalence_value`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FurtherTheory FurtherTheory.ModuleAlong FurtherTheory.UnitValue leftModuleOfFunctor
open FoundationalLemmas.MonoidalTensor
open LanglandsTheory.RankOne (isLeftTensored_leftModuleOfFunctor)

namespace Supplements.InvertibleObjects

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  (hp : IsDeltaMonoidal 1 p) (hf : IsMonoidalFunctor p q f)
  {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶ deltaUnderlying 1 q}
  (hT : IsMonoidalProduct q T)
  {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
  (hu : IsMonoidalUnit p ((source₀ p).app _ u₀))

include hp hT hu

/-- **A linear functor out of `A` is given by its value at the unit**: it sends `a` to `f a ⊗ x`,
where `x` is this value. -/
theorem areNaturallyEquivalent_underlying
    {G : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor q f}
    (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q f) G) :
    AreNaturallyEquivalent (hG.underlying ≫ fibreSource hf.1 0)
      (lift (source₀ p ≫ fibreMap f hf.1 (NDelta.corolla 1))
        (SSet.const ((hG.underlying ≫ fibreSource hf.1 0).app _ u₀)) ≫ T) := by
  have hid := isMonoidalFunctor_id p
  have hA := isLeftTensored_leftModuleOfFunctor hp hp hid
  have hM := isLeftTensored_leftModuleOfFunctor hp hT.1 hf
  obtain ⟨T₀, hT₀⟩ := hp.exists_isMonoidalProduct
  obtain ⟨T₁, hT₁⟩ := exists_isActionFunctor hA
  obtain ⟨T₂, hT₂⟩ := exists_isActionFunctor hM
  let S := source₀ p
  let g : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreMap f hf.1 _
  let F : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
    tensoredUnderlying p (toAlgebra q f) := hG.underlying
  let R : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    fibreSource hf.1 0
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) :=
    (isEquivalence_fibreSource_zero hp hT.1 hf.1).2.1
  -- the unit acts as the identity
  have h₁ : AreNaturallyEquivalent (lift S (SSet.const u₀) ≫ T₁) (𝟙 _) := by
    obtain ⟨_, _, S', hS, -⟩ := isEquivalence_source₀ hp
    have e₁ : AreNaturallyEquivalent (lift S (SSet.const u₀) ≫ T₁ ≫ S)
        (lift S (SSet.const u₀) ≫ (𝟙 _ ⊗ₘ S) ≫ T₀) :=
      (areNaturallyEquivalent_action hp hid hT₁ hT₀).comp_left (lift S (SSet.const u₀))
    have e₂ := (areNaturallyEquivalent_unit_right hT₀ hu).comp_left S
    rw [comp_lift_assoc, comp_const, Category.comp_id] at e₂
    rw [lift_map_assoc, const_comp, Category.comp_id] at e₁
    have e₃ := (e₁.trans e₂).comp_right S'
    have e₄ := hS.comp_left (lift S (SSet.const u₀) ≫ T₁)
    simp only [Category.assoc, Category.comp_id] at e₃ e₄
    exact e₄.trans (e₃.trans hS.symm)
  have h₂ : AreNaturallyEquivalent (lift S (SSet.const u₀) ≫ T₁ ≫ F)
      (lift S (SSet.const u₀) ≫ (𝟙 _ ⊗ₘ F) ≫ T₂) :=
    (areNaturallyEquivalent_of_isLinearFunctor hA hM hG hT₁ hT₂).comp_left _
  have h₃ : AreNaturallyEquivalent (lift S (SSet.const u₀ ≫ F) ≫ T₂ ≫ R)
      (lift S (SSet.const u₀ ≫ F) ≫ (g ⊗ₘ R) ≫ T) :=
    (areNaturallyEquivalent_action hp hf hT₂ hT).comp_left _
  have h₄ := h₁.comp_right (F ≫ R)
  have h₅ := h₂.comp_right R
  rw [Category.assoc, Category.id_comp] at h₄
  rw [lift_map_assoc, Category.comp_id, const_comp, Category.assoc, Category.assoc,
    Category.assoc] at h₅
  rw [lift_map_assoc, const_comp, const_comp] at h₃
  exact h₄.symm.trans (h₅.trans h₃)

omit hu in
/-- **The linear functors from `A` to `B` that preserve small colimits are the objects of `B`.**
Here `v` sends such a functor `F` to its value at the unit, and `φ F` is `F` on objects. -/
theorem exists_isEquivalence_value
    (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)
    (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1))) :
    ∃ (v : (cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 A)) (toAlgebra q f) : SSet.{u}) ⟶
        deltaUnderlying 1 q)
      (φ : (cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 A)) (toAlgebra q f) : SSet.{u}) _⦋0⦌ →
        ((deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q)),
      InfinityCat.IsEquivalence v ∧
        (∀ F, AreNaturallyEquivalent (φ F)
          (lift (fibreMap f hf.1 (NDelta.corolla 1)) (SSet.const (v.app _ F)) ≫ T)) ∧
        ∀ F (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q f)
          ((homVertexEquiv _ _).symm F.1)),
          AreNaturallyEquivalent (hF.underlying ≫ fibreSource hf.1 0) (source₀ p ≫ φ F) := by
  obtain ⟨u₀, hu⟩ := exists_unit hp
  obtain ⟨_, _, S', hS, hS'⟩ := isEquivalence_source₀ hp
  let L := cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 A)) (toAlgebra q f)
  have hL (F : (L : SSet.{u}) _⦋0⦌) : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q f)
    ((homVertexEquiv _ _).symm F.1) := (vertex_mem_fullSubcomplex_iff _).1 F.2.1.2
  have hR := isEquivalence_fibreSource_zero hp hT.1 hf.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := hR.2.1
  have hv (F : (L : SSet.{u}) _⦋0⦌) : (Subcomplex.homOfLE inf_le_left ≫ linearFunctorsForget p _ _ ≫
      SSet.evalAt _ u₀).app _ F = (hL F).underlying.app _ u₀ :=
    Subtype.ext (evalAt_app_val (Z := L) inf_le_left F u₀)
  have key {g φ : _ ⟶ (deltaUnderlying 1 q : SSet.{u})} {x : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌}
      (h : AreNaturallyEquivalent φ (lift (source₀ p ≫ g) (SSet.const x) ≫ T)) :
      AreNaturallyEquivalent (S' ≫ φ) (lift g (SSet.const x) ≫ T) := by
    have h₁ := h.comp_left S'
    have h₂ := ((hS'.comp_right g).prod_lift
      (areNaturallyEquivalent_refl (SSet.const x))).comp_right T
    rw [comp_lift_assoc, comp_const] at h₁
    rw [Category.assoc, Category.id_comp] at h₂
    exact h₁.trans h₂
  refine ⟨(Subcomplex.homOfLE inf_le_left ≫ linearFunctorsForget p _ _ ≫ SSet.evalAt _ u₀) ≫
    fibreSource hf.1 0, fun F => S' ≫ (hL F).underlying ≫ fibreSource hf.1 0,
    (isEquivalence_evalAt_unit_cocontinuous hp hT.1 hf hu hqc hfc inf_le_left).comp hR,
    fun F => ?_, fun F hF => ?_⟩
  · refine (congrArg (fun x => AreNaturallyEquivalent _ (lift _ (SSet.const
      ((fibreSource hf.1 0).app _ x)) ≫ T)) (hv F)).mpr ?_
    exact key (areNaturallyEquivalent_underlying hp hf hT hu (hL F))
  · have h := hS.comp_right (hF.underlying ≫ fibreSource hf.1 0)
    rwa [Category.id_comp, Category.assoc] at h

end Supplements.InvertibleObjects
