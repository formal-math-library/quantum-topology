import Canon.Lyubashenko.Proofs.Bichrome.BlowDown
import Canon.Lyubashenko.Proofs.Bichrome.CutValue
import Canon.Lyubashenko.Proofs.Bichrome.FreshColours
import Canon.Lyubashenko.Proofs.Bichrome.IntegralAntipode
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lyubashenko.Proofs.SurgeryAlgebra

/-!
# The setting of the renormalised invariant

In a unimodular finite ribbon category a two-sided integral of the coend is fixed by the
reversals of the legs, and with the modified trace the value of graphs with red and blue colours
obeys the laws of red loops, with the factors of the kinked circles.

## Main results

* `Lyubashenko.Bichrome.isReversalFixed_of_unimodular`
* `Lyubashenko.Bichrome.redLaws_of_unimodular`
* `Lyubashenko.Bichrome.trace_tensor_rightDual`: the partial trace property of the trace.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Canon TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}

/-- An antipode of the coend fixes the integral. -/
theorem exists_antipode_fixing (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X)
    (hΛ : IsTwoSidedIntegral m ε Λ) :
    ∃ γ : F ⟶ F, IsDualCoendAntipode (𝟭 C) F i γ ∧ Λ ≫ γ = Λ := by
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  have := hC.2
  have := isTensor hC h1
  have := isFiniteTensorCategory_of_isTensor k C
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  exact ⟨γ, hγ, integral_comp_antipode k hu hF hm he hΛ hγ⟩

/-- **The integral is fixed by the reversals of the legs.** -/
theorem isReversalFixed_of_unimodular (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε)
    (hΛ : IsTwoSidedIntegral m ε Λ) :
    letI := toOtherRibbonCategory θ hθ
    IsReversalFixed (toRightCoendLeg i) Λ := by
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  obtain ⟨γ, hγ, hΛγ⟩ := exists_antipode_fixing hC h1 hu hF hm he hΛ
  exact isReversalFixed_integral hθ hF hγ he hΛγ

/-- **The value of admissible graphs obeys the laws of red loops** with the factors `Δ±`. -/
theorem redLaws_of_unimodular (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : IsTwoSidedIntegral m ε Λ) {dp dm : k} (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C))
    (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C)) (hd : dp * dm ≠ 0)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {red : C → Prop} {ρ : C} (hρ : red ρ) :
    letI := toOtherRibbonCategory θ hθ
    RibbonValue.RedLaws (graphValue (toRightCoendLeg i) Λ red fun P f => t P f) ρ
      (IsAdmissibleGraph red (isProjective C)) dp dm := by
  let _ := toOtherRibbonCategory θ hθ
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  obtain ⟨γ, hγ, hΛγ⟩ := exists_antipode_fixing hC h1 hu hF hm he hΛ
  have hθF' : ∀ X : C, i X ≫ θF.inv = ((θ.inv.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := fun X => by
    rw [Iso.comp_inv_eq, Category.assoc, hθF, ← comp_whiskerRight_assoc]
    simp
  refine redLaws_graphValue (isRightDualCoend_toRightCoendLeg hF) ht.2.1 t ht.2.2.1
    (isReversalFixed_integral hθ hF hγ he hΛγ) (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd)
    (fun o A => ?_) (fun _ hS => exists_freshColour hC h1 hS) hρ
  refine exists_kinkedCircleForm_integral hθ hF hγ hm he hΛ hΛγ o A
    (toRightCoendLeg_comp_twistForm hθ he hθF hθF' o) ?_
  cases o
  exacts [hdm, hdp]

omit [IsAlgClosed k] [MonoidalLinear k C] [MonoidalPreadditive C] in
/-- **The partial trace property**: the trace at `V ⊗ Vᘁ` is that of the partial trace. -/
theorem trace_tensor_rightDual (hθ : IsRibbon θ)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {V : C} (hV : isProjective C V) :
    letI := toOtherRibbonCategory θ hθ
    ∀ (h : isProjective C (V ⊗ (Vᘁ : C))) (f : V ⊗ (Vᘁ : C) ⟶ V ⊗ (Vᘁ : C)),
      t ⟨_, h⟩ f = t ⟨V, hV⟩ (Canon.rightPartialTrace (Vᘁ : C) f) := by
  let _ := toOtherRibbonCategory θ hθ
  intro h f
  rw [← rightPartialTrace_eq_twisted (fun _ => rfl) (Vᘁ : C) f]
  exact ht.2.2.2 ⟨V, hV⟩ _ h f

end Lyubashenko.Bichrome

end
