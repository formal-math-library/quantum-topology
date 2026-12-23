import Canon.Other.Proofs.Category.AmbidextrousObject
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace

/-!
# The modified trace of an ambidextrous object

For a retract `P` of `J ⊗ X` the trace of `f` is the scalar of the right partial trace of the
transported endomorphism of `J ⊗ X`. Ambidexterity makes that scalar cyclic, hence independent
of the retraction. The retracts of the `J ⊗ X` form an ideal of a braided category.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

namespace ModifiedTraceConstruction

variable {J : C}

omit [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] in
/-- Whiskering on the left commutes with scalars. -/
lemma whiskerLeft_smul_id (A B : C) (c : k) : A ◁ (c • 𝟙 B) = c • 𝟙 (A ⊗ B) := by
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

/-- The key step: composites in the two orders have the same partial trace. -/
lemma rightPartialTrace_comp_comm (hJ : IsAmbidextrous k J) {X Y : C} (g : J ⊗ X ⟶ J ⊗ Y)
    (h : J ⊗ Y ⟶ J ⊗ X) :
    rightPartialTrace X (g ≫ h) = rightPartialTrace Y (h ≫ g) := by
  obtain ⟨c₀, hc₀⟩ := hJ.hasScalarEnd.bijective_smul_id.2 (RibbonCategory.twist J).hom
  obtain ⟨a, ha⟩ := hJ.hasScalarEnd.bijective_smul_id.2 (rightPartialTrace X (g ≫ h))
  obtain ⟨b, hb⟩ := hJ.hasScalarEnd.bijective_smul_id.2 (rightPartialTrace Y (h ≫ g))
  simp only at hc₀ ha hb
  set F : (J ⊗ J) ⊗ X ⟶ (J ⊗ J) ⊗ X := (α_ J J X).hom ≫ J ◁ g ≫ (α_ J J Y).inv ≫
    (β_ J J).hom ▷ Y ≫ (α_ J J Y).hom ≫ J ◁ h ≫ (α_ J J X).inv with hF
  have hL : leftPartialTrace J (rightPartialTrace X F) = (c₀ * a) • 𝟙 J := by
    rw [leftPartialTrace_rightPartialTrace]
    have : (α_ J J X).inv ≫ F ≫ (α_ J J X).hom =
        J ◁ g ≫ ((α_ J J Y).inv ≫ (β_ J J).hom ▷ Y ≫ (α_ J J Y).hom) ≫ J ◁ h := by
      simp [hF]
    rw [this, leftPartialTrace_naturality, leftPartialTrace_whiskerRight,
      leftPartialTrace_eq_rightPartialTrace, Iso.inv_hom_id_assoc, rightPartialTrace_braiding,
      ← hc₀, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul, rightPartialTrace_smul, ← ha, smul_smul]
  have hR : rightPartialTrace J (rightPartialTrace X F) = (b * c₀) • 𝟙 J := by
    have hF' : F = (α_ J J X).hom ≫
        ((J ◁ g ≫ (α_ J J Y).inv ≫ (β_ J J).hom ▷ Y ≫ (α_ J J Y).hom) ≫ J ◁ h) ≫
          (α_ J J X).inv := by
      simp [hF]
    rw [hF', ← rightPartialTrace_tensor, rightPartialTrace_slide, rightPartialTrace_tensor]
    have : (α_ J J Y).hom ≫
        (J ◁ h ≫ J ◁ g ≫ (α_ J J Y).inv ≫ (β_ J J).hom ▷ Y ≫ (α_ J J Y).hom) ≫
          (α_ J J Y).inv =
        𝟙 (J ⊗ J) ▷ Y ≫ ((α_ J J Y).hom ≫ J ◁ (h ≫ g) ≫ (α_ J J Y).inv) ≫
          (β_ J J).hom ▷ Y := by
      simp
    rw [this, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft, ← hb,
      whiskerLeft_smul_id, Category.id_comp, Linear.smul_comp, Category.id_comp,
      rightPartialTrace_smul, rightPartialTrace_braiding, ← hc₀, smul_smul]
  have heq : c₀ * a = b * c₀ :=
    hJ.hasScalarEnd.bijective_smul_id.1 (show (c₀ * a) • 𝟙 J = (b * c₀) • 𝟙 J by
      rw [← hL, ← hR, hJ.partialTrace_eq])
  have hc₀' : c₀ ≠ 0 := by
    rintro rfl
    have hid : 𝟙 J = (0 : k) • 𝟙 J := by
      rw [← (RibbonCategory.twist J).hom_inv_id, ← hc₀]; simp
    exact one_ne_zero (hJ.hasScalarEnd.bijective_smul_id.1 (a₁ := (1 : k)) (a₂ := (0 : k))
      (by simpa using hid))
  rw [← ha, ← hb, mul_left_cancel₀ hc₀' (by rw [heq, mul_comm] : c₀ * a = c₀ * b)]

/-- The form on endomorphisms of a retract of `J ⊗ X`: the scalar of the right partial trace. -/
noncomputable def form (hJ : HasScalarEnd_o k J) {P X : C} (R : Retract P (J ⊗ X)) :
    (P ⟶ P) →ₗ[k] k where
  toFun f := endScalar k (h := hJ) (rightPartialTrace X (R.r ≫ f ≫ R.i))
  map_add' f g := by simp [rightPartialTrace_add]
  map_smul' c f := by simp [rightPartialTrace_smul]

lemma form_apply (hJ : HasScalarEnd_o k J) {P X : C} (R : Retract P (J ⊗ X)) (f : P ⟶ P) :
    form hJ R f = endScalar k (h := hJ) (rightPartialTrace X (R.r ≫ f ≫ R.i)) := rfl

/-- The form is cyclic, whatever the two retractions. -/
lemma form_cyclic (hJ : IsAmbidextrous k J) {U V X Y : C} (R : Retract U (J ⊗ X))
    (S : Retract V (J ⊗ Y)) (g : U ⟶ V) (h : V ⟶ U) :
    form hJ.hasScalarEnd R (g ≫ h) = form hJ.hasScalarEnd S (h ≫ g) := by
  rw [form_apply, form_apply]
  congr 1
  have e₁ : R.r ≫ (g ≫ h) ≫ R.i = (R.r ≫ g ≫ S.i) ≫ (S.r ≫ h ≫ R.i) := by simp
  have e₂ : S.r ≫ (h ≫ g) ≫ S.i = (S.r ≫ h ≫ R.i) ≫ (R.r ≫ g ≫ S.i) := by simp
  rw [e₁, e₂, rightPartialTrace_comp_comm hJ]

/-- The form does not depend on the retraction. -/
lemma form_eq (hJ : IsAmbidextrous k J) {P X Y : C} (R : Retract P (J ⊗ X))
    (S : Retract P (J ⊗ Y)) :
    form hJ.hasScalarEnd R = form hJ.hasScalarEnd S := by
  ext f
  simpa using form_cyclic hJ R S f (𝟙 P)

/-- The trace on the ideal generated by `J`. -/
noncomputable def modifiedTrace (hJ : IsAmbidextrous k J) (P : C)
    (hP : rightIdealGeneratedBy J P) : (P ⟶ P) →ₗ[k] k :=
  form hJ.hasScalarEnd hP.choose_spec.some

lemma modifiedTrace_eq (hJ : IsAmbidextrous k J) {P X : C} (hP : rightIdealGeneratedBy J P)
    (R : Retract P (J ⊗ X)) :
    modifiedTrace hJ P hP = form hJ.hasScalarEnd R :=
  form_eq hJ _ _

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Closing up the unit gives back the identity. -/
lemma rightPartialTrace_unit_id (X : C) :
    rightPartialTrace (𝟙_ C) (𝟙 (X ⊗ 𝟙_ C)) = 𝟙 X := by
  have e : rightPartialTrace (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) = 𝟙 (𝟙_ C) := by
    rw [← catDim_unit, ← catTrace_id, catTrace_eq_rightPartialTrace]; simp
  have h : rightPartialTrace (𝟙_ C) (𝟙 ((X ⊗ 𝟙_ C) ⊗ 𝟙_ C)) = 𝟙 (X ⊗ 𝟙_ C) := by
    simpa [e] using rightPartialTrace_whiskerLeft X (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C))
  calc
    _ = rightPartialTrace (𝟙_ C)
        ((ρ_ X).inv ▷ 𝟙_ C ≫ 𝟙 ((X ⊗ 𝟙_ C) ⊗ 𝟙_ C) ≫ (ρ_ X).hom ▷ 𝟙_ C) := by simp
    _ = 𝟙 X := by rw [rightPartialTrace_naturality, h]; simp

/-- The trace of the identity of the generator is one. -/
lemma modifiedTrace_id (hJ : IsAmbidextrous k J) (h : rightIdealGeneratedBy J J) :
    modifiedTrace hJ J h (𝟙 J) = 1 := by
  have := hJ.hasScalarEnd
  rw [modifiedTrace_eq hJ h ({ i := (ρ_ J).inv, r := (ρ_ J).hom } : Retract J (J ⊗ 𝟙_ C)),
    form_apply]
  refine endScalar_eq_iff.2 ?_
  rw [one_smul, Category.id_comp, Iso.hom_inv_id, rightPartialTrace_unit_id]

/-- A retraction of `U` tensored with `W` on the right. -/
def retractTensor {U X : C} (R : Retract U (J ⊗ X)) (W : C) :
    Retract (U ⊗ W) (J ⊗ X ⊗ W) where
  i := R.i ▷ W ≫ (α_ J X W).hom
  r := (α_ J X W).inv ≫ R.r ▷ W
  retract := by simp [← comp_whiskerRight]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [RibbonCategory C] in
/-- In a braided category the retracts of the `J ⊗ X` form an ideal. -/
lemma isObjectIdeal_rightIdealGeneratedBy (J : C) :
    IsObjectIdeal (rightIdealGeneratedBy J) := by
  have right : ∀ (W : C) {X : C}, rightIdealGeneratedBy J X →
      rightIdealGeneratedBy J (X ⊗ W) :=
    fun W _ ⟨Y, ⟨R⟩⟩ => ⟨Y ⊗ W, ⟨retractTensor R W⟩⟩
  refine ⟨fun {U X} S ⟨Y, ⟨R⟩⟩ => ⟨Y, ⟨S.trans R⟩⟩, fun W X hX => ?_, right⟩
  obtain ⟨Y, ⟨R⟩⟩ := right W hX
  exact ⟨Y, ⟨{ i := (β_ W X).hom ≫ R.i, r := R.r ≫ (β_ W X).inv }⟩⟩

/-- The trace is a modified trace. -/
lemma isModifiedTrace (hJ : IsAmbidextrous k J) :
    IsModifiedTrace k (rightIdealGeneratedBy J) (modifiedTrace hJ) := by
  have cyc : ∀ {U V : C} (hU : rightIdealGeneratedBy J U) (hV : rightIdealGeneratedBy J V)
      (g : U ⟶ V) (h : V ⟶ U),
      modifiedTrace hJ U hU (g ≫ h) = modifiedTrace hJ V hV (h ≫ g) :=
    fun hU hV g h => form_cyclic hJ _ _ g h
  have right : ∀ {U W : C} (hU : rightIdealGeneratedBy J U)
      (hUW : rightIdealGeneratedBy J (U ⊗ W)) (f : U ⊗ W ⟶ U ⊗ W),
      modifiedTrace hJ (U ⊗ W) hUW f = modifiedTrace hJ U hU (rightPartialTrace W f) := by
    intro U W hU hUW f
    obtain ⟨X, ⟨R⟩⟩ := id hU
    rw [modifiedTrace_eq hJ hUW (retractTensor R W), modifiedTrace_eq hJ hU R, form_apply,
      form_apply, rightPartialTrace_tensor]
    congr 2
    rw [← rightPartialTrace_naturality]
    congr 1
    simp [retractTensor]
  refine ⟨cyc, right, ?_⟩
  intro U W hU hWU f
  have hUW : rightIdealGeneratedBy J (U ⊗ W) := by
    obtain ⟨X, ⟨R⟩⟩ := id hU
    exact ⟨X ⊗ W, ⟨retractTensor R W⟩⟩
  rw [leftPartialTrace_eq_rightPartialTrace, ← right hU hUW, cyc hUW hWU (β_ W U).inv]
  simp

/-- The value on an endomorphism is forced by the value on the identity of `J`. -/
lemma eq_smul (hJ : IsAmbidextrous k J)
    {t : ∀ P : C, rightIdealGeneratedBy J P → ((P ⟶ P) →ₗ[k] k)}
    (ht : IsModifiedTrace k (rightIdealGeneratedBy J) t) (hJ' : rightIdealGeneratedBy J J)
    (P : C) (hP : rightIdealGeneratedBy J P) :
    t P hP = t J hJ' (𝟙 J) • modifiedTrace hJ P hP := by
  obtain ⟨X, ⟨R⟩⟩ := id hP
  have hJX : rightIdealGeneratedBy J (J ⊗ X) := ⟨X, ⟨Retract.refl _⟩⟩
  ext f
  rw [modifiedTrace_eq hJ hP R, LinearMap.smul_apply, form_apply, smul_eq_mul]
  have h₁ : t P hP f = t (J ⊗ X) hJX (R.r ≫ f ≫ R.i) := by
    rw [ht.cyclic hJX hP R.r (f ≫ R.i), Category.assoc, R.retract, Category.comp_id]
  obtain ⟨c, hc⟩ := hJ.hasScalarEnd.bijective_smul_id.2 (rightPartialTrace X (R.r ≫ f ≫ R.i))
  simp only at hc
  have := hJ.hasScalarEnd
  have hs : endScalar k (c • 𝟙 J) = c := endScalar_eq_iff.2 rfl
  rw [h₁, ht.right_partial hJ' hJX, ← hc, hs, map_smul, smul_eq_mul, mul_comm]

end ModifiedTraceConstruction

end Canon
