/-
Traces on ideals of a pivotal category, on the generic simple objects.
-/
import Canon.RelativeModular.Spherical
import Canon.RelativeModular.Spherical.AmbidextrousTrace

/-!
# Traces on ideals and ambidextrous traces

A trace on an ideal of a pivotal category is cyclic and is compatible with the partial traces on
both sides. On the objects of any class in the ideal it is an ambidextrous trace. So a trace on the
ideal that the generic simple objects generate gives the trace that the state sum of modified
6j-symbols asks for.

## Main results

* `FurtherTheory.isAmbidextrousTrace_of_isIdeal`: the restriction to a class in the ideal.
* `FurtherTheory.isAmbidextrousTrace_iff_of_isIdeal`: on the ideal the two notions agree.
* `RelativeModular.exists_isAmbidextrousTrace_of_isIdeal`: the generic simple objects.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB TensorCat

universe w₁ w v u

variable {k : Type w} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

namespace FurtherTheory

omit [Preadditive C] [PivotalCategoryB C] in
/-- An ideal contains the dual of each of its objects. -/
private theorem rightDual_mem {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) {V : C}
    (hV : I V) : I (Vᘁ : C) := by
  have := hI.1
  refine I.prop_of_retract (X := (Vᘁ : C)) (Y := (Vᘁ : C) ⊗ (V ⊗ (Vᘁ : C)))
    { i := (ρ_ _).inv ≫ (Vᘁ : C) ◁ η_ V (Vᘁ : C)
      r := (α_ _ _ _).inv ≫ ε_ V (Vᘁ : C) ▷ (Vᘁ : C) ≫ (λ_ _).hom
      retract := ?_ } (hI.2 _ _ (hI.2 _ _ hV).1).2
  simp only [Category.assoc, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- **A trace on an ideal restricts to an ambidextrous trace** on the objects of any class in the
ideal: the family `t` is cyclic on the ideal `I`, and its value at an endomorphism of a tensor
product with an object of `I` is the value at the partial trace that keeps this object. -/
theorem isAmbidextrousTrace_of_isIdeal [CommRing k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {A I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) (hA : A ≤ I)
    {t : ∀ V : C, (V ⟶ V) →ₗ[k] k}
    (cyclic : ∀ V W, I V → I W → ∀ (f : V ⟶ W) (g : W ⟶ V), t V (f ≫ g) = t W (g ≫ f))
    (right : ∀ V W, I V → ∀ f : V ⊗ W ⟶ V ⊗ W, t _ f = t V (partialTracePlus pivotalNatIso f))
    (left : ∀ V W, I V → ∀ f : W ⊗ V ⟶ W ⊗ V, t _ f = t V (partialTraceMinus pivotalNatIso f)) :
    IsAmbidextrousTrace k A t := by
  have hdual : ∀ V, I V → ∀ f : V ⟶ V, t V f = t (Vᘁ : C) (fᘁ) := fun V hV f => by
    have h₁ := right V (Vᘁ : C) hV (capCupRight V ≫ f ▷ (Vᘁ : C))
    have h₂ := left (Vᘁ : C) V (rightDual_mem hI hV) (capCupRight V ≫ f ▷ (Vᘁ : C))
    rwa [partialTraceMinus_eq_ptrLeft, ptrLeft_capCupRight_whiskerRight, h₁,
      partialTracePlus_eq_ptrRight, ptrRight_comp_right, ptrRight_capCupRight,
      Category.id_comp] at h₂
  have hturn : ∀ V, I V → ∀ f : (Vᘁ : C) ⟶ (Vᘁ : C),
      t V ((pivotalIso V).hom ≫ fᘁ ≫ (pivotalIso V).inv) = t (Vᘁ : C) f := fun V hV f => by
    have hV' := rightDual_mem hI hV
    rw [cyclic _ _ hV (rightDual_mem hI hV'), Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hdual _ hV' f]
  exact ⟨fun X Y hX hY f => (hturn X (hA _ hX) _).trans
      ((left _ _ (rightDual_mem hI (hA _ hX)) f).symm.trans (right _ _ (hA _ hY) f)),
    fun X Y hX hY f => (hturn X (hA _ hX) _).trans
      ((right _ _ (rightDual_mem hI (hA _ hX)) f).symm.trans (left _ _ (hA _ hY) f))⟩

/-- **The ambidextrous traces on an ideal are the traces on the ideal**: the families that are
cyclic on the ideal `I` and whose value at an endomorphism of a tensor product with an object of `I`
is the value at the partial trace that keeps this object. -/
theorem isAmbidextrousTrace_iff_of_isIdeal [CommRing k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I)
    (t : ∀ V : C, (V ⟶ V) →ₗ[k] k) :
    IsAmbidextrousTrace k I t ↔
      (∀ V W, I V → I W → ∀ (f : V ⟶ W) (g : W ⟶ V), t V (f ≫ g) = t W (g ≫ f)) ∧
      (∀ V W, I V → ∀ f : V ⊗ W ⟶ V ⊗ W, t _ f = t V (partialTracePlus pivotalNatIso f)) ∧
      ∀ V W, I V → ∀ f : W ⊗ V ⟶ W ⊗ V, t _ f = t V (partialTraceMinus pivotalNatIso f) := by
  refine ⟨fun h => ?_, fun h => isAmbidextrousTrace_of_isIdeal hI le_rfl h.1 h.2.1 h.2.2⟩
  have hdual : ∀ {V : C} (f : V ⟶ V),
      (pivotalIso V).hom ≫ ((fᘁ)ᘁ : ((Vᘁ : C)ᘁ : C) ⟶ _) ≫ (pivotalIso V).inv = f := fun f => by
    rw [← Category.assoc, ← pivotalIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine ⟨fun V W hV hW f g => ?_, fun V W hV f => ?_, fun V W hV f => ?_⟩
  · have h₁ := h.left V W hV hW (g ▷ (Vᘁ : C) ≫ capCupRight V ≫ f ▷ (Vᘁ : C))
    rwa [partialTracePlus_eq_ptrRight, ptrRight_natural, ptrRight_capCupRight, Category.id_comp,
      partialTraceMinus_eq_ptrLeft, ptrLeft_cyclic, Category.assoc, ← comp_whiskerRight,
      ptrLeft_capCupRight_whiskerRight, hdual] at h₁
  · have h₁ := h.right V (V ⊗ W) hV (hI.2 V W hV).1 (capCup (𝟙 _) f)
    rw [partialTracePlus_eq_ptrRight, ptrRight_capCup, partialTraceMinus_eq_ptrLeft, ptrLeft_capCup,
      hdual, Category.comp_id, Category.id_comp] at h₁
    rw [← h₁, partialTracePlus_eq_ptrRight]
  · have h₁ := h.left V (W ⊗ V) hV (hI.2 V W hV).2 (capCup' (𝟙 _) f)
    rw [partialTraceMinus_eq_ptrLeft, ptrLeft_capCup', partialTracePlus_eq_ptrRight,
      ptrRight_capCup', hdual, Category.comp_id, Category.id_comp] at h₁
    rw [← h₁, partialTraceMinus_eq_ptrLeft]

end FurtherTheory

namespace RelativeModular

/-- **A trace on the ideal that the generic simple objects generate**, with the modified dimension
`d` as its values at their identities, gives the ambidextrous trace on the generic simple objects
that `stateSum_independent` asks for. -/
theorem exists_isAmbidextrousTrace_of_isIdeal [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {G : Type w₁} {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}
    {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I) (hA : IsGenericSimple k 𝒞 X ≤ I)
    {t : ∀ V : C, (V ⟶ V) →ₗ[k] k}
    (cyclic : ∀ V W, I V → I W → ∀ (f : V ⟶ W) (g : W ⟶ V), t V (f ≫ g) = t W (g ≫ f))
    (right : ∀ V W, I V → ∀ f : V ⊗ W ⟶ V ⊗ W, t _ f = t V (partialTracePlus pivotalNatIso f))
    (left : ∀ V W, I V → ∀ f : W ⊗ V ⟶ W ⊗ V, t _ f = t V (partialTraceMinus pivotalNatIso f))
    (hd : ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V) :
    ∃ t : ∀ V : C, (V ⟶ V) →ₗ[k] k,
      FurtherTheory.IsAmbidextrousTrace k (IsGenericSimple k 𝒞 X) t ∧
        ∀ V, IsGenericSimple k 𝒞 X V → t V (𝟙 V) = d V :=
  ⟨t, FurtherTheory.isAmbidextrousTrace_of_isIdeal hI hA cyclic right left, hd⟩

end RelativeModular
