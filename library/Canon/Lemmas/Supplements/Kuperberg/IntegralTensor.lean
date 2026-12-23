/-
Kuperberg's tensor of integrals, and the existence of integrals.
-/
import Canon.Lemmas.Supplements.Kuperberg.IntegralProjector
import Canon.Lemmas.Supplements.Kuperberg.TypedSystem
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Every Hopf object with a dual has integrals

Let `H` be a Hopf object of a symmetric monoidal category with a dual. Kuperberg's tensor `P_R` is
the endomorphism of `H` which is the trace over `h` of `h ⊗ x ↦ 𝒮(𝒮(h₁) x) ⊗ h₂`. It is a right
integral and a right cointegral, both with values in `H`, and its own trace is `1`. For a Hopf
algebra over a field it has rank one, and its two factors are the integrals.

In general the tensor `P_R` does not factor through the unit object. If idempotents split, then it
factors through an invertible object `L`, and `H` has a system of integrals of type `L`. The tensor
`P_R` is the right integral of the system followed by the right cointegral, up to the automorphism
of `L` by which two factors `L` change places.

## Main definitions

* `Supplements.TypedSystem.integralTensor`: the tensor `P_R`.

## Main results

* `Supplements.TypedSystem.comul_integralTensor`, `Supplements.TypedSystem.integralTensor_mul`,
  `Supplements.TypedSystem.trace_integralTensor`: the tensor `P_R` is a right integral and a right
  cointegral of trace `1`.
* `Supplements.TypedSystem.isIso_antipode_of_hasLeftDual`: the antipode is invertible.
* `Supplements.TypedSystem.exists_typedIntegrals`: the existence of a system of integrals.
* `Supplements.TypedSystem.integralTensor_eq_comp`: the two factors of `P_R`.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Supplements.DualAction Supplements.IntegralProjector
open scoped MonObj ComonObj HopfObj

universe v u

namespace Supplements.TypedSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

section Unit

variable {L D X Y : C} {J : 𝟙_ C ⟶ D ⊗ L} {I : D ⊗ L ⟶ 𝟙_ C} (h : J ≫ I = 𝟙 _)

include h

/-- Two morphisms are equal if they are equal after the product with an object `L`, provided that
the unit object is a retract of `D ⊗ L` for some `D`. -/
theorem eq_of_whiskerRight_eq_of_retract {f g : X ⟶ Y} (hfg : f ▷ L = g ▷ L) : f = g := by
  have e (k : X ⟶ Y) : k = (λ_ X).inv ≫ J ▷ X ≫ (α_ D L X).hom ≫
      D ◁ ((β_ L X).hom ≫ k ▷ L ≫ (β_ Y L).hom) ≫ (α_ D L Y).inv ≫ I ▷ Y ≫ (λ_ Y).hom := by
    symm
    calc _ = (λ_ X).inv ≫ (J ▷ X ≫ (D ⊗ L) ◁ k) ≫ I ▷ Y ≫ (λ_ Y).hom := by
          rw [BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc]
          monoidal
      _ = k := by
        rw [← whisker_exchange, Category.assoc, ← comp_whiskerRight_assoc, h]
        simp
  rw [e f, e g, hfg]

omit [SymmetricCategory C] in
/-- A morphism has a section if it has one after the product with such an object `L`. -/
theorem exists_section_of_retract {f : X ⟶ Y} {k : L ⊗ Y ⟶ L ⊗ X} (hk : k ≫ L ◁ f = 𝟙 _) :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  refine ⟨(λ_ Y).inv ≫ J ▷ Y ≫ (α_ D L Y).hom ≫ D ◁ k ≫ (α_ D L X).inv ≫ I ▷ X ≫ (λ_ X).hom, ?_⟩
  calc _ = (λ_ Y).inv ≫ J ▷ Y ≫ (α_ D L Y).hom ≫ D ◁ k ≫ (α_ D L X).inv ≫ (I ▷ X ≫ 𝟙_ C ◁ f) ≫
        (λ_ Y).hom := by simp
    _ = (λ_ Y).inv ≫ J ▷ Y ≫ (α_ D L Y).hom ≫ D ◁ (k ≫ L ◁ f) ≫ (α_ D L Y).inv ≫ I ▷ Y ≫
        (λ_ Y).hom := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [hk, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h]
      simp

/-- Let the unit object be a retract of `D ⊗ L`, and let the symmetry of `L ⊗ L` be `u ⊗ id` for an
endomorphism `u`. If idempotents split, then `L` has an inverse for the tensor product. -/
theorem exists_inverse_of_retract [IsIdempotentComplete C] {u : L ⟶ L}
    (hu : u ▷ L = (β_ L L).hom) : ∃ N : C, Nonempty (L ⊗ N ≅ 𝟙_ C) := by
  have h1 : ((λ_ D).inv ≫ J ▷ D ≫ (α_ D L D).hom ≫ D ◁ ((β_ L D).hom ≫ D ◁ u ≫ I) ≫
      (ρ_ D).hom) ▷ L = I ≫ J := by
    have h2 : (α_ L D L).inv ≫ ((β_ L D).hom ≫ D ◁ u ≫ I) ▷ L ≫ (λ_ L).hom =
        L ◁ I ≫ (ρ_ L).hom := by
      calc _ = (α_ L D L).inv ≫ (β_ L D).hom ▷ L ≫ (α_ D L L).hom ≫ D ◁ (u ▷ L) ≫
            (α_ D L L).inv ≫ I ▷ L ≫ (λ_ L).hom := by monoidal
        _ = (β_ L (D ⊗ L)).hom ≫ I ▷ L ≫ (λ_ L).hom := by
          rw [hu, BraidedCategory.braiding_tensor_right_hom]
          simp only [Category.assoc]
        _ = _ := by
          rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
    calc _ = (λ_ (D ⊗ L)).inv ≫ J ▷ (D ⊗ L) ≫ (α_ D L (D ⊗ L)).hom ≫
          D ◁ ((α_ L D L).inv ≫ ((β_ L D).hom ≫ D ◁ u ≫ I) ▷ L ≫ (λ_ L).hom) := by monoidal
      _ = (λ_ (D ⊗ L)).inv ≫ (J ▷ (D ⊗ L) ≫ (D ⊗ L) ◁ I) ≫ (ρ_ _).hom := by
        rw [h2]
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  generalize (λ_ D).inv ≫ J ▷ D ≫ (α_ D L D).hom ≫ D ◁ ((β_ L D).hom ≫ D ◁ u ≫ I) ≫
      (ρ_ D).hom = p at h1
  have hp : p ≫ p = p := eq_of_whiskerRight_eq_of_retract h (by
    rw [comp_whiskerRight, h1, Category.assoc, reassoc_of% h])
  obtain ⟨N, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split D p hp
  refine ⟨N, ⟨β_ L N ≪≫ ⟨j ▷ L ≫ I, J ≫ q ▷ L, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← reassoc_of% h1, ← comp_whiskerRight, ← comp_whiskerRight, ← hqj,
      Category.assoc, hjq, Category.comp_id, hjq, id_whiskerRight]
  · rw [Category.assoc, ← comp_whiskerRight_assoc, hqj, h1, Category.assoc, h, Category.comp_id, h]

end Unit

section Laws

variable {H L X : C} [HopfObj H] {e : L ⟶ H} {r : H ⟶ X}
  (he : H ◁ e ≫ μ = ε ▷ L ≫ (λ_ L).hom ≫ e)

include he

/-- The antipode turns left cointegrals into right cointegrals. -/
theorem leftCointegral_antipode : (e ≫ 𝒮) ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e ≫ 𝒮 := by
  have h : L ◁ 𝒮 ≫ (e ≫ 𝒮) ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e ≫ 𝒮 := by
    have h1 : 𝒮 ▷ H ≫ H ◁ 𝒮 ≫ μ = (β_ H H).hom ≫ μ ≫ 𝒮 := by
      rw [HopfObj.mul_antipode, ← BraidedCategory.braiding_naturality_assoc,
        SymmetricCategory.symmetry_assoc, tensorHom_def, Category.assoc]
    rw [whisker_exchange_assoc, comp_whiskerRight_assoc, h1,
      BraidedCategory.braiding_naturality_left_assoc, reassoc_of% he,
      ← BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc (β_ L _).hom,
      braiding_leftUnitor]
  symm
  calc _ = L ◁ (Δ ≫ 𝒮 ▷ H ≫ μ) ≫ (e ≫ 𝒮) ▷ H ≫ μ := by
        rw [HopfObj.antipode_left, whiskerLeft_comp_assoc, whisker_exchange_assoc, MonObj.mul_one,
          rightUnitor_naturality]
    _ = L ◁ Δ ≫ (α_ L H H).inv ≫ (L ◁ 𝒮 ≫ (e ≫ 𝒮) ▷ H ≫ μ) ▷ H ≫ μ := by
      rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        whisker_exchange_assoc, MonObj.mul_assoc_flip]
      monoidal
    _ = L ◁ (Δ ≫ ε ▷ H) ⊗≫ (e ≫ 𝒮) ▷ H ≫ μ := by
      rw [h]
      monoidal
    _ = _ := by
      rw [ComonObj.counit_comul]
      monoidal

attribute [local instance] opHopfObj in
/-- `r(x e₁) ⊗ 𝒮(e₂) = r(e) ⊗ x` for a left cointegral `e` and a right integral `r`. -/
theorem leftCointegral_rightIntegral (hr : Δ ≫ r ▷ H = r ≫ (ρ_ X).inv ≫ X ◁ η) :
    H ◁ (e ≫ Δ) ≫ (α_ H H H).inv ≫ (μ ≫ r) ▷ H ≫ X ◁ 𝒮 = (β_ H L).hom ≫ (e ≫ r) ▷ H := by
  have h := comul_leftIntegral_mul (H := op H) (e := r.op) (l := e.op)
    (Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using hr))
    (Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using he))
  have h1 : (𝒮 : op H ⟶ op H) = (𝒮 : H ⟶ H).op := rfl
  simpa [op_mul, op_comul, h1] using congrArg Quiver.Hom.unop h

/-- Let a left cointegral `e` and a right integral `r` of the same type `L` pair to `1`. Then the
symmetry of `L ⊗ L` is `r(𝒮(e)) ⊗ id`. -/
theorem antipode_whiskerRight [IsIso (𝒮 : H ⟶ H)] {r : H ⟶ L}
    (hr : Δ ≫ r ▷ H = r ≫ (ρ_ L).inv ≫ L ◁ η) (h : e ≫ r = 𝟙 L) :
    (e ≫ 𝒮 ≫ r) ▷ L = (β_ L L).hom := by
  have h1 := rightIntegral_leftIntegral (leftCointegral_antipode he) hr
    (comul_inv_antipode_rightIntegral hr)
  simp only [Category.assoc, IsIso.hom_inv_id_assoc] at h1
  have : IsSplitEpi (L ◁ r) := ⟨⟨L ◁ e, by rw [← whiskerLeft_comp, h, whiskerLeft_id]⟩⟩
  rw [← cancel_epi (L ◁ r), BraidedCategory.braiding_naturality_right, ← tensorHom_def', ← h1,
    h, id_whiskerRight, Category.id_comp]

end Laws

section Exists

variable [IsIdempotentComplete C]

/-- If idempotents split, then a Hopf object with a dual has a left cointegral and a right integral
of the same type `L` which pair to `1`, and the unit object is a retract of a multiple of `L`. -/
theorem exists_leftCointegral_rightIntegral (H : C) [HopfObj H] [HasLeftDual H] :
    ∃ (L D : C) (e : L ⟶ H) (r : H ⟶ L) (J : 𝟙_ C ⟶ D ⊗ L) (I : D ⊗ L ⟶ 𝟙_ C),
      H ◁ e ≫ μ = ε ▷ L ≫ (λ_ L).hom ≫ e ∧ Δ ≫ r ▷ H = r ≫ (ρ_ L).inv ≫ L ◁ η ∧
        e ≫ r = 𝟙 L ∧ J ≫ I = 𝟙 _ := by
  obtain ⟨L, e, r, h1, h2⟩ := IsIdempotentComplete.idempotents_split H (projector H (ᘁH))
    (comp_projector H _ (mul_projector H _))
  have he : e ≫ projector H (ᘁH) = e := by rw [← h2, reassoc_of% h1]
  have hr : projector H (ᘁH) ≫ r = r := by rw [← h2, Category.assoc, h1, Category.comp_id]
  refine ⟨L, ᘁH, e, r, η_ (ᘁH) H ≫ (ᘁH) ◁ r, (ᘁH) ◁ (e ≫ 𝒮) ≫ (β_ (ᘁH) H).hom ≫ ε_ (ᘁH) H,
    ?_, ?_, h1, ?_⟩
  · rw [← he, whiskerLeft_comp_assoc, mul_projector, whisker_exchange_assoc,
      leftUnitor_naturality_assoc]
  · rw [← hr, comp_whiskerRight, reassoc_of% comul_projector, whisker_exchange,
      ← rightUnitor_inv_naturality_assoc, Category.assoc]
  · rw [Category.assoc, ← whiskerLeft_comp_assoc, reassoc_of% h2, trace_projector]

/-- The antipode of such a Hopf object has a section. -/
theorem exists_section_antipode (H : C) [HopfObj H] [HasLeftDual H] :
    ∃ s : H ⟶ H, s ≫ 𝒮 = 𝟙 H := by
  obtain ⟨L, D, e, r, J, I, he, hr, h1, h2⟩ := exists_leftCointegral_rightIntegral H
  have h := leftCointegral_rightIntegral he hr
  rw [h1, id_whiskerRight, Category.comp_id] at h
  exact exists_section_of_retract h2 (k := (β_ L H).hom ≫ H ◁ (e ≫ Δ) ≫ (α_ H H H).inv ≫
    (μ ≫ r) ▷ H) (by simp only [Category.assoc, h, SymmetricCategory.symmetry])

/-- The opposite of a left dual is a left dual of the opposite object. -/
@[instance_reducible]
def opLeftDual (H : C) [HasLeftDual H] : HasLeftDual (op H) :=
  letI := BraidedCategory.exactPairing_swap (ᘁH) H
  { leftDual := op (ᘁH)
    exact :=
      { coevaluation' := (ε_ H (ᘁH)).op
        evaluation' := (η_ H (ᘁH)).op
        coevaluation_evaluation' := Quiver.Hom.unop_inj (by simp)
        evaluation_coevaluation' := Quiver.Hom.unop_inj (by simp) } }

attribute [local instance] opHopfObj opLeftDual in
/-- **The antipode of a Hopf object with a dual is invertible**, if idempotents split. -/
theorem isIso_antipode_of_hasLeftDual (H : C) [HopfObj H] [HasLeftDual H] : IsIso (𝒮 : H ⟶ H) := by
  obtain ⟨s, hs⟩ := exists_section_antipode H
  obtain ⟨t, ht⟩ := exists_section_antipode (op H)
  have ht' : 𝒮 ≫ t.unop = 𝟙 H := congrArg Quiver.Hom.unop ht
  have hst : t.unop = s := by
    rw [← Category.comp_id s, ← ht', reassoc_of% hs]
  exact ⟨⟨s, hst ▸ ht', hs⟩⟩

/-- **Existence of integrals.** A Hopf object with a dual has a system of integrals with values in
some invertible object, if idempotents split. -/
theorem exists_typedIntegrals (H : C) [HopfObj H] [HasLeftDual H] :
    ∃ L : C, Nonempty (TypedIntegrals H L) := by
  have := isIso_antipode_of_hasLeftDual H
  obtain ⟨L, D, e, r, J, I, he, hr, h1, h2⟩ := exists_leftCointegral_rightIntegral H
  have hu := antipode_whiskerRight he hr h1
  obtain ⟨N, ⟨i⟩⟩ := exists_inverse_of_retract h2 hu
  have : IsIso ((e ≫ 𝒮 ≫ r) ▷ L) := hu ▸ inferInstance
  have := isIso_of_whiskerRight i (e ≫ 𝒮 ≫ r)
  obtain ⟨P, -⟩ := existsUnique_system i (r := r ≫ inv (e ≫ 𝒮 ≫ r)) (leftCointegral_antipode he) (by
    rw [comp_whiskerRight, reassoc_of% hr, whisker_exchange, ← rightUnitor_inv_naturality_assoc,
      Category.assoc]) (by
    rw [Category.assoc, ← IsIso.hom_inv_id (e ≫ 𝒮 ≫ r), Category.assoc, Category.assoc])
  exact ⟨L, ⟨P⟩⟩

end Exists

section Tensor

variable (H : C) [HopfObj H] [HasLeftDual H]

/-- Kuperberg's tensor `P_R`, the trace over `h` of `h ⊗ x ↦ 𝒮(𝒮(h₁) x) ⊗ h₂`. -/
def integralTensor : H ⟶ H :=
  leftTrace H (ᘁH) (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫
    (𝒮 ▷ H ≫ μ ≫ 𝒮) ▷ H)

/-- The tensor `P_R` is the antipode after the projector onto the left cointegrals. -/
theorem integralTensor_eq : integralTensor H = projector H (ᘁH) ≫ 𝒮 := by
  rw [projector_eq, leftTrace_comp]
  calc _ = leftTrace H (ᘁH) (𝒮 ▷ H ≫ Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫
        (α_ H H H).inv ≫ (𝒮 ▷ H ≫ μ) ▷ H) := by
        rw [leftTrace_whiskerRight, integralTensor]
        simp only [comp_whiskerRight, Category.assoc]
    _ = _ := by
      congr 1
      have e3 : (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv =
          (α_ H H H).hom ≫ (β_ H (H ⊗ H)).hom := by
        rw [BraidedCategory.braiding_tensor_right_hom]
        simp
      calc _ = (𝒮 ≫ Δ[H]) ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫
            (𝒮 ▷ H ≫ μ) ▷ H := by rw [comp_whiskerRight_assoc]
        _ = Δ ▷ H ≫ (β_ H H).hom ▷ H ⊗≫ H ◁ 𝒮[H] ▷ H ⊗≫ (𝒮[H] ▷ (H ⊗ H) ≫ H ◁ (β_ H H).hom) ⊗≫
            (𝒮[H] ▷ H ≫ μ) ▷ H := by
          rw [HopfObj.antipode_comul, tensorHom_def']
          monoidal
        _ = Δ ▷ H ≫ (β_ H H).hom ▷ H ⊗≫ H ◁ (𝒮[H] ▷ H ≫ (β_ H H).hom) ⊗≫
            ((𝒮[H] ≫ 𝒮) ▷ H ≫ μ) ▷ H := by
          rw [← whisker_exchange]
          monoidal
        _ = Δ ▷ H ≫ ((β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv) ≫
            ((H ⊗ H) ◁ 𝒮 ≫ ((𝒮 ≫ 𝒮) ▷ H ≫ μ) ▷ H) := by
          rw [BraidedCategory.braiding_naturality_left]
          monoidal
        _ = _ := by
          rw [e3, whisker_exchange]
          simp only [Category.assoc]
          rw [BraidedCategory.braiding_naturality_right_assoc]

/-- The tensor `P_R` is a right integral. -/
theorem comul_integralTensor :
    Δ ≫ integralTensor H ▷ H = integralTensor H ≫ (ρ_ H).inv ≫ H ◁ η := by
  rw [integralTensor_eq, comp_whiskerRight, reassoc_of% comul_projector, whisker_exchange,
    ← rightUnitor_inv_naturality_assoc, Category.assoc]

/-- The tensor `P_R` is a right cointegral. -/
theorem integralTensor_mul :
    integralTensor H ▷ H ≫ μ = H ◁ ε ≫ (ρ_ H).hom ≫ integralTensor H := by
  rw [integralTensor_eq, leftCointegral_antipode (mul_projector H (ᘁH))]

/-- The trace of the tensor `P_R` is `1`. -/
theorem trace_integralTensor :
    η_ (ᘁH) H ≫ (ᘁH) ◁ integralTensor H ≫ (β_ (ᘁH) H).hom ≫ ε_ (ᘁH) H = 𝟙 _ := by
  rw [integralTensor_eq, trace_projector]

/-- **The tensor `P_R` of a Hopf object with a system of integrals** is the right integral followed
by the right cointegral, up to the automorphism `u` of their type `L` for which the symmetry of
`L ⊗ L` is `u ⊗ id`. -/
theorem integralTensor_eq_comp {L : C} (P : TypedIntegrals H L) {u : L ⟶ L}
    (hu : u ▷ L = (β_ L L).hom) :
    integralTensor H = P.rightIntegral ≫ u ≫ P.rightCointegral := by
  have := isIso_antipode P
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have h1 : projector H (ᘁH) = P.rightIntegral ≫ P.leftCointegral := by
    have h := rightIntegral_unique P (comul_projector H (ᘁH))
    have h2 := comp_projector H (ᘁH) P.leftCointegral_mul
    rw [h, reassoc_of% P.leftCointegral_rightIntegral] at h2
    rw [h, h2]
  have h2 : u = P.leftCointegral ≫ 𝒮 ≫ P.rightIntegral := eq_of_whiskerRight_eq i (hu.trans
    (antipode_whiskerRight P.leftCointegral_mul P.comul_rightIntegral
      P.leftCointegral_rightIntegral).symm)
  rw [integralTensor_eq, h1, Category.assoc,
    rightCointegral_unique P (leftCointegral_antipode P.leftCointegral_mul), h2]
  simp only [Category.assoc]

end Tensor

end Supplements.TypedSystem
