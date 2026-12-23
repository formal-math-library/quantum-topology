import Canon.Other.Proofs.Lemmas.Category.Fusion.Embedding
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.OddPart
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible

/-!
# Natural linear families on the odd objects are scalars

A natural family of morphisms `Y ⊗ a ⟶ Y` on the odd objects, linear over the even objects, is
given by one morphism `a ⟶ 𝟙`: naturality at a monodromy makes a simple even object with such a
family transparent, and it is not the fermion, as that moves the odd object. Hence a natural
linear family of endomorphisms of `Y ⊗ a` is given by one endomorphism of `a`.

## Main results

* `Canon.OddAmbient.exists_eq_whiskerLeft_unit`
* `Canon.OddAmbient.exists_eq_whiskerLeft`
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]

namespace OddAmbient

variable (A : OddAmbient B)

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [IsFusionCategory ℂ B] in
/-- Naturality of a linear family at the monodromy of an even object with the odd object. -/
private theorem whiskerLeft_braiding_sub_comp_eq_zero {a : A.carrier}
    (η : ∀ Y : A.carrier, Y ⊗ a ⟶ Y)
    (hnat : ∀ {Y Y' : A.carrier} (f : Y ⟶ Y'), A.IsOdd Y → A.IsOdd Y' →
      f ▷ a ≫ η Y' = η Y ≫ f)
    (hlin : ∀ {Z Y : A.carrier}, A.even.prop Z → A.IsOdd Y →
      η (Z ⊗ Y) = (α_ Z Y a).hom ≫ Z ◁ η Y)
    {b Y : A.carrier} (hb : A.even.prop b) (hY : A.IsOdd Y) :
    Y ◁ ((β_ b a).hom - (β_ a b).inv) ≫ (α_ Y a b).inv ≫ η Y ▷ b = 0 := by
  have hn := hnat ((β_ b Y).hom ≫ (β_ Y b).hom) (hY.tensor_left hb) (hY.tensor_left hb)
  rw [hlin hb hY] at hn
  have h1 : b ◁ η Y ≫ (β_ Y b).inv = (β_ (Y ⊗ a) b).inv ≫ η Y ▷ b :=
    BraidedCategory.braiding_inv_naturality_right b (η Y)
  have h2 : b ◁ η Y ≫ (β_ b Y).hom = (β_ b (Y ⊗ a)).hom ≫ η Y ▷ b :=
    BraidedCategory.braiding_naturality_right b (η Y)
  have h := congrArg (· ≫ (β_ Y b).inv) hn
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  rw [h1, h2, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_inv] at h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc] at h
  rw [cancel_epi, cancel_epi] at h
  rw [show Y ◁ ((β_ b a).hom - (β_ a b).inv) = Y ◁ (β_ b a).hom - Y ◁ (β_ a b).inv from
      (tensorLeft Y).map_sub, Preadditive.sub_comp, sub_eq_zero]
  exact h.symm

/-- An even simple object with a non-zero natural linear family on the odd objects is the unit. -/
theorem nonempty_iso_unit_of_natural {a : A.carrier} [Simple a] (ha : A.even.prop a)
    (η : ∀ Y : A.carrier, Y ⊗ a ⟶ Y)
    (hnat : ∀ {Y Y' : A.carrier} (f : Y ⟶ Y'), A.IsOdd Y → A.IsOdd Y' →
      f ▷ a ≫ η Y' = η Y ≫ f)
    (hlin : ∀ {Z Y : A.carrier}, A.even.prop Z → A.IsOdd Y →
      η (Z ⊗ Y) = (α_ Z Y a).hom ≫ Z ◁ η Y)
    (hne : η A.odd ≠ 0) : Nonempty (a ≅ 𝟙_ A.carrier) := by
  set X := A.odd
  let ζ := tensorLeftHomEquiv a (ᘁX) X X (η X)
  have hζ : ζ ≠ 0 := fun e => hne <| by
    have e' := congrArg (tensorLeftHomEquiv a (ᘁX) X X).symm e
    rw [Equiv.symm_apply_apply] at e'
    rw [e']
    simp [tensorLeftHomEquiv]
  have hcen : ∀ b, A.even.prop b → Centralizes a b := fun b hb => by
    have h := whiskerLeft_braiding_sub_comp_eq_zero A η hnat hlin hb A.isOdd_odd
    have h' : ((β_ b a).hom - (β_ a b).inv) ≫ ζ ▷ b = 0 := by
      rw [← cancel_mono (α_ (ᘁX) X b).hom, Category.assoc, zero_comp,
        ← (tensorLeftHomEquiv (b ⊗ a) (ᘁX) X (X ⊗ b)).symm.injective.eq_iff]
      have e := tensorLeftHomEquiv_tensor (Y := ᘁX) (Y' := X) ζ (𝟙 b)
      rw [tensorHom_id, tensorHom_id, Equiv.symm_apply_apply] at e
      rw [tensorLeftHomEquiv_symm_naturality, e, h]
      simp [tensorLeftHomEquiv]
    have := mono_of_nonzero_from_simple hζ
    obtain ⟨r, hr⟩ := exists_retract_of_mono ζ
    have hr' : ζ ▷ b ≫ r.r ▷ b = 𝟙 _ := by
      rw [← comp_whiskerRight, ← hr, r.retract, id_whiskerRight]
    have h'' := congrArg (· ≫ r.r ▷ b) h'
    simp only [Category.assoc, hr', Category.comp_id, zero_comp, sub_eq_zero] at h''
    rw [Centralizes, h'', Iso.hom_inv_id]
  obtain ⟨a₀, ⟨e⟩⟩ := ha
  have hsc : HasScalarEnd_o ℂ a₀ := by
    have := Simple.of_iso e
    refine ⟨fun z w hzw => (HasScalarEnd_o.bijective_smul_id (k := ℂ) (X := A.incl.obj a₀)).1 ?_,
      fun g => ⟨endScalar ℂ (A.incl.map g), A.incl.map_injective ?_⟩⟩
    · simpa [A.incl.map_smul] using congrArg A.incl.map hzw
    · simp [A.incl.map_smul, endScalar_smul_id]
  have : Simple a₀ := simple_of_hasScalarEnd (k := ℂ) a₀
  have htr : muegerCentre B a₀ := muegerCentre_iff.2 fun c => by
    refine A.incl.map_injective ?_
    have hc : Centralizes (A.incl.obj a₀) (A.incl.obj c) :=
      Centralizes.of_iso_left e.symm (hcen _ (A.even_prop_obj c))
    rw [← cancel_epi (Functor.LaxMonoidal.μ A.incl a₀ c)]
    simp only [Functor.map_comp, Functor.map_braiding, Category.assoc]
    simp [reassoc_of% (show (β_ (A.incl.obj a₀) (A.incl.obj c)).hom ≫
        (β_ (A.incl.obj c) (A.incl.obj a₀)).hom = 𝟙 _ from hc)]
  rcases A.eq_or_of_muegerCentre a₀ ‹Simple a₀› htr with h1 | h1
  on_goal 1 => obtain ⟨i⟩ := h1
  on_goal 2 => obtain ⟨i⟩ := h1
  · exact ⟨e.symm ≪≫ A.incl.mapIso i ≪≫ (Functor.Monoidal.εIso A.incl).symm⟩
  · exfalso
    let j : a ≅ A.incl.obj A.fermion := e.symm ≪≫ A.incl.mapIso i
    let f' : A.odd ⊗ A.incl.obj A.fermion ⟶ A.odd := A.odd ◁ j.inv ≫ η A.odd
    have hf' : f' ≠ 0 := fun e' => hne <| by
      rw [← cancel_epi (A.odd ◁ j.inv), comp_zero]
      exact e'
    have hinv : IsInvertibleObject (A.incl.obj A.fermion) := by
      obtain ⟨q⟩ := A.isFermion_fermion.tensor_self
      have q' : A.incl.obj A.fermion ⊗ A.incl.obj A.fermion ≅ 𝟙_ A.carrier :=
        Functor.Monoidal.μIso A.incl _ _ ≪≫ A.incl.mapIso q ≪≫
          (Functor.Monoidal.εIso A.incl).symm
      exact ⟨_, ⟨q'⟩, ⟨q'⟩⟩
    have := hinv.simple_tensor_right A.odd
    have := isIso_of_hom_simple hf'
    exact A.not_iso_odd ⟨asIso f'⟩

/-- A natural linear family `Y ⊗ a ⟶ Y` on the odd objects is given by a morphism `a ⟶ 𝟙`. -/
theorem exists_eq_whiskerLeft_unit {a : A.carrier} (ha : A.even.prop a)
    (η : ∀ Y : A.carrier, Y ⊗ a ⟶ Y)
    (hnat : ∀ {Y Y' : A.carrier} (f : Y ⟶ Y'), A.IsOdd Y → A.IsOdd Y' →
      f ▷ a ≫ η Y' = η Y ≫ f)
    (hlin : ∀ {Z Y : A.carrier}, A.even.prop Z → A.IsOdd Y →
      η (Z ⊗ Y) = (α_ Z Y a).hom ≫ Z ◁ η Y) :
    ∃ h : a ⟶ 𝟙_ A.carrier, ∀ Y, A.IsOdd Y → η Y = Y ◁ h ≫ (ρ_ Y).hom := by
  obtain ⟨n, s, p, i, hs, hip, htot⟩ := (IsSemisimpleCategory.isSemisimpleObject a).exists_total
  have hval : ∀ k, ∃ h : s k ⟶ 𝟙_ A.carrier,
      A.odd ◁ i k ≫ η A.odd = A.odd ◁ h ≫ (ρ_ A.odd).hom := fun k => by
    by_cases h0 : A.odd ◁ i k ≫ η A.odd = 0
    · exact ⟨0, by simp [h0]⟩
    have := hs k
    obtain ⟨e⟩ := A.nonempty_iso_unit_of_natural (a := s k)
      (A.incl.essImage.prop_of_retract ⟨i k, p k, hip k⟩ ha) (fun Y => Y ◁ i k ≫ η Y)
      (fun f h h' => by rw [← whisker_exchange_assoc, hnat f h h', Category.assoc])
      (fun {Z Y} hZ hY => by simp [hlin hZ hY]) h0
    let g : A.odd ⟶ A.odd := (ρ_ A.odd).inv ≫ A.odd ◁ e.inv ≫ A.odd ◁ i k ≫ η A.odd
    refine ⟨endScalar ℂ g • e.hom, ?_⟩
    calc A.odd ◁ i k ≫ η A.odd = (A.odd ◁ e.hom ≫ (ρ_ A.odd).hom) ≫ g := by
          simp [g]
      _ = _ := by
          obtain ⟨z, hz⟩ : ∃ z, z = endScalar ℂ g := ⟨_, rfl⟩
          have hg : g = z • 𝟙 A.odd := by rw [hz, endScalar_smul_id]
          rw [← hz, hg]
          simp [MonoidalLinear.whiskerLeft_smul]
  choose h hh using hval
  refine ⟨∑ k, p k ≫ h k, fun Y hY => ?_⟩
  have hodd : η A.odd = A.odd ◁ (∑ k, p k ≫ h k) ≫ (ρ_ A.odd).hom := by
    conv_lhs => rw [← Category.id_comp (η A.odd), ← whiskerLeft_id, ← htot]
    simp [whiskerLeft_sum, Preadditive.sum_comp, hh]
  generalize ∑ k, p k ≫ h k = t at hodd ⊢
  have hsimple : ∀ S : A.carrier, Simple S → A.IsOdd S → η S = S ◁ t ≫ (ρ_ S).hom :=
    fun S _ hS => by
    obtain ⟨b, ⟨q⟩⟩ := A.exists_retract_of_isOdd hS
    have hT : A.IsOdd (A.incl.obj b ⊗ A.odd) := A.isOdd_odd.tensor_left (A.even_prop_obj b)
    have e := hnat q.r hT hS
    rw [hlin (A.even_prop_obj b) A.isOdd_odd, hodd] at e
    calc η S = q.i ▷ a ≫ q.r ▷ a ≫ η S := by
          rw [← comp_whiskerRight_assoc, q.retract, id_whiskerRight, Category.id_comp]
      _ = _ := by
          rw [e]
          have e1 : (α_ (A.incl.obj b) A.odd a).hom ≫
              A.incl.obj b ◁ (A.odd ◁ t ≫ (ρ_ A.odd).hom) =
              (A.incl.obj b ⊗ A.odd) ◁ t ≫ (ρ_ (A.incl.obj b ⊗ A.odd)).hom := by simp
          rw [e1, Category.assoc, ← rightUnitor_naturality, ← whisker_exchange_assoc,
            ← comp_whiskerRight_assoc, q.retract, id_whiskerRight, Category.id_comp]
  obtain ⟨m, S, u, v, hS, hvu, hsum⟩ := (IsSemisimpleCategory.isSemisimpleObject Y).exists_total
  conv_lhs => rw [← Category.id_comp (η Y), ← id_whiskerRight, ← hsum]
  conv_rhs => rw [← Category.id_comp (Y ◁ t ≫ _), ← id_whiskerRight, ← hsum]
  simp only [sum_whiskerRight, comp_whiskerRight, Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  have hSk : A.IsOdd (S k) := hY.of_retract ⟨v k, u k, hvu k⟩
  rw [hnat (v k) hSk hY, hsimple _ (hS k) hSk, Category.assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality]

/-- A natural linear family of endomorphisms of `Y ⊗ a` on the odd objects is given by one
endomorphism of `a`. -/
theorem exists_eq_whiskerLeft {a : A.carrier} (ha : A.even.prop a)
    (φ : ∀ Y : A.carrier, Y ⊗ a ⟶ Y ⊗ a)
    (hnat : ∀ {Y Y' : A.carrier} (f : Y ⟶ Y'), A.IsOdd Y → A.IsOdd Y' →
      f ▷ a ≫ φ Y' = φ Y ≫ f ▷ a)
    (hlin : ∀ {Z Y : A.carrier}, A.even.prop Z → A.IsOdd Y →
      φ (Z ⊗ Y) ≫ (α_ Z Y a).hom = (α_ Z Y a).hom ≫ Z ◁ φ Y) :
    ∃ ξ : a ⟶ a, ∀ Y, A.IsOdd Y → φ Y = Y ◁ ξ := by
  obtain ⟨h, hh⟩ := A.exists_eq_whiskerLeft_unit
    (A.even.prop_tensor _ _ ha (A.even.prop_leftDual _ ha))
    (fun Y => (α_ Y a (ᘁa)).inv ≫ (tensorRightHomEquiv (Y ⊗ a) (ᘁa) a Y).symm (φ Y))
    (fun {Y Y'} f hY hY' => by
      simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
      rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hnat f hY hY',
        comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
      simp)
    (fun {Z Y} hZ hY => by
      have e : φ (Z ⊗ Y) = (α_ Z Y a).hom ≫ Z ◁ φ Y ≫ (α_ Z Y a).inv := by
        rw [← cancel_mono (α_ Z Y a).hom, hlin hZ hY]; simp
      simp [tensorRightHomEquiv, e])
  refine ⟨(ρ_ a).inv ≫ a ◁ η_ (ᘁa) a ≫ (α_ a (ᘁa) a).inv ≫ h ▷ a ≫ (λ_ a).hom, fun Y hY => ?_⟩
  have e : (tensorRightHomEquiv (Y ⊗ a) (ᘁa) a Y).symm (φ Y) =
      (α_ Y a (ᘁa)).hom ≫ Y ◁ h ≫ (ρ_ Y).hom := by
    rw [← hh Y hY, Iso.hom_inv_id_assoc]
  rw [← (tensorRightHomEquiv (Y ⊗ a) (ᘁa) a Y).apply_symm_apply (φ Y), e]
  simp [tensorRightHomEquiv]

end OddAmbient

end Canon

end
