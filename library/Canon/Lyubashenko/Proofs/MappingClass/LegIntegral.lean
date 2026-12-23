import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.Lyubashenko.Proofs.MappingClass.LegAlgebra

/-!
# The integral of a quotient of the coend

A quotient of the coend of `X ⊗ X∨` on which the pairing is non-degenerate has one two-sided
integral up to a scalar: with the twist `N` the form `t = e ∘ N⁻¹` has `t(x y) = ω(N⁻¹ x, N⁻¹ y)`,
and the integral is the element `Λ` with `t(x Λ) = e(x)`.

## Main results

* `TensorCat.IsLegFamily.mul_comp_insert`: multiplication by an element passes through products.
* `TensorCat.IsLegFamily.exists_integral`: the integral exists and is unique up to a scalar.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory BraidedCategory Lyubashenko

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F} {e : F ⟶ 𝟙_ C}

/-- Multiplication by an element passes through products. -/
theorem IsLegFamily.mul_comp_insert (hi : IsLegFamily i) (hm : IsLegMul i m) (v : 𝟙_ C ⟶ F) :
    m ≫ MappingClass.insert m v = MappingClass.insert m v ▷ F ≫ m :=
  hi.left_hom_ext fun X => by
    have h := MappingClass.insertMap_comp_insert hi hm v X
    simp only [MappingClass.insertMap, Category.assoc] at h
    rw [← comp_whiskerRight_assoc (X ◁ _), braiding_inv_naturality_right, comp_whiskerRight_assoc,
      cancel_epi, associator_naturality_left_assoc, cancel_epi] at h
    rw [h, whisker_exchange_assoc]

end Braided

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C}
  {m : F ⊗ F ⟶ F} {e : F ⟶ 𝟙_ C} {N : F ≅ F}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A morphism into a quotient of the coend is determined by the form `e ∘ N⁻¹` of its products. -/
theorem IsLegFamily.hom_ext_of_inv_twist (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing w) (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ X : C, i X ≫ N.inv = θ.inv.app X ▷ (ᘁX : C) ≫ i X) {Z : C} {a b : Z ⟶ F}
    (h : a ▷ F ≫ m ≫ N.inv ≫ e = b ▷ F ≫ m ≫ N.inv ≫ e) : a = b := by
  rw [hi.mul_comp_inv_twist hθ hw hm he hN, MonoidalCategory.tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, cancel_epi] at h
  exact (cancel_mono N.inv).1 (hnd.hom_ext h)

/-- The two-sided integral of a quotient of the coend with non-degenerate pairing exists and is
unique up to a scalar. -/
theorem IsLegFamily.exists_integral (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing w) (hm : IsLegMul i m) (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ X : C, i X ≫ N.hom = θ.hom.app X ▷ (ᘁX : C) ≫ i X) :
    (∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ IsTwoSidedIntegral m e Λ) ∧
      ∀ Λ Λ' : 𝟙_ C ⟶ F, Λ ≠ 0 → IsTwoSidedIntegral m e Λ → IsTwoSidedIntegral m e Λ' →
        ∃ c : k, Λ' = c • Λ := by
  have hN' (X : C) : i X ≫ N.inv = θ.inv.app X ▷ (ᘁX : C) ≫ i X := by
    rw [Iso.comp_inv_eq, Category.assoc, hN, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
    simp
  constructor
  · obtain ⟨Λ₀, hΛ₀⟩ := hnd.exists_element (N.hom ≫ e)
    obtain ⟨Λ, rfl⟩ : ∃ Λ, Λ₀ = Λ ≫ N.inv := ⟨Λ₀ ≫ N.hom, by simp⟩
    have h2 : (λ_ F).inv ≫ Λ ▷ F ≫ m ≫ N.inv ≫ e = e := by
      rw [hi.mul_comp_inv_twist hθ hw hm he hN', MonoidalCategory.tensorHom_def, Category.assoc,
        ← comp_whiskerRight_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
        hΛ₀, Iso.inv_hom_id_assoc]
    have hl := MappingClass.insert_eq_left hi hm Λ
    have h3 : MappingClass.insert m Λ = e ≫ Λ :=
      hi.hom_ext_of_inv_twist hθ hw hnd hm he hN' <| by
        rw [← Category.assoc (_ ▷ F), ← hi.mul_comp_insert hm, Category.assoc, hl]
        simp only [Category.assoc]
        rw [h2, hi.mul_comp_counit hm he, comp_whiskerRight_assoc, (Iso.inv_comp_eq _).1 h2,
          MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    refine ⟨Λ, fun h0 => ?_, hl.symm.trans h3, h3⟩
    have he0 : e = 0 := by
      rw [← h2, h0]
      simp
    let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
    have h4 := ExactPairing.coevaluation_evaluation (ᘁ(𝟙_ C) : C) (𝟙_ C)
    rw [← he, he0, comp_zero, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at h4
    have h5 : 𝟙 (𝟙_ C) = 0 := by
      rw [← cancel_epi (ρ_ (𝟙_ C)).hom, ← cancel_mono (λ_ (𝟙_ C)).inv]
      simpa using h4.symm
    exact one_ne_zero (h1.1 ((map_one (algebraMap k (End (𝟙_ C)))).trans
      (h5.trans (map_zero (algebraMap k (End (𝟙_ C)))).symm)))
  · intro Λ Λ' h0 hΛ hΛ'
    obtain ⟨a, ha⟩ := h1.2 (Λ ≫ N.inv ≫ e)
    obtain ⟨b, hb⟩ := h1.2 (Λ' ≫ N.inv ≫ e)
    rw [Algebra.algebraMap_eq_smul_one] at ha hb
    have ha0 : a ≠ 0 := fun h =>
      hi.integral_comp_inv_twist_ne_zero hθ hw hnd hm he hN' hΛ.2 h0 <| by rw [← ha, h, zero_smul]
    refine ⟨b / a, by_contra fun h => ?_⟩
    refine hi.integral_comp_inv_twist_ne_zero hθ hw hnd hm he hN' (Λ := Λ' - (b / a) • Λ) ?_
      (sub_ne_zero.2 h) ?_
    · have h2 : F ◁ (Λ' - (b / a) • Λ) = F ◁ Λ' - (b / a) • F ◁ Λ := by
        rw [← MonoidalLinear.whiskerLeft_smul]
        exact (tensorLeft F).map_sub
      rw [h2, Preadditive.sub_comp, Preadditive.comp_sub, hΛ'.2, Linear.smul_comp,
        Linear.comp_smul, hΛ.2, Preadditive.comp_sub, Linear.comp_smul]
    · rw [Preadditive.sub_comp, Linear.smul_comp, ← ha, ← hb, smul_smul, div_mul_cancel₀ _ ha0,
        sub_self]

end TensorCat
