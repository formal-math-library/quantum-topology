/-
Rigid algebras from the bare condition on the pairing.
-/
import Canon.Lemmas.Ostrik.RigidAlgebra.Separable
import Canon.Lemmas.TensorCat.NondegeneratePairing

/-!
# Rigid algebras from non-degenerate pairings

In a fusion category a connected commutative algebra with a non-zero `ε : A ⟶ 𝟙` whose pairing
`μ ≫ ε` is non-degenerate has a left inverse of the unit with the same property
(`TensorCat.isRigidAlgebra_iff_exists_pairing`), because every morphism `A ⟶ 𝟙` is a multiple of
`ε`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A]

/-- In a fusion category in which the non-zero objects have non-zero dimension, an algebra is
rigid exactly when it is commutative and connected and, for some non-zero `ε : A ⟶ 𝟙`, the
pairing `μ ≫ ε` is non-degenerate. -/
theorem isRigidAlgebra_iff_exists_pairing (hθ : IsRibbon θ)
    (hdim : ∀ X : C, ¬IsZero X → ribbonScalarDim k θ X ≠ 0) :
    IsRigidAlgebra k θ A ↔ IsCommMonObj A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1 ∧
      ∃ ε : A ⟶ 𝟙_ C, ε ≠ 0 ∧ TensorCat.IsNondegeneratePairing (μ[A] ≫ ε) := by
  have h0 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
  constructor
  · rintro ⟨-, hc, h1, ⟨ε, P, hε, hP⟩, -⟩
    refine ⟨hc, h1, ε, fun h => h0 ?_, (isNondegeneratePairing_iff_exists_exactPairing _).2 ⟨P, hP⟩⟩
    rw [← hε, h, comp_zero]
  · rintro ⟨hc, h1, ε, -, hnd⟩
    obtain ⟨P, hP⟩ := (isNondegeneratePairing_iff_exists_exactPairing _).1 hnd
    let κ : 𝟙_ C ⟶ A ⊗ A := P.coevaluation'
    have h₁ : A ◁ κ ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
      rw [← hP]; exact P.coevaluation_evaluation'
    have h₂ : κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε) = (λ_ A).hom ≫ (ρ_ A).inv := by
      rw [← hP]; exact P.evaluation_coevaluation'
    have hη : η[A] ≠ 0 := fun h => by
      have hA : 𝟙 A = 0 := by
        rw [← Iso.inv_hom_id (λ_ A), ← MonObj.one_mul A, h, MonoidalPreadditive.zero_whiskerRight,
          zero_comp, comp_zero]
      have : Subsingleton (𝟙_ C ⟶ A) :=
        ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, hA, comp_zero, comp_zero]⟩
      rw [Module.finrank_zero_of_subsingleton] at h1
      exact zero_ne_one h1
    -- the unit has a left inverse
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k η[A]
    obtain ⟨c, hcg⟩ := exists_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (η[A] ≫ g)
    have hge : η[A] ≫ g = 𝟙 (𝟙_ C) := by
      have hc1 : c • η[A] = (1 : k) • η[A] := by
        rw [one_smul]
        conv_rhs => rw [← hg, ← Category.assoc, ← hcg, Linear.smul_comp, Category.id_comp]
      rw [← hcg, smul_left_injective k hη hc1, one_smul]
    -- it is a multiple of `ε`
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hη).1 h1 (κ ≫ g ▷ A ≫ (λ_ A).hom)
    have hga : g = a • ε :=
      calc g = (λ_ A).inv ≫ ((λ_ A).hom ≫ (ρ_ A).inv) ≫ (ρ_ A).hom ≫ g := by simp
        _ = (λ_ A).inv ≫ (κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε)) ≫ (ρ_ A).hom ≫ g := by
            rw [h₂]
        _ = 𝟙 _ ⊗≫ κ ▷ A ⊗≫ (A ◁ (μ[A] ≫ ε) ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
        _ = (λ_ A).inv ≫ (κ ≫ g ▷ A ≫ (λ_ A).hom) ▷ A ≫ μ[A] ≫ ε := by
            rw [whisker_exchange]; monoidal
        _ = a • ε := by
            rw [← ha, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
              MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hga, zero_smul, comp_zero] at hge
      exact h0 hge.symm
    have hP' : μ[A] ≫ g = a • (μ[A] ≫ ε) := by rw [hga, Linear.comp_smul]
    refine ⟨hθ, hc, h1, ⟨g, ⟨a⁻¹ • κ, μ[A] ≫ g, ?_, ?_⟩, hge, rfl⟩, hdim A fun hA => hη ?_⟩
    · rw [hP', MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul,
        mul_inv_cancel₀ ha0, one_smul]
      exact h₁
    · rw [hP', MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul,
        mul_inv_cancel₀ ha0, one_smul]
      exact h₂
    · exact hA.eq_of_tgt _ _

end TensorCat
