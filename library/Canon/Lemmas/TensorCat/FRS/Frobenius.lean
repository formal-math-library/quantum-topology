/-
The normalised pairing and copairing of a special symmetric Frobenius algebra.
-/
import Canon.Lemmas.TensorCat.FRS.SymmetricPairing

/-!
# The normalised copairing of a special symmetric Frobenius algebra

* `TensorCat.copairingComul b`: the comultiplication `x ↦ b₁ ⊗ b₂ x` of a copairing `b`.
* `TensorCat.SymmetricSeparability θ A`: a symmetric non-degenerate invariant form with a central
  copairing that splits the multiplication.
* `TensorCat.exists_symmetricSeparability`: special symmetric Frobenius algebras have them.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comultiplication of a copairing `b`: `b` on the left, then multiplication of its second
leg with the argument. -/
def copairingComul {A : C} [MonObj A] (b : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ b ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

variable [BraidedCategory C]

/-- A form with a central copairing inverse to it that splits the multiplication, both
invariant under the twist followed by the braiding. -/
structure SymmetricSeparability (θ : 𝟭 C ≅ 𝟭 C) (A : C) [MonObj A] where
  /-- The form. -/
  form : A ⟶ 𝟙_ C
  /-- The copairing. -/
  copairing : 𝟙_ C ⟶ A ⊗ A
  zigzag_left : copairing ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ form) = (λ_ A).hom ≫ (ρ_ A).inv
  zigzag_right : (ρ_ A).inv ≫ A ◁ copairing ≫ (α_ A A A).inv ≫ (μ[A] ≫ form) ▷ A ≫ (λ_ A).hom = 𝟙 A
  central : copairingComul copairing = (ρ_ A).inv ≫ A ◁ copairing ≫ (α_ A A A).inv ≫ μ[A] ▷ A
  copairing_mul : copairing ≫ μ[A] = η[A]
  symm_form : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ form = μ[A] ≫ form
  symm_copairing : copairing ≫ (β_ A A).hom ≫ A ◁ θ.hom.app A = copairing
  symm_copairing' : copairing ≫ (β_ A A).hom ≫ θ.hom.app A ▷ A = copairing

variable {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C] [RightRigidCategory C]

/-- A special symmetric Frobenius algebra in a ribbon category has a symmetric form with a
central copairing that splits the multiplication: the counit and `η ≫ Δ`, rescaled. -/
theorem exists_symmetricSeparability {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (A : C) [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius k θ A) : Nonempty (SymmetricSeparability θ A) := by
  obtain ⟨d, hd0, hd⟩ := hA.comul_mul
  have hΔ : (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = Δ[A] := by
    rw [comp_whiskerRight_assoc, ← FrobeniusObj.mul_comul, ← Category.assoc (η[A] ▷ A),
      MonObj.one_mul, Iso.inv_hom_id_assoc]
  have hΔ' : (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = Δ[A] := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, ← FrobeniusObj.mul_comul',
      ← Category.assoc (A ◁ η[A]), MonObj.mul_one, Iso.inv_hom_id_assoc]
  have hcr : Δ[A] ≫ A ◁ ε[A] = (ρ_ A).inv := ComonObj.comul_counit A
  have hcl : Δ[A] ≫ ε[A] ▷ A = (λ_ A).inv := ComonObj.counit_comul A
  have hmul : (d⁻¹ • (η[A] ≫ Δ[A])) ≫ μ[A] = η[A] := by
    rw [Linear.smul_comp, Category.assoc, hd, Linear.comp_smul, Category.comp_id, smul_smul,
      inv_mul_cancel₀ hd0, one_smul]
  have hsymm : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ (d • ε[A]) = μ[A] ≫ (d • ε[A]) := by
    simp only [Linear.comp_smul]
    exact congrArg (d • ·)
      (app_whiskerRight_comp_braiding_comp_of_symmetric hθ A ε[A] hA.symmetric)
  have hleft : (d⁻¹ • (η[A] ≫ Δ[A])) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ (d • ε[A])) =
      (λ_ A).hom ≫ (ρ_ A).inv := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, smul_smul, mul_inv_cancel₀ hd0, one_smul]
    calc _ = (λ_ A).hom ≫ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫
          A ◁ ε[A] := by simp
      _ = _ := by rw [hΔ, hcr]
  have hright : (ρ_ A).inv ≫ A ◁ (d⁻¹ • (η[A] ≫ Δ[A])) ≫ (α_ A A A).inv ≫
      (μ[A] ≫ (d • ε[A])) ▷ A ≫ (λ_ A).hom = 𝟙 A := by
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, smul_smul, mul_inv_cancel₀ hd0, one_smul]
    rw [comp_whiskerRight_assoc, reassoc_of% hΔ', reassoc_of% hcl, Iso.inv_hom_id]
  obtain ⟨h1, h2⟩ := hθ.copairing_braiding_twist hsymm hleft hright
  refine ⟨⟨d • ε[A], d⁻¹ • (η[A] ≫ Δ[A]), hleft, hright, ?_, hmul, hsymm, h1, h2⟩⟩
  simp only [copairingComul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]
  rw [hΔ, hΔ']

end TensorCat
