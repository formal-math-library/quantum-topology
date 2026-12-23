import Canon.Lemmas.TensorCat.CyclicAlgebra
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The square-zero extension of the unit object is not separable

An algebra `A` with an augmentation `ε : A ⟶ 𝟙`, a morphism `x : X ⟶ A` killed by `ε` and a
morphism `δ : A ⟶ X` which reads off the coefficient of `x` in a product with `x` on the left is
not separable, unless `X` is zero: a section of the multiplication that is a morphism of
bimodules sends `x` to an element whose `δ ⊗ ε` component would be both `x` and `0`.

The cyclic algebra `𝟙 ⊕ z` of the zero morphism `z ⊗ z ⟶ 𝟙`, the square-zero extension of the
unit object by `z`, is an example.

## Main results

* `TensorCat.not_isSeparableAlgebra_of_augmentation`: the criterion.
* `TensorCat.CyclicAlgebra.not_isSeparableAlgebra_zero`: the square-zero extension.
* `TensorCat.CyclicAlgebra.finrank_hom_unit_obj_one`: `𝟙 ⊕ z` is connected when the unit object
  has only scalar endomorphisms and no non-zero morphism to `z`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidRep FrobeniusSchur

universe w v u

namespace TensorCat

section Criterion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- An augmented algebra with a non-zero morphism `x` into the augmentation ideal and a linear
form `δ` on it with `δ (x a) = x ε(a)` is not separable. -/
theorem not_isSeparableAlgebra_of_augmentation {A X : C} [MonObj A] (ε : A ⟶ 𝟙_ C)
    (δ : A ⟶ X) (x : X ⟶ A) (hη : η[A] ≫ ε = 𝟙 (𝟙_ C))
    (hμ : μ[A] ≫ ε = (ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom) (hx : x ≫ ε = 0)
    (hδ : x ▷ A ≫ μ[A] ≫ δ = X ◁ ε ≫ (ρ_ X).hom) (hX : 𝟙 X ≠ 0) :
    ¬ IsSeparableAlgebra A := by
  rintro ⟨s, hs, hl, hr⟩
  apply hX
  -- the unit is sent to an element of augmentation `1`
  have hσ : η[A] ≫ s ≫ (ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
    rw [← hμ, reassoc_of% hs, hη]
  let R : A ⊗ A ⟶ X := (δ ⊗ₘ ε) ≫ (ρ_ X).hom
  -- `x` times the image of the unit
  have h1 : x ≫ s ≫ R = 𝟙 X := by
    have e : (ρ_ X).hom ≫ x ≫ s =
        X ◁ (η[A] ≫ s) ≫ (α_ X A A).inv ≫ (x ▷ A ≫ μ[A]) ▷ A := by
      calc (ρ_ X).hom ≫ x ≫ s = x ▷ 𝟙_ C ≫ (A ◁ η[A] ≫ μ[A]) ≫ s := by
            rw [MonObj.mul_one, rightUnitor_naturality_assoc]
        _ = x ▷ 𝟙_ C ≫ A ◁ η[A] ≫ A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
            rw [hl, Category.assoc]
        _ = X ◁ (η[A] ≫ s) ≫ x ▷ (A ⊗ A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
            rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp]
            simp only [← whisker_exchange_assoc, Category.assoc]
        _ = X ◁ (η[A] ≫ s) ≫ (α_ X A A).inv ≫ (x ▷ A ≫ μ[A]) ▷ A := by
            rw [associator_inv_naturality_left_assoc, comp_whiskerRight]
    rw [← cancel_epi (ρ_ X).hom, Category.comp_id]
    calc (ρ_ X).hom ≫ x ≫ s ≫ R
        = X ◁ (η[A] ≫ s) ≫ (α_ X A A).inv ≫ ((x ▷ A ≫ μ[A] ≫ δ) ⊗ₘ ε) ≫ (ρ_ X).hom := by
          rw [← Category.assoc x, ← Category.assoc (ρ_ X).hom, e]
          simp only [R, tensorHom_def, comp_whiskerRight, Category.assoc]
      _ = X ◁ (η[A] ≫ s ≫ (ε ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom) ≫ (ρ_ X).hom := by
          rw [hδ]
          simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
            comp_whiskerRight]
          monoidal
      _ = (ρ_ X).hom := by rw [hσ, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  -- the image of the unit times `x`
  have h2 : x ≫ s ≫ R = 0 := by
    have e : (λ_ X).hom ≫ x ≫ s =
        (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ (A ◁ x ≫ μ[A]) := by
      calc (λ_ X).hom ≫ x ≫ s = 𝟙_ C ◁ x ≫ (η[A] ▷ A ≫ μ[A]) ≫ s := by
            rw [MonObj.one_mul, leftUnitor_naturality_assoc]
        _ = 𝟙_ C ◁ x ≫ η[A] ▷ A ≫ s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
            rw [hr, Category.assoc]
        _ = (η[A] ≫ s) ▷ X ≫ (A ⊗ A) ◁ x ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
            rw [whisker_exchange_assoc, comp_whiskerRight]
            simp only [whisker_exchange_assoc, Category.assoc]
        _ = (η[A] ≫ s) ▷ X ≫ (α_ A A X).hom ≫ A ◁ (A ◁ x ≫ μ[A]) := by
            rw [associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
    have h0 : (A ◁ x ≫ μ[A]) ≫ ε = 0 := by
      rw [Category.assoc, hμ, tensorHom_def', ← Category.assoc, ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, hx]
      simp
    rw [← cancel_epi (λ_ X).hom, comp_zero, ← Category.assoc x, ← Category.assoc (λ_ X).hom, e]
    simp only [R, tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [Category.assoc] at h0
    simp [h0]
  rw [← h1, h2]

end Criterion

namespace CyclicAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] (z : C)

omit [HasFiniteBiproducts C] in
/-- The zero morphism `z ⊗ z ⟶ 𝟙` is central. -/
theorem zero_central :
    (0 : tensorPow z 2 ⟶ 𝟙_ C) ▷ z ≫ (λ_ z).hom =
      (tensorPowShift z 2).hom ≫ z ◁ (0 : tensorPow z 2 ⟶ 𝟙_ C) ≫ (ρ_ z).hom := by
  simp

/-- The square-zero extension `𝟙 ⊕ z` of the unit object by a non-zero object is not
separable. -/
theorem not_isSeparableAlgebra_zero (hz : 𝟙 z ≠ 0) :
    letI := monObj z 1 0 (zero_central z)
    ¬ IsSeparableAlgebra (obj z 1) := by
  let _ := monObj z 1 0 (zero_central z)
  let i₀ : 𝟙_ C ⟶ obj z 1 := incl z 1 0
  let p₀ : obj z 1 ⟶ 𝟙_ C := proj z 1 0
  let i₁ : z ⊗ 𝟙_ C ⟶ obj z 1 := incl z 1 1
  let p₁ : obj z 1 ⟶ z ⊗ 𝟙_ C := proj z 1 1
  have h00 : i₀ ≫ p₀ = 𝟙 _ := incl_proj_self z 1 0
  have h11 : i₁ ≫ p₁ = 𝟙 _ := incl_proj_self z 1 1
  have h01 : i₀ ≫ p₁ = 0 := incl_proj_ne z 1 (by decide)
  have h10 : i₁ ≫ p₀ = 0 := incl_proj_ne z 1 (by decide)
  have hw0 : z ◁ i₀ ≫ shift z 1 0 = i₁ :=
    (whiskerLeft_incl_shift z 1 0 0).trans (shiftComp_castSucc z 1 0 0)
  have hw1 : z ◁ i₁ ≫ shift z 1 0 = 0 :=
    (whiskerLeft_incl_shift z 1 0 1).trans ((shiftComp_last z 1 0).trans zero_comp)
  have ext : ∀ {Y : C} {f g : z ⊗ obj z 1 ⟶ Y}, z ◁ i₀ ≫ f = z ◁ i₀ ≫ g →
      z ◁ i₁ ≫ f = z ◁ i₁ ≫ g → f = g := fun h0 h1 =>
    hom_ext_whiskerLeft z 1 fun i => by fin_cases i <;> assumption
  have hs0 : shift z 1 0 ≫ p₀ = 0 :=
    ext (by rw [reassoc_of% hw0, h10, comp_zero]) (by rw [reassoc_of% hw1, zero_comp, comp_zero])
  have hs1 : shift z 1 0 ≫ p₁ = z ◁ p₀ :=
    ext (by rw [reassoc_of% hw0, h11, ← MonoidalCategory.whiskerLeft_comp, h00,
        MonoidalCategory.whiskerLeft_id])
      (by rw [reassoc_of% hw1, zero_comp, ← MonoidalCategory.whiskerLeft_comp, h10,
        MonoidalPreadditive.whiskerLeft_zero])
  have hm0 : i₀ ▷ obj z 1 ≫ mul z 1 0 = (λ_ (obj z 1)).hom := unit_whiskerRight_mul z 1 0
  have hm1 : i₁ ▷ obj z 1 ≫ mul z 1 0 =
      (α_ z (𝟙_ C) (obj z 1)).hom ≫ z ◁ (λ_ (obj z 1)).hom ≫ shift z 1 0 :=
    incl_whiskerRight_mul z 1 0 1
  refine not_isSeparableAlgebra_of_augmentation p₀ (p₁ ≫ (ρ_ z).hom) ((ρ_ z).inv ≫ i₁) h00 ?_
    (by rw [Category.assoc, h10, comp_zero]) ?_ hz
  · change mul z 1 0 ≫ p₀ = _
    have e0 : i₀ ▷ obj z 1 ≫ mul z 1 0 ≫ p₀ =
        i₀ ▷ obj z 1 ≫ (p₀ ⊗ₘ p₀) ≫ (λ_ (𝟙_ C)).hom := by
      rw [reassoc_of% hm0, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, h00,
        id_whiskerRight, Category.id_comp, leftUnitor_naturality]
    have e1 : i₁ ▷ obj z 1 ≫ mul z 1 0 ≫ p₀ =
        i₁ ▷ obj z 1 ≫ (p₀ ⊗ₘ p₀) ≫ (λ_ (𝟙_ C)).hom := by
      rw [reassoc_of% hm1, hs0, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, h10]
      simp
    have key : ∀ u : obj z 1 ⊗ obj z 1 ⟶ 𝟙_ C,
        u = p₀ ▷ obj z 1 ≫ i₀ ▷ obj z 1 ≫ u + p₁ ▷ obj z 1 ≫ i₁ ▷ obj z 1 ≫ u := fun u => by
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← Preadditive.add_comp,
        ← MonoidalPreadditive.add_whiskerRight,
        show p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 (obj z 1) from
          (Fin.sum_univ_two fun i => proj z 1 i ≫ incl z 1 i).symm.trans (sum_proj_incl z 1),
        id_whiskerRight, Category.id_comp]
    rw [key (mul z 1 0 ≫ p₀), key ((p₀ ⊗ₘ p₀) ≫ (λ_ (𝟙_ C)).hom), e0, e1]
  · change ((ρ_ z).inv ≫ i₁) ▷ obj z 1 ≫ mul z 1 0 ≫ p₁ ≫ (ρ_ z).hom = _
    rw [comp_whiskerRight, Category.assoc, reassoc_of% hm1, reassoc_of% hs1, triangle_assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

omit [MonoidalPreadditive C] in
/-- `𝟙 ⊕ z` is connected when the unit object has only scalar endomorphisms and no non-zero
morphism to `z`. -/
theorem finrank_hom_unit_obj_one (k : Type w) [Field k] [Linear k C]
    (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hz : ∀ f : 𝟙_ C ⟶ z, f = 0) : Module.finrank k (𝟙_ C ⟶ obj z 1) = 1 := by
  let i₀ : 𝟙_ C ⟶ obj z 1 := incl z 1 0
  let p₀ : obj z 1 ⟶ 𝟙_ C := proj z 1 0
  let i₁ : z ⊗ 𝟙_ C ⟶ obj z 1 := incl z 1 1
  let p₁ : obj z 1 ⟶ z ⊗ 𝟙_ C := proj z 1 1
  have hη : i₀ ≠ 0 := fun h => h1 (by
    rw [← show i₀ ≫ p₀ = 𝟙 (𝟙_ C) from incl_proj_self z 1 0, h, zero_comp])
  rw [finrank_eq_one_iff_of_nonzero' i₀ hη]
  intro f
  obtain ⟨c, hc⟩ := hU (f ≫ p₀)
  refine ⟨c, ?_⟩
  have h0 : f ≫ p₁ = 0 := by
    rw [← cancel_mono (ρ_ z).hom, zero_comp]
    exact hz _
  have hf : f = (f ≫ p₀) ≫ i₀ + (f ≫ p₁) ≫ i₁ := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add,
      show p₀ ≫ i₀ + p₁ ≫ i₁ = 𝟙 (obj z 1) from
        (Fin.sum_univ_two fun i => proj z 1 i ≫ incl z 1 i).symm.trans (sum_proj_incl z 1),
      Category.comp_id]
  rw [hf, h0, zero_comp, add_zero, hc, Linear.smul_comp, Category.id_comp]

end CyclicAlgebra

end TensorCat
