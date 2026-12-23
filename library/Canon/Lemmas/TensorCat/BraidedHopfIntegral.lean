/-
Integrals of a Hopf algebra with a nonzero left integral element in a braided category.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.UnitSimple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Integrals of braided Hopf algebras

Let `H` be a Hopf algebra in a braided category with duals and `Λ : 𝟙 ⟶ H` a left integral
element, `x Λ = ε(x) Λ`.  Then `Λ₁ ⊗ x Λ₂ = S(x) Λ₁ ⊗ Λ₂`, so a morphism `g` with
`Λ₁ ⊗ g(Λ₂) = 0` satisfies `Λ ⊗ g = 0`.  In a finite tensor category with simple unit and
`Λ ≠ 0` the copairing `Δ Λ` is therefore non-degenerate: there is exactly one form `l` with
`Λ₁ l(Λ₂) = 1`; it is a right integral with `l(Λ) = 1`, the right integrals are its multiples
and the left integral elements are the multiples of `Λ`.

## Main results

* `TensorCat.comul_integral_translate`: `Λ₁ ⊗ x Λ₂ = S(x) Λ₁ ⊗ Λ₂`.
* `TensorCat.whiskerLeft_eq_zero_of_comul_integral`: the injectivity.
* `TensorCat.exists_rightIntegral`: the integral and the two uniqueness statements.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory BraidedCategory

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {H : C}
  {m : H ⊗ H ⟶ H} {e : 𝟙_ C ⟶ H} {Δ : H ⟶ H ⊗ H} {ε : H ⟶ 𝟙_ C} {S : H ⟶ H}
  {Λ : 𝟙_ C ⟶ H}

/-- `Λ₁ ⊗ x Λ₂ = S(x) Λ₁ ⊗ Λ₂` for a left integral element `Λ`. -/
theorem comul_integral_translate (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit : Δ ≫ ε ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (hmul : m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ m = ε ≫ Λ) :
    (ρ_ H).inv ≫ H ◁ (Λ ≫ Δ) ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ m =
      (ρ_ H).inv ≫ (S ⊗ₘ (Λ ≫ Δ)) ≫ (α_ H H H).inv ≫ m ▷ H := by
  obtain ⟨W, hW⟩ : ∃ W : 𝟙_ C ⟶ H ⊗ H, W = Λ ≫ Δ := ⟨_, rfl⟩
  rw [← hW]
  -- the coproduct of `x Λ`
  have h1 : (ρ_ H).inv ≫ (Δ ⊗ₘ W) ≫ tensorμ H H H H ≫ (m ⊗ₘ m) = ε ≫ W := by
    have e1 : (Δ ⊗ₘ W) = H ◁ Λ ≫ (Δ ⊗ₘ Δ) := by
      rw [hW, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    rw [e1, Category.assoc, ← hmul, reassoc_of% hΛ, hW]
  -- the first leg of `S(x₁) x₂ ⊗ x₃` is trivial
  have h2 : Δ ≫ S ▷ H ≫ H ◁ Δ ≫ (α_ H H H).inv ≫ m ▷ H = (λ_ H).inv ≫ e ▷ H := by
    calc Δ ≫ S ▷ H ≫ H ◁ Δ ≫ (α_ H H H).inv ≫ m ▷ H
        = (Δ ≫ H ◁ Δ) ≫ (α_ H H H).inv ≫ (S ▷ H ≫ m) ▷ H := by
          rw [← whisker_exchange_assoc]; simp
      _ = Δ ≫ (Δ ≫ S ▷ H ≫ m) ▷ H := by
          rw [← hcoassoc]; simp
      _ = (Δ ≫ ε ▷ H ≫ (λ_ H).hom) ≫ (λ_ H).inv ≫ e ▷ H := by rw [hS]; simp
      _ = _ := by rw [hcounit, Category.id_comp]
  calc (ρ_ H).inv ≫ H ◁ W ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ m
      = (ρ_ H).inv ≫ ((λ_ H).inv ⊗ₘ W) ≫ tensorμ (𝟙_ C) H H H ≫
          ((e ▷ H ≫ m) ⊗ₘ m) := by
        rw [hone, tensorμ, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]
        monoidal
    _ = (ρ_ H).inv ≫ (((λ_ H).inv ≫ e ▷ H) ⊗ₘ W) ≫ tensorμ H H H H ≫ (m ⊗ₘ m) := by
        have n := tensorμ_natural e (𝟙 H) (𝟙 H) (𝟙 H)
        simp only [id_tensorHom_id] at n
        rw [show ((e ▷ H ≫ m) ⊗ₘ m) = ((e ⊗ₘ 𝟙 H) ⊗ₘ 𝟙 (H ⊗ H)) ≫ (m ⊗ₘ m) by
            rw [tensorHom_comp_tensorHom, tensorHom_id, Category.id_comp],
          ← reassoc_of% n, tensorHom_id e H, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (ρ_ H).inv ≫ ((Δ ≫ S ▷ H ≫ H ◁ Δ ≫ (α_ H H H).inv ≫ m ▷ H) ⊗ₘ W) ≫
          tensorμ H H H H ≫ (m ⊗ₘ m) := by rw [h2]
    _ = Δ ≫ S ▷ H ≫ H ◁ ((ρ_ H).inv ≫ (Δ ⊗ₘ W) ≫ tensorμ H H H H ≫ (m ⊗ₘ m)) ≫
          (α_ H H H).inv ≫ m ▷ H := by
        simp only [tensorμ, MonoidalCategory.tensorHom_def, comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        calc _ = 𝟙 _ ⊗≫ Δ ⊗≫ S ▷ H ⊗≫ H ◁ Δ ⊗≫ ((m ▷ H) ▷ 𝟙_ C ≫ (H ⊗ H) ◁ W) ⊗≫
              H ◁ (β_ H H).hom ▷ H ⊗≫ (m ▷ (H ⊗ H) ≫ H ◁ m) ⊗≫ 𝟙 _ := by
              monoidal
          _ = 𝟙 _ ⊗≫ Δ ⊗≫ S ▷ H ⊗≫ H ◁ Δ ⊗≫ ((H ⊗ H) ⊗ H) ◁ W ⊗≫
              (m ▷ ((H ⊗ H) ⊗ H) ≫ H ◁ ((β_ H H).hom ▷ H)) ⊗≫
              (m ▷ (H ⊗ H) ≫ H ◁ m) ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ Δ ⊗≫ S ▷ H ⊗≫ H ◁ Δ ⊗≫ ((H ⊗ H) ⊗ H) ◁ W ⊗≫
              (H ⊗ H) ◁ ((β_ H H).hom ▷ H) ⊗≫
              (m ▷ H ≫ m) ▷ (H ⊗ H) ⊗≫ H ◁ m ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ Δ ⊗≫ S ▷ H ⊗≫ H ◁ Δ ⊗≫ ((H ⊗ H) ⊗ H) ◁ W ⊗≫
              (H ⊗ H) ◁ ((β_ H H).hom ▷ H) ⊗≫
              (H ◁ m) ▷ (H ⊗ H) ⊗≫ (m ▷ (H ⊗ H) ≫ H ◁ m) ⊗≫ 𝟙 _ := by
              rw [hassoc]; monoidal
          _ = _ := by
              rw [← whisker_exchange]; monoidal
    _ = Δ ≫ S ▷ H ≫ H ◁ ε ≫ H ◁ W ≫ (α_ H H H).inv ≫ m ▷ H := by
        rw [h1, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = (Δ ≫ H ◁ ε ≫ (ρ_ H).hom) ≫ (ρ_ H).inv ≫ (S ⊗ₘ W) ≫ (α_ H H H).inv ≫ m ▷ H := by
        rw [MonoidalCategory.tensorHom_def, ← whisker_exchange_assoc]; simp
    _ = _ := by rw [hcounit', Category.id_comp]

/-- Two crossings of the first two of three objects, the second one undone from the other
side. -/
theorem braiding_comp_braiding_inv_triple (A B D : C) :
    (β_ A B).hom ▷ D ≫ (α_ B A D).hom ≫ B ◁ (β_ D A).inv ≫
        (β_ (D ⊗ A) B).inv ≫ (α_ D A B).hom =
      (β_ D (A ⊗ B)).inv := by
  have n : (β_ D (A ⊗ B)).inv ≫ D ◁ (β_ A B).hom =
      (β_ A B).hom ▷ D ≫ (β_ D (B ⊗ A)).inv := (braiding_inv_naturality_left _ _).symm
  rw [braiding_tensor_right_inv D B A] at n
  rw [← cancel_mono (D ◁ (β_ A B).hom), n, braiding_tensor_left_inv]
  simp

/-- `Λ ⊗ g` is determined by `Λ₁ ⊗ g(β⁻¹(Λ₂ ⊗ x))`, the product read through the inverse
crossing. -/
theorem exists_whiskerLeft_eq_translate [HasRightDual H]
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H) (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e) (Z : C) :
    ∃ F : (H ⟶ H ⊗ Z) → (𝟙_ C ⊗ H ⟶ H ⊗ Z), ∀ g : H ⟶ Z, Λ ▷ H ≫ H ◁ g =
      F ((λ_ H).inv ≫ (Λ ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ ((β_ H H).inv ≫ m ≫ g)) := by
  refine ⟨fun t => (η_ H (Hᘁ : C) ≫ t ▷ (Hᘁ : C) ≫ (α_ _ _ _).hom) ▷ H ⊗≫
    Δ ▷ ((Z ⊗ (Hᘁ : C)) ⊗ H) ⊗≫ H ◁ ((α_ _ _ _).inv ≫
      (β_ H (Z ⊗ (Hᘁ : C))).hom ▷ H ≫ (α_ _ _ _).hom ≫
      (Z ⊗ (Hᘁ : C)) ◁ ((β_ H H).inv ≫ H ◁ S ≫ m) ≫ (α_ _ _ _).hom ≫
      Z ◁ ε_ H (Hᘁ : C) ≫ (ρ_ Z).hom), fun g => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : H ⊗ H ⟶ Z, P = (β_ H H).inv ≫ m ≫ g := ⟨_, rfl⟩
  rw [← hP]
  -- the functional of `Λ₂`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : H ⟶ Z ⊗ (Hᘁ : C), Φ = (ρ_ H).inv ≫ H ◁ η_ H (Hᘁ : C) ≫
      (α_ _ _ _).inv ≫ P ▷ (Hᘁ : C) := ⟨_, rfl⟩
  have hP' : Φ ▷ H ≫ (α_ _ _ _).hom ≫ Z ◁ ε_ H (Hᘁ : C) ≫ (ρ_ Z).hom = P := by
    calc _ = 𝟙 _ ⊗≫ H ◁ (η_ H (Hᘁ : C) ▷ H) ⊗≫
          (P ▷ ((Hᘁ : C) ⊗ H) ≫ Z ◁ ε_ H (Hᘁ : C)) ⊗≫ 𝟙 _ := by rw [hΦ]; monoidal
      _ = 𝟙 _ ⊗≫ H ◁ (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ⊗≫ P := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hz : (Λ ≫ Δ) ≫ H ◁ Φ = η_ H (Hᘁ : C) ≫
      ((λ_ H).inv ≫ (Λ ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ P) ▷ (Hᘁ : C) ≫ (α_ _ _ _).hom := by
    calc _ = 𝟙 _ ⊗≫ ((Λ ≫ Δ) ▷ 𝟙_ C ≫ (H ⊗ H) ◁ η_ H (Hᘁ : C)) ⊗≫
          H ◁ (P ▷ (Hᘁ : C)) ⊗≫ 𝟙 _ := by rw [hΦ]; monoidal
      _ = η_ H (Hᘁ : C) ≫ ((λ_ H).inv ≫ (Λ ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ P) ▷ (Hᘁ : C) ≫
          (α_ _ _ _).hom := by
          rw [← whisker_exchange]; monoidal
  -- the kernel `g((z S b) c)` on `b ⊗ c ⊗ z`
  obtain ⟨T, hT⟩ : ∃ T : H ⊗ H ⊗ H ⟶ Z, T = (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫
      (α_ H H H).hom ≫ H ◁ ((β_ H H).inv ≫ H ◁ S ≫ m) ≫ P := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : H ⊗ (Z ⊗ (Hᘁ : C)) ⊗ H ⟶ Z, T' = (α_ _ _ _).inv ≫
      (β_ H (Z ⊗ (Hᘁ : C))).hom ▷ H ≫ (α_ _ _ _).hom ≫
      (Z ⊗ (Hᘁ : C)) ◁ ((β_ H H).inv ≫ H ◁ S ≫ m) ≫ (α_ _ _ _).hom ≫
      Z ◁ ε_ H (Hᘁ : C) ≫ (ρ_ Z).hom := ⟨_, rfl⟩
  have hT1 : T = H ◁ (Φ ▷ H) ≫ T' := by
    rw [hT, hT', ← hP', whisker_exchange_assoc, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← braiding_naturality_right, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc]
  have hT2 : T = (α_ H H H).inv ≫ (β_ H (H ⊗ H)).inv ≫ H ◁ (S ▷ H ≫ m) ≫ m ≫ g := by
    calc T = ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).inv) ≫
          (H ◁ (H ◁ S ≫ m) ≫ (β_ H H).inv) ≫ m ≫ g := by rw [hT, hP]; simp
      _ = ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).inv ≫
          (β_ (H ⊗ H) H).inv) ≫ (H ◁ S) ▷ H ≫ (m ▷ H ≫ m) ≫ g := by
          rw [braiding_inv_naturality_right]; simp
      _ = ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).inv ≫
          (β_ (H ⊗ H) H).inv ≫ (α_ H H H).hom) ≫ H ◁ (S ▷ H ≫ m) ≫ m ≫ g := by
          rw [hassoc]; simp
      _ = _ := by
          rw [← braiding_comp_braiding_inv_triple H H H]; simp
  -- evaluate at `Λ₁ ⊗ Λ₂ ⊗ Λ₃ ⊗ z`
  have hd : Δ ▷ H ≫ (α_ H H H).hom ≫ T = ε ▷ H ≫ (λ_ H).hom ≫ g := by
    rw [hT2, Iso.hom_inv_id_assoc, braiding_inv_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hS, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, reassoc_of% hone', ← braiding_inv_naturality_left_assoc,
      braiding_inv_tensorUnit_right]
    simp
  calc Λ ▷ H ≫ H ◁ g
      = (Λ ≫ Δ ≫ H ◁ ε ≫ (ρ_ H).hom) ▷ H ≫ H ◁ g := by rw [hcounit', Category.comp_id]
    _ = (Λ ≫ Δ) ▷ H ⊗≫ H ◁ (ε ▷ H ≫ (λ_ H).hom ≫ g) := by monoidal
    _ = ((Λ ≫ Δ) ≫ H ◁ Δ) ▷ H ⊗≫ H ◁ T := by
        rw [← hd]; monoidal
    _ = ((Λ ≫ Δ) ≫ Δ ▷ H ≫ (α_ H H H).hom) ▷ H ⊗≫ H ◁ T := by
        simp only [Category.assoc, hcoassoc]
    _ = (Λ ≫ Δ) ▷ H ⊗≫ (Δ ▷ (H ⊗ H) ≫ (H ⊗ H) ◁ (Φ ▷ H)) ⊗≫ H ◁ T' := by
        rw [hT1]; monoidal
    _ = ((Λ ≫ Δ) ≫ H ◁ Φ) ▷ H ⊗≫ Δ ▷ ((Z ⊗ (Hᘁ : C)) ⊗ H) ⊗≫ H ◁ T' := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hz, hT']


/-- If `Λ₁ ⊗ g(β⁻¹(Λ₂ ⊗ x)) = 0`, the product read through the inverse crossing, then
`Λ ⊗ g = 0`. -/
theorem whiskerLeft_eq_zero_of_translate [HasRightDual H] [Preadditive C] [MonoidalPreadditive C]
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H) (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e) {Z : C} {g : H ⟶ Z}
    (h0 : (λ_ H).inv ≫ (Λ ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ ((β_ H H).inv ≫ m ≫ g) = 0) :
    Λ ▷ H ≫ H ◁ g = 0 := by
  obtain ⟨F, hF⟩ := exists_whiskerLeft_eq_translate (Λ := Λ) hassoc hone' hcoassoc hcounit' hS Z
  have h' := hF 0
  simp only [comp_zero, MonoidalPreadditive.whiskerLeft_zero] at h'
  rw [hF g, h0]
  exact h'.symm

/-- For a left integral element `Λ` the composite `Λ ⊗ g` is determined by `Λ₁ ⊗ g(Λ₂)`. -/
theorem exists_whiskerLeft_eq_comul_integral [HasRightDual H]
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit : Δ ≫ ε ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (hmul : m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ m = ε ≫ Λ) (Z : C) :
    ∃ F : (𝟙_ C ⟶ H ⊗ Z) → (𝟙_ C ⊗ H ⟶ H ⊗ Z),
      ∀ g : H ⟶ Z, Λ ▷ H ≫ H ◁ g = F ((Λ ≫ Δ) ≫ H ◁ g) := by
  obtain ⟨F, hF⟩ := exists_whiskerLeft_eq_translate (Λ := Λ) hassoc hone' hcoassoc hcounit' hS Z
  refine ⟨fun t => F ((ρ_ H).inv ≫ (S ⊗ₘ t) ≫ (α_ H H Z).inv ≫ m ▷ Z), fun g => ?_⟩
  refine (hF g).trans (congrArg F ?_)
  have h := congrArg (· ≫ H ◁ g)
    (comul_integral_translate hassoc hone hcoassoc hcounit hcounit' hS hmul hΛ)
  have hl : ∀ W : 𝟙_ C ⟶ H ⊗ H, (ρ_ H).inv ≫ (S ⊗ₘ W) ≫ (α_ H H H).inv ≫ m ▷ H ≫ H ◁ g =
      (ρ_ H).inv ≫ (S ⊗ₘ (W ≫ H ◁ g)) ≫ (α_ H H Z).inv ≫ m ▷ Z := by
    intro W
    rw [← whisker_exchange]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    monoidal
  simp only [Category.assoc] at h hl
  rw [hl] at h
  rw [← MonoidalCategory.whiskerLeft_comp] at h
  have h' := braiding_naturality_right H (Λ ≫ Δ)
  rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h'
  simp only [Category.assoc] at h'
  calc _ = ((ρ_ H).inv ≫ H ◁ (Λ ≫ Δ) ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫
        (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv) ≫ (α_ H H H).hom ≫
        H ◁ ((β_ H H).inv ≫ m ≫ g) := by
        simp only [Category.assoc, h']; simp
    _ = _ := by simpa using h

/-- When a left integral element `Λ` has a form `l` with `l(Λ) = 1`, a morphism `g` is determined
by `Λ₁ ⊗ g(Λ₂)`. -/
theorem eq_of_comul_integral [HasRightDual H]
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit : Δ ≫ ε ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (hmul : m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ m = ε ≫ Λ) {l : H ⟶ 𝟙_ C} (hl : Λ ≫ l = 𝟙 _) {Z : C}
    {g g' : H ⟶ Z} (hg : (Λ ≫ Δ) ≫ H ◁ g = (Λ ≫ Δ) ≫ H ◁ g') : g = g' := by
  obtain ⟨F, hF⟩ :=
    exists_whiskerLeft_eq_comul_integral hassoc hone hone' hcoassoc hcounit hcounit' hS hmul hΛ Z
  have key : ∀ g : H ⟶ Z, (λ_ H).inv ≫ (Λ ▷ H ≫ H ◁ g) ≫ l ▷ Z ≫ (λ_ Z).hom = g := fun g => by
    calc _ = 𝟙 _ ⊗≫ (Λ ≫ l) ▷ H ⊗≫ g := by
          rw [Category.assoc, whisker_exchange_assoc]; monoidal
      _ = g := by rw [hl]; monoidal
  rw [← key g, ← key g', hF, hF, hg]

/-- If `Λ₁ ⊗ g(Λ₂) = 0` for a left integral element `Λ` then `Λ ⊗ g = 0`. -/
theorem whiskerLeft_eq_zero_of_comul_integral [HasRightDual H] [Preadditive C]
    [MonoidalPreadditive C] (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit : Δ ≫ ε ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (hmul : m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ m = ε ≫ Λ) {Z : C} {g : H ⟶ Z}
    (hg : (Λ ≫ Δ) ≫ H ◁ g = 0) : Λ ▷ H ≫ H ◁ g = 0 := by
  obtain ⟨F, hF⟩ :=
    exists_whiskerLeft_eq_comul_integral hassoc hone hone' hcoassoc hcounit hcounit' hS hmul hΛ Z
  have h' := hF 0
  simp only [comp_zero, MonoidalPreadditive.whiskerLeft_zero] at h'
  rw [hF g, hg]
  exact h'.symm

end Braided

section Finite

/-- Whiskering on the left commutes with subtraction. -/
private theorem whiskerLeft_sub_eq {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] (X : C) {Y Z : C} (f g : Y ⟶ Z) :
    X ◁ (f - g) = X ◁ f - X ◁ g :=
  (tensorLeft X).map_sub (f := f) (g := g)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

include k in
/-- An epimorphism is invertible when there is a monomorphism between the same objects. -/
theorem isIso_of_epi_of_mono_parallel [IsFiniteAbelian k C] {X Y : C} (f g : X ⟶ Y) [Mono f]
    [Epi g] : IsIso g := by
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  have hfin : ∀ A B : C, FiniteDimensional k (A ⟶ B) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k)
  let P := Projective.over (kernel g)
  have hinj : Function.Injective (Linear.rightComp k P g) := by
    have h1 : Function.Injective (Linear.rightComp k P f) := fun a b h => (cancel_mono f).1 h
    have h2 : Function.Surjective (Linear.rightComp k P g) := fun a =>
      ⟨Projective.factorThru a g, Projective.factorThru_comp a g⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
      (LinearMap.finrank_le_finrank_of_injective h1)
      (LinearMap.finrank_le_finrank_of_surjective h2))).2 h2
  have h0 : Projective.π (kernel g) ≫ kernel.ι g = 0 :=
    hinj (by simp)
  have : Mono g := Preadditive.mono_of_kernel_zero (by
    rw [← cancel_epi (Projective.π (kernel g)), h0, comp_zero])
  exact isIso_of_mono_of_epi g

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteTensorCategory k C] [BraidedCategory C] [RightRigidCategory C] [Simple (𝟙_ C)]
  {H : C} {m : H ⊗ H ⟶ H} {e : 𝟙_ C ⟶ H} {Δ : H ⟶ H ⊗ H} {ε : H ⟶ 𝟙_ C} {S : H ⟶ H}
  {Λ : 𝟙_ C ⟶ H}

include k in
/-- A Hopf algebra with a nonzero left integral element `Λ` has a right integral `l` with
`l(Λ) = 1`; its right integrals are the multiples of `l` and its left integral elements are
those of `Λ`. -/
theorem exists_rightIntegral [IsAlgClosed k]
    (hassoc : m ▷ H ≫ m = (α_ H H H).hom ≫ H ◁ m ≫ m)
    (hone : e ▷ H ≫ m = (λ_ H).hom) (hone' : H ◁ e ≫ m = (ρ_ H).hom)
    (hcoassoc : Δ ≫ Δ ▷ H ≫ (α_ H H H).hom = Δ ≫ H ◁ Δ)
    (hcounit : Δ ≫ ε ▷ H ≫ (λ_ H).hom = 𝟙 H) (hcounit' : Δ ≫ H ◁ ε ≫ (ρ_ H).hom = 𝟙 H)
    (hS : Δ ≫ S ▷ H ≫ m = ε ≫ e)
    (hmul : m ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (m ⊗ₘ m))
    (hΔe : e ≫ Δ = (λ_ _).inv ≫ (e ⊗ₘ e)) (hεe : e ≫ ε = 𝟙 _)
    (hΛ : (ρ_ H).inv ≫ H ◁ Λ ≫ m = ε ≫ Λ) (hΛ0 : Λ ≠ 0) :
    ∃ l : H ⟶ 𝟙_ C, Δ ≫ H ◁ l ≫ (ρ_ H).hom = l ≫ e ∧ Λ ≫ l = 𝟙 _ ∧
      (∀ l' : H ⟶ 𝟙_ C, Δ ≫ H ◁ l' ≫ (ρ_ H).hom = l' ≫ e → ∃ c : k, l' = c • l) ∧
      ∀ Λ' : 𝟙_ C ⟶ H, (ρ_ H).inv ≫ H ◁ Λ' ≫ m = ε ≫ Λ' → ∃ c : k, Λ' = c • Λ := by
  have hfin : ∀ A B : C, FiniteDimensional k (A ⟶ B) :=
    IsFiniteAbelian.finiteDimensional_hom (k := k)
  -- for every nonzero left integral element the copairing is injective
  have key : ∀ {M : 𝟙_ C ⟶ H}, (ρ_ H).inv ≫ H ◁ M ≫ m = ε ≫ M → M ≠ 0 →
      ∀ {Z : C} {g : H ⟶ Z}, (M ≫ Δ) ≫ H ◁ g = 0 → g = 0 := by
    intro M hM hM0 Z g hg
    have : Mono M := mono_of_nonzero_from_simple hM0
    have : Mono (M ▷ Z) := (IsFiniteTensorCategory.mono_epi_whiskerRight k M Z).1 inferInstance
    have h := whiskerLeft_eq_zero_of_comul_integral hassoc hone hone' hcoassoc hcounit hcounit' hS
      hmul hM hg
    rw [← whisker_exchange, ← zero_comp (X := 𝟙_ C ⊗ H) (Y := 𝟙_ C ⊗ Z) (f := M ▷ Z),
      cancel_mono, id_whiskerLeft] at h
    simpa using congrArg (fun t => (λ_ H).inv ≫ t ≫ (λ_ Z).hom) h
  -- existence for every nonzero left integral element
  have main : ∀ {M : 𝟙_ C ⟶ H}, (ρ_ H).inv ≫ H ◁ M ≫ m = ε ≫ M → M ≠ 0 →
      ∃ l : H ⟶ 𝟙_ C, Δ ≫ H ◁ l ≫ (ρ_ H).hom = l ≫ e ∧ M ≫ l = 𝟙 _ := by
    intro M hM hM0
    obtain ⟨W, hW⟩ : ∃ W : 𝟙_ C ⟶ H ⊗ H, W = M ≫ Δ := ⟨_, rfl⟩
    have hk : ∀ {Z : C} {g : H ⟶ Z}, W ≫ H ◁ g = 0 → g = 0 := fun {Z g} h =>
      key hM hM0 (hW ▸ h)
    let : ExactPairing (Hᘁ : C) H := BraidedCategory.exactPairing_swap H (Hᘁ : C)
    let f₁ : (Hᘁ : C) ⟶ H := (ρ_ _).inv ≫ (Hᘁ : C) ◁ W ≫ (α_ _ _ _).inv ≫
      ε_ H (Hᘁ : C) ▷ H ≫ (λ_ H).hom
    let f₂ : (Hᘁ : C) ⟶ H := (λ_ _).inv ≫ W ▷ (Hᘁ : C) ≫ (α_ _ _ _).hom ≫
      H ◁ ε_ (Hᘁ : C) H ≫ (ρ_ H).hom
    have he1 : Epi f₁ := Preadditive.epi_of_cancel_zero _ fun {Z} g hg => hk (by
      calc W ≫ H ◁ g = η_ H (Hᘁ : C) ≫ H ◁ (f₁ ≫ g) := by
            symm
            calc _ = 𝟙 _ ⊗≫ (η_ H (Hᘁ : C) ▷ 𝟙_ C ≫ (H ⊗ (Hᘁ : C)) ◁ W) ⊗≫
                  H ◁ (ε_ H (Hᘁ : C) ▷ H) ⊗≫ H ◁ g := by
                  simp only [f₁]; monoidal
              _ = 𝟙 _ ⊗≫ W ⊗≫ (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ▷ H ⊗≫ H ◁ g := by
                  rw [← whisker_exchange]; monoidal
              _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
        _ = 0 := by rw [hg]; simp)
    have he2 : Mono f₂ := Preadditive.mono_of_cancel_zero _ fun {Z} y hy => by
      let G : H ⊗ Z ⟶ 𝟙_ C := H ◁ y ≫ ε_ (Hᘁ : C) H
      have h1 : (ρ_ H).inv ≫ H ◁ η_ Z (Zᘁ : C) ≫ (α_ _ _ _).inv ≫ G ▷ (Zᘁ : C) = 0 := hk (by
        calc _ = 𝟙 _ ⊗≫ (W ▷ 𝟙_ C ≫ (H ⊗ H) ◁ η_ Z (Zᘁ : C)) ⊗≫
              H ◁ (G ▷ (Zᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
          _ = η_ Z (Zᘁ : C) ⊗≫ (W ▷ Z ≫ (H ⊗ H) ◁ y) ▷ (Zᘁ : C) ⊗≫
              (H ◁ ε_ (Hᘁ : C) H) ▷ (Zᘁ : C) ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]; simp only [G]; monoidal
          _ = η_ Z (Zᘁ : C) ≫ (y ≫ f₂) ▷ (Zᘁ : C) ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]; simp only [f₂]; monoidal
          _ = 0 := by rw [hy]; simp [monoidalComp])
      have hG : G = 0 := by
        calc G = 𝟙 _ ⊗≫ H ◁ (η_ Z (Zᘁ : C) ▷ Z ⊗≫ Z ◁ ε_ Z (Zᘁ : C)) ⊗≫ G := by
              rw [ExactPairing.evaluation_coevaluation'']; monoidal
          _ = 𝟙 _ ⊗≫ H ◁ (η_ Z (Zᘁ : C) ▷ Z) ⊗≫
              (G ▷ ((Zᘁ : C) ⊗ Z) ≫ 𝟙_ C ◁ ε_ Z (Zᘁ : C)) ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]; monoidal
          _ = ((ρ_ H).inv ≫ H ◁ η_ Z (Zᘁ : C) ≫ (α_ _ _ _).inv ≫ G ▷ (Zᘁ : C)) ▷ Z ⊗≫
              𝟙_ C ◁ ε_ Z (Zᘁ : C) ⊗≫ 𝟙 _ := by monoidal
          _ = 0 := by rw [h1]; simp [monoidalComp]
      calc y = 𝟙 _ ⊗≫ (η_ (Hᘁ : C) H ▷ Z ≫ ((Hᘁ : C) ⊗ H) ◁ y) ⊗≫
            (Hᘁ : C) ◁ ε_ (Hᘁ : C) H ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
            calc y = y ⊗≫ (η_ (Hᘁ : C) H ▷ (Hᘁ : C) ⊗≫ (Hᘁ : C) ◁ ε_ (Hᘁ : C) H) ⊗≫ 𝟙 _ := by
                  rw [ExactPairing.evaluation_coevaluation'']; monoidal
              _ = _ := by monoidal
        _ = 𝟙 _ ⊗≫ η_ (Hᘁ : C) H ▷ Z ⊗≫ (Hᘁ : C) ◁ G ⊗≫ 𝟙 _ := by
            simp only [G]; monoidal
        _ = 0 := by rw [hG]; simp [monoidalComp]
    have : IsIso f₁ := isIso_of_epi_of_mono_parallel k f₂ f₁
    -- so the two linear maps between the forms and the elements are bijective
    let A : (H ⟶ 𝟙_ C) →ₗ[k] (𝟙_ C ⟶ H) :=
      { toFun := fun g => W ≫ H ◁ g ≫ (ρ_ H).hom
        map_add' := fun g g' => by
          simp [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, Preadditive.add_comp]
        map_smul' := fun c g => by
          simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp] }
    let B : (H ⟶ 𝟙_ C) →ₗ[k] (𝟙_ C ⟶ H) :=
      { toFun := fun g => W ≫ g ▷ H ≫ (λ_ H).hom
        map_add' := fun g g' => by
          simp [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add, Preadditive.add_comp]
        map_smul' := fun c g => by
          simp [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp] }
    have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun g hg => hk (by
      rw [← cancel_mono (ρ_ H).hom, zero_comp, Category.assoc]
      exact hg)
    have hB : Function.Surjective B := fun x => by
      obtain ⟨z, rfl⟩ : ∃ z, z ≫ f₁ = x := ⟨x ≫ inv f₁, by simp⟩
      refine ⟨(λ_ H).inv ≫ z ▷ H ≫ ε_ H (Hᘁ : C), ?_⟩
      calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ W ≫ z ▷ (H ⊗ H)) ⊗≫ ε_ H (Hᘁ : C) ▷ H ⊗≫ 𝟙 _ := by
            simp only [B, LinearMap.coe_mk, AddHom.coe_mk]; monoidal
        _ = z ≫ f₁ := by
            rw [whisker_exchange]; simp only [f₁]; monoidal
    obtain ⟨l, hl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
      (LinearMap.finrank_le_finrank_of_injective hA)
      (LinearMap.finrank_le_finrank_of_surjective hB))).1 hA e
    change W ≫ H ◁ l ≫ (ρ_ H).hom = e at hl
    refine ⟨l, ?_, ?_⟩
    · rw [← sub_eq_zero]
      refine hk ?_
      have e1 : W ≫ H ◁ (Δ ≫ H ◁ l ≫ (ρ_ H).hom) = (W ≫ H ◁ l ≫ (ρ_ H).hom) ≫ Δ := by
        have hco := reassoc_of% hcoassoc
        calc W ≫ H ◁ (Δ ≫ H ◁ l ≫ (ρ_ H).hom)
            = M ≫ (Δ ≫ H ◁ Δ) ≫ H ◁ (H ◁ l ≫ (ρ_ H).hom) := by rw [hW]; simp
          _ = 𝟙 _ ⊗≫ M ≫ Δ ≫ (Δ ▷ H ≫ (H ⊗ H) ◁ l) ⊗≫ 𝟙 _ := by
              rw [← hcoassoc]; monoidal
          _ = _ := by rw [← whisker_exchange, hW]; monoidal
      rw [whiskerLeft_sub_eq, Preadditive.comp_sub, e1, hl, hΔe, sub_eq_zero]
      calc (λ_ _).inv ≫ (e ⊗ₘ e) = e ≫ (ρ_ H).inv ≫ H ◁ e := by
            rw [MonoidalCategory.tensorHom_def, unitors_inv_equal,
              rightUnitor_inv_naturality_assoc]
        _ = (W ≫ H ◁ l ≫ (ρ_ H).hom) ≫ (ρ_ H).inv ≫ H ◁ e := by rw [hl]
        _ = _ := by simp
    · calc M ≫ l = M ≫ (Δ ≫ ε ▷ H ≫ (λ_ H).hom) ≫ l := by rw [hcounit, Category.id_comp]
        _ = M ≫ Δ ≫ ε ▷ H ≫ 𝟙_ C ◁ l ≫ (λ_ _).hom := by simp
        _ = (W ≫ H ◁ l ≫ (ρ_ H).hom) ≫ ε := by
            rw [← whisker_exchange_assoc, hW, Category.assoc, unitors_equal]; simp
        _ = 𝟙 _ := by rw [hl, hεe]
  obtain ⟨l, hl, hΛl⟩ := main hΛ hΛ0
  -- a right integral is fixed by its value at `Λ`
  have uniq : ∀ l' : H ⟶ 𝟙_ C, Δ ≫ H ◁ l' ≫ (ρ_ H).hom = l' ≫ e → ∃ c : k, l' = c • l := by
    intro l' hl'
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (Λ ≫ l')
    refine ⟨c, sub_eq_zero.1 (key hΛ hΛ0 ?_)⟩
    have h2 : ∀ g : H ⟶ 𝟙_ C, Δ ≫ H ◁ g ≫ (ρ_ H).hom = g ≫ e →
        (Λ ≫ Δ) ≫ H ◁ g = (Λ ≫ g) ≫ e ≫ (ρ_ H).inv := fun g hg => by
      rw [Category.assoc, Category.assoc, ← reassoc_of% hg]
      simp
    rw [whiskerLeft_sub_eq, Preadditive.comp_sub,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, h2 l' hl', h2 l hl, ← hc, hΛl,
      Linear.smul_comp, Category.id_comp, sub_self]
  refine ⟨l, hl, hΛl, uniq, fun Λ' hΛ' => ?_⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (Λ' ≫ l)
  refine ⟨c, sub_eq_zero.1 ?_⟩
  by_contra hD
  have hDint : (ρ_ H).inv ≫ H ◁ (Λ' - c • Λ) ≫ m = ε ≫ (Λ' - c • Λ) := by
    simp only [whiskerLeft_sub_eq, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, hΛ', hΛ]
  obtain ⟨l', hl', hDl'⟩ := main hDint hD
  obtain ⟨b, rfl⟩ := uniq l' hl'
  rw [Linear.comp_smul, Preadditive.sub_comp, Linear.smul_comp, hΛl, ← hc, sub_self, smul_zero]
    at hDl'
  exact id_nonzero (𝟙_ C) hDl'.symm

end Finite

end TensorCat
