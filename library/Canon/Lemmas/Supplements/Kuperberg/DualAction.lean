/-
A Hopf object acts and coacts on its dual.
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The action and the coaction of a Hopf object on its dual

Let `H` be a Hopf object of a symmetric monoidal category with the dual object `D`. In Sweedler
notation, with `φ` for a vector of `D` and `φ(x)` for its value at `x`, the object `H` acts on `D`
by `(y φ)(x) = φ(𝒮(y) x)` and coacts on it by `φ₀(x) φ₁ = φ(x₁) x₂`. The coevaluation, with its
factors in the order `h ⊗ φ`, is invariant under the diagonal action: `y₁ h ⊗ y₂ φ = ε(y) h ⊗ φ`.

An action on any object `X` gives the automorphism `h ⊗ x ↦ h₁ ⊗ h₂ x` of `H ⊗ X`, which carries the
product on the factor `H` to the diagonal action.

## Main definitions

* `Supplements.DualAction.spread`: the morphism `h ⊗ x ↦ h₁ ⊗ a(h₂ ⊗ x)`.
* `Supplements.DualAction.diagonal`: the diagonal action on `H ⊗ X`.
* `Supplements.DualAction.act`, `Supplements.DualAction.coact`: the action of `H` on its dual
  and the coaction.

## Main results

* `Supplements.DualAction.mul_spread`, `Supplements.DualAction.spread_antipode`: the product
  goes over into the diagonal action, by an automorphism.
* `Supplements.DualAction.coevaluation_diagonal`: the coevaluation is invariant.
* `Supplements.DualAction.coact_act`: the coaction of `y φ`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

namespace Supplements.DualAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two morphisms to the dual are equal if they have the same values. -/
theorem eq_of_evaluation {H D A : C} [ExactPairing D H] {f g : A ⟶ D}
    (h : H ◁ f ≫ ε_ D H = H ◁ g ≫ ε_ D H) : f = g := by
  rw [← cancel_mono (ρ_ D).inv]
  refine (tensorLeftHomEquiv _ D H _).symm.injective ?_
  have e (k : A ⟶ D) : H ◁ (k ≫ (ρ_ D).inv) ≫ (α_ H D (𝟙_ C)).inv ≫ ε_ D H ▷ 𝟙_ C ≫ (λ_ _).hom =
      H ◁ k ≫ ε_ D H := by monoidal
  exact (e f).trans (h.trans (e g).symm)

variable [SymmetricCategory C]

/-- Two ways to turn the order of three factors around. -/
theorem braiding_reverse (X Y Z : C) : X ◁ (β_ Y Z).hom ≫ (β_ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom =
    (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (β_ (Y ⊗ X) Z).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (α_ X Y Z).hom, Iso.hom_inv_id_assoc, ← BraidedCategory.yang_baxter,
    Iso.hom_inv_id_assoc]

section Spread

variable {H : C} [HopfObj H] {X : C}

/-- The endomorphism `h ⊗ x ↦ h₁ ⊗ a(h₂ ⊗ x)` of `H ⊗ X`. -/
def spread (a : H ⊗ X ⟶ X) : H ⊗ X ⟶ H ⊗ X := Δ ▷ X ≫ (α_ H H X).hom ≫ H ◁ a

/-- The composite of two such endomorphisms is of the same kind. -/
theorem spread_comp (a b : H ⊗ X ⟶ X) :
    spread a ≫ spread b = spread (Δ ▷ X ≫ (α_ H H X).hom ≫ H ◁ a ≫ b) := by
  calc _ = (Δ ≫ Δ ▷ H ≫ (α_ H H H).hom) ▷ X ⊗≫ H ◁ H ◁ a ≫ H ◁ b := by
        simp only [spread, Category.assoc]
        rw [whisker_exchange_assoc]
        monoidal
    _ = _ := by
      rw [← ComonObj.comul_assoc, spread]
      monoidal

/-- The diagonal action `y (h ⊗ x) = y₁ h ⊗ y₂ x` on `H ⊗ X`. -/
def diagonal (a : H ⊗ X ⟶ X) : H ⊗ (H ⊗ X) ⟶ H ⊗ X :=
  Δ ▷ (H ⊗ X) ≫ tensorμ H H H X ≫ (μ ⊗ₘ a)

variable {a : H ⊗ X ⟶ X} (ha : μ ▷ X ≫ a = (α_ H H X).hom ≫ H ◁ a ≫ a)

include ha

/-- The product on the factor `H` goes over into the diagonal action. -/
theorem mul_spread : μ ▷ X ≫ spread a = (α_ H H X).hom ≫ H ◁ spread a ≫ diagonal a := by
  calc _ = ((Δ ⊗ₘ Δ) ≫ tensorμ H H H H ≫ (μ ▷ (H ⊗ H))) ▷ X ≫ (α_ H (H ⊗ H) X).hom ≫
        H ◁ (μ ▷ X ≫ a) := by
        rw [spread, ← comp_whiskerRight_assoc, BimonObj.mul_comul, tensorHom_def μ μ]
        monoidal
    _ = 𝟙 ((H ⊗ H) ⊗ X) ⊗≫ H ◁ Δ[H] ▷ X ⊗≫ Δ[H] ▷ (H ⊗ H ⊗ X) ⊗≫ H ◁ (β_ H H).hom ▷ (H ⊗ X) ⊗≫
        (μ[H] ▷ (H ⊗ (H ⊗ X)) ≫ H ◁ (H ◁ a)) ≫ H ◁ a := by
      rw [ha, tensorμ, tensorHom_def']
      monoidal
    _ = 𝟙 ((H ⊗ H) ⊗ X) ⊗≫ H ◁ Δ[H] ▷ X ⊗≫ Δ[H] ▷ (H ⊗ H ⊗ X) ⊗≫
        H ◁ ((β_ H H).hom ▷ (H ⊗ X) ≫ (H ⊗ H) ◁ a) ⊗≫ μ[H] ▷ (H ⊗ X) ≫ H ◁ a := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 ((H ⊗ H) ⊗ X) ⊗≫ H ◁ Δ[H] ▷ X ⊗≫ (Δ[H] ▷ (H ⊗ (H ⊗ X)) ≫ (H ⊗ H) ◁ (H ◁ a)) ⊗≫
        H ◁ (β_ H H).hom ▷ X ⊗≫ μ[H] ▷ (H ⊗ X) ≫ H ◁ a := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, diagonal, spread, tensorHom_def μ a, tensorμ]
      monoidal

/-- The endomorphism of an action has the inverse `h ⊗ x ↦ h₁ ⊗ 𝒮(h₂) x`. -/
theorem spread_antipode (h1 : η ▷ X ≫ a = (λ_ X).hom) :
    spread a ≫ spread (𝒮 ▷ X ≫ a) = 𝟙 _ ∧ spread (𝒮 ▷ X ≫ a) ≫ spread a = 𝟙 _ := by
  have e : spread (ε ▷ X ≫ (λ_ X).hom) = 𝟙 (H ⊗ X) := by
    calc _ = (Δ ≫ H ◁ ε) ▷ X ⊗≫ 𝟙 _ := by
          rw [spread]
          monoidal
      _ = _ := by
        rw [ComonObj.comul_counit]
        monoidal
  constructor
  · rw [spread_comp, ← e]
    congr 1
    calc _ = Δ ▷ X ≫ 𝒮 ▷ H ▷ X ≫ (α_ H H X).hom ≫ H ◁ a ≫ a := by
          rw [whisker_exchange_assoc]
          monoidal
      _ = (Δ ≫ 𝒮 ▷ H ≫ μ) ▷ X ≫ a := by
        rw [← ha]
        monoidal
      _ = _ := by
        rw [HopfObj.antipode_left, comp_whiskerRight_assoc, h1]
  · rw [spread_comp, ← e]
    congr 1
    calc _ = Δ ▷ X ≫ (H ◁ 𝒮) ▷ X ≫ (α_ H H X).hom ≫ H ◁ a ≫ a := by monoidal
      _ = (Δ ≫ H ◁ 𝒮 ≫ μ) ▷ X ≫ a := by
        rw [← ha]
        monoidal
      _ = _ := by
        rw [HopfObj.antipode_right, comp_whiskerRight_assoc, h1]

end Spread

variable (H D : C) [HopfObj H]

/-- The morphism `x ⊗ y ↦ 𝒮(y) x`. -/
def turn : H ⊗ H ⟶ H := H ◁ 𝒮 ≫ (β_ H H).hom ≫ μ

variable [ExactPairing D H]

/-- The action `(y φ)(x) = φ(𝒮(y) x)` of `H` on its dual. -/
def act : H ⊗ D ⟶ D :=
  tensorLeftHomEquiv _ D H _ ((α_ H H D).inv ≫ turn H ▷ D ≫ ε_ D H) ≫ (ρ_ D).hom

/-- The values of `y φ`. -/
theorem act_evaluation : H ◁ act H D ≫ ε_ D H = (α_ H H D).inv ≫ turn H ▷ D ≫ ε_ D H := by
  have h := (tensorLeftHomEquiv _ D H _).symm_apply_apply ((α_ H H D).inv ≫ turn H ▷ D ≫ ε_ D H)
  rw [← h, act]
  change _ = H ◁ _ ≫ _
  monoidal

/-- The action respects products. -/
theorem mul_act : μ ▷ D ≫ act H D = (α_ H H D).hom ≫ H ◁ act H D ≫ act H D := by
  have h : H ◁ μ ≫ turn H = (α_ H H H).inv ≫ turn H ▷ H ≫ turn H := by
    calc _ = H ◁ (𝒮 ⊗ₘ 𝒮) ≫ (H ◁ (β_ H H).hom ≫ (β_ H (H ⊗ H)).hom ≫ (α_ H H H).hom) ≫
          H ◁ μ ≫ μ := by
          rw [turn, ← whiskerLeft_comp_assoc, HopfObj.mul_antipode]
          simp only [whiskerLeft_comp, Category.assoc]
          rw [BraidedCategory.braiding_naturality_right_assoc, MonObj.mul_assoc]
      _ = _ := by
        rw [braiding_reverse]
        simp only [turn, comp_whiskerRight, Category.assoc, tensorHom_def, whiskerLeft_comp]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
          BraidedCategory.braiding_naturality_left_assoc μ H]
        monoidal
  refine eq_of_evaluation (H := H) ?_
  calc _ = (α_ H (H ⊗ H) D).inv ≫ (H ◁ μ ≫ turn H) ▷ D ≫ ε_ D H := by
        rw [whiskerLeft_comp_assoc, act_evaluation]
        monoidal
    _ = 𝟙 _ ⊗≫ turn H ▷ (H ⊗ D) ≫ H ◁ act H D ≫ ε_ D H := by
      rw [h, act_evaluation]
      monoidal
    _ = H ◁ (α_ H H D).hom ≫ H ◁ H ◁ act H D ≫ (α_ H H D).inv ≫ turn H ▷ D ≫ ε_ D H := by
      rw [← whisker_exchange_assoc]
      monoidal
    _ = _ := by
      rw [← act_evaluation]
      monoidal

/-- The unit acts trivially. -/
theorem one_act : η ▷ D ≫ act H D = (λ_ D).hom := by
  have h : H ◁ η ≫ turn H = (ρ_ H).hom := by
    rw [turn, ← whiskerLeft_comp_assoc, HopfObj.one_antipode,
      BraidedCategory.braiding_naturality_right_assoc, MonObj.one_mul, braiding_leftUnitor]
  refine eq_of_evaluation (H := H) ?_
  calc _ = (α_ H (𝟙_ C) D).inv ≫ (H ◁ η ≫ turn H) ▷ D ≫ ε_ D H := by
        rw [whiskerLeft_comp_assoc, act_evaluation]
        monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- `h ⊗ y φ = 𝒮(y) h ⊗ φ` for the coevaluation `h ⊗ φ`. -/
theorem coevaluation_act : H ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ H H D).inv ≫ (β_ H H).hom ▷ D ≫
      (α_ H H D).hom ≫ H ◁ act H D =
    H ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ H H D).inv ≫ (𝒮 ▷ H ≫ μ) ▷ D := by
  have h : (λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom ≫ D ◁ turn H =
      (ρ_ H).inv ≫ H ◁ η_ D H ≫ (α_ H D H).inv ≫ act H D ▷ H := by
    refine (tensorLeftHomEquiv _ D H _).symm.injective
      (((tensorLeftHomEquiv _ D H _).symm_apply_apply (turn H)).trans ?_)
    change turn H = H ◁ _ ≫ _
    symm
    calc _ = (H ◁ (ρ_ H).inv ≫ H ◁ H ◁ η_ D H) ⊗≫ (H ◁ act H D ≫ ε_ D H) ▷ H ≫ (λ_ H).hom := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((H ⊗ H) ◁ η_ D H ≫ turn H ▷ (D ⊗ H)) ⊗≫ ε_ D H ▷ H ≫ (λ_ H).hom := by
        rw [act_evaluation]
        monoidal
      _ = turn H ⊗≫ (H ◁ η_ D H ⊗≫ ε_ D H ▷ H) ≫ (λ_ H).hom := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  have h1 : (η_ D H ▷ H ≫ (α_ D H H).hom) ≫ (β_ D (H ⊗ H)).hom ≫ (β_ H H).hom ▷ D =
      (λ_ H).hom ≫ (ρ_ H).inv ≫ H ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ H H D).inv := by
    rw [← BraidedCategory.braiding_naturality_right, ← cancel_mono (α_ H H D).hom]
    simp only [Category.assoc]
    rw [braiding_reverse, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
    simp
  rw [← cancel_epi (ρ_ H).inv]
  calc _ = ((ρ_ H).inv ≫ H ◁ η_ D H ≫ (α_ H D H).inv ≫ act H D ▷ H) ≫ (β_ D H).hom := by
        simp only [Category.assoc]
        rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
        simp
    _ = (λ_ H).inv ≫ ((η_ D H ▷ H ≫ (α_ D H H).hom) ≫ (β_ D (H ⊗ H)).hom ≫ (β_ H H).hom ▷ D) ≫
        (𝒮 ▷ H ≫ μ) ▷ D := by
      rw [← h, turn]
      simp only [Category.assoc]
      rw [BraidedCategory.braiding_naturality_right,
        BraidedCategory.braiding_naturality_right_assoc]
      simp
    _ = _ := by
      rw [h1]
      simp

/-- The coevaluation is invariant under the diagonal action. -/
theorem coevaluation_diagonal : H ◁ (η_ D H ≫ (β_ D H).hom) ≫ diagonal (act H D) =
    (ρ_ H).hom ≫ ε ≫ η_ D H ≫ (β_ D H).hom := by
  have e : H ◁ ((α_ H H D).inv ≫ (𝒮 ▷ H ≫ μ) ▷ D) ≫ (α_ H H D).inv ≫ μ ▷ D =
      (α_ H H (H ⊗ D)).inv ≫ (H ◁ 𝒮 ≫ μ) ▷ (H ⊗ D) ≫ (α_ H H D).inv ≫ μ ▷ D := by
    symm
    calc _ = (α_ H H (H ⊗ D)).inv ≫ (H ◁ 𝒮) ▷ (H ⊗ D) ≫ (α_ (H ⊗ H) H D).inv ≫
          (μ ▷ H ≫ μ) ▷ D := by monoidal
      _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal
  calc _ = Δ ▷ 𝟙_ C ≫ (α_ H H (𝟙_ C)).hom ≫ H ◁ (H ◁ (η_ D H ≫ (β_ D H).hom) ≫
        (α_ H H D).inv ≫ (β_ H H).hom ▷ D ≫ (α_ H H D).hom ≫ H ◁ act H D) ≫ (α_ H H D).inv ≫
        μ ▷ D := by
        rw [diagonal, whisker_exchange_assoc, tensorμ, tensorHom_def']
        monoidal
    _ = Δ ▷ 𝟙_ C ≫ (H ⊗ H) ◁ (η_ D H ≫ (β_ D H).hom) ≫ (H ◁ 𝒮 ≫ μ) ▷ (H ⊗ D) ≫
        (α_ H H D).inv ≫ μ ▷ D := by
        rw [coevaluation_act, whiskerLeft_comp_assoc, e]
        monoidal
    _ = (Δ ≫ H ◁ 𝒮 ≫ μ) ▷ 𝟙_ C ≫ H ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ H H D).inv ≫ μ ▷ D := by
      rw [whisker_exchange_assoc]
      simp only [comp_whiskerRight, Category.assoc]
    _ = (ρ_ H).hom ≫ ε ≫ (λ_ _).inv ≫ 𝟙_ C ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ _ H D).inv ≫
        (η ▷ H ≫ μ) ▷ D := by
      rw [HopfObj.antipode_right, comp_whiskerRight_assoc, ← whisker_exchange_assoc]
      monoidal
    _ = _ := by
      rw [MonObj.one_mul]
      monoidal

omit [ExactPairing D H] in
/-- `𝒮(y) x` with its two parts exchanged. -/
theorem antipode_mul_comul : (𝒮 ▷ H ≫ μ) ≫ Δ[H] ≫ (β_ H H).hom =
    (Δ[H] ⊗ₘ (Δ[H] ≫ (β_ H H).hom)) ≫ tensorμ H H H H ≫ ((𝒮 ▷ H ≫ μ) ⊗ₘ (𝒮 ▷ H ≫ μ)) := by
  have h1 : 𝒮 ≫ Δ[H] ≫ (β_ H H).hom = Δ[H] ≫ (𝒮 ⊗ₘ 𝒮) := by
    rw [reassoc_of% HopfObj.antipode_comul, BraidedCategory.braiding_naturality,
      SymmetricCategory.symmetry_assoc]
  have h2 : μ ≫ Δ[H] ≫ (β_ H H).hom = ((Δ[H] ≫ (β_ H H).hom) ⊗ₘ (Δ[H] ≫ (β_ H H).hom)) ≫
      tensorμ H H H H ≫ (μ ⊗ₘ μ) := by
    rw [BimonObj.mul_comul_assoc, BraidedCategory.braiding_naturality,
      SymmetricCategory.tensorμ_braid_swap_assoc, tensorHom_comp_tensorHom_assoc]
  have h3 := tensorμ_natural (𝒮 : H ⟶ H) (𝒮 : H ⟶ H) (𝟙 H) (𝟙 H)
  rw [Category.assoc, h2, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h1, Category.id_comp,
    ← Category.comp_id (Δ[H] ≫ (β_ H H).hom), ← tensorHom_comp_tensorHom_assoc, ← id_tensorHom_id,
    reassoc_of% h3, tensorHom_comp_tensorHom]
  simp

omit [ExactPairing D H] in
theorem turn_comul : turn H ≫ Δ[H] ≫ (β_ H H).hom =
    H ◁ Δ[H] ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
      H ◁ ((Δ[H] ≫ (β_ H H).hom) ▷ H ≫ (α_ H H H).hom ≫ H ◁ turn H) ≫
      (α_ H H H).inv ≫ (𝒮 ▷ H ≫ μ) ▷ H := by
  have h1 : turn H = (β_ H H).hom ≫ 𝒮 ▷ H ≫ μ := by
    rw [turn, BraidedCategory.braiding_naturality_right_assoc]
  have h2 (c : H ⟶ H ⊗ H) : c ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom =
      (β_ H H).hom ≫ H ◁ c ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom]
    simp [← comp_whiskerRight_assoc]
  have h3 : (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom =
      (β_ H (H ⊗ H)).hom ≫ (α_ H H H).hom := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp
  have h4 := antipode_mul_comul H
  rw [h1, Category.assoc, h4]
  generalize (𝒮 ▷ H ≫ μ : H ⊗ H ⟶ H) = q
  generalize Δ[H] ≫ (β_ H H).hom = c at h2 ⊢
  symm
  calc _ = H ◁ Δ[H] ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        H ◁ ((c ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom) ≫ H ◁ q) ≫ (α_ H H H).inv ≫ q ▷ H := by
        monoidal
    _ = H ◁ Δ[H] ≫ ((α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom) ≫
        H ◁ (H ◁ c ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫ H ◁ q) ≫
        (α_ H H H).inv ≫ q ▷ H := by
      rw [h2]
      monoidal
    _ = _ := by
      rw [h3]
      simp only [Category.assoc]
      rw [BraidedCategory.braiding_naturality_right_assoc, tensorHom_def Δ[H] c,
        tensorHom_def' q q, tensorμ]
      monoidal

omit [HopfObj H] in
theorem evaluation_pass (X : C) : H ◁ (β_ X D).hom ≫ (α_ H D X).inv ≫ ε_ D H ▷ X ≫ (λ_ X).hom =
    (α_ H X D).inv ≫ (β_ H X).hom ▷ D ≫ (α_ X H D).hom ≫ X ◁ ε_ D H ≫ (ρ_ X).hom := by
  rw [← braiding_leftUnitor, BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The coaction `φ ↦ φ₀ ⊗ φ₁` of `H` on its dual, `φ₀(x) φ₁ = φ(x₁) x₂`. -/
def coact : D ⟶ D ⊗ H :=
  tensorLeftHomEquiv _ D H _
    ((Δ[H] ≫ (β_ H H).hom) ▷ D ≫ (α_ H H D).hom ≫ H ◁ ε_ D H ≫ (ρ_ H).hom)

/-- The values of the coaction. -/
theorem coact_evaluation : H ◁ coact H D ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom =
    (Δ[H] ≫ (β_ H H).hom) ▷ D ≫ (α_ H H D).hom ≫ H ◁ ε_ D H ≫ (ρ_ H).hom :=
  (tensorLeftHomEquiv _ D H _).symm_apply_apply _

/-- The coaction of `y φ`: `y φ₀ ⊗ φ₁ = (y₂ φ)₀ ⊗ 𝒮(y₁) (y₂ φ)₁`. -/
theorem coact_act : H ◁ coact H D ≫ (α_ H D H).inv ≫ act H D ▷ H =
    Δ ▷ D ≫ (α_ H H D).hom ≫ H ◁ (act H D ≫ coact H D) ≫ (α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫
      (α_ D H H).hom ≫ D ◁ (𝒮 ▷ H ≫ μ) := by
  refine (tensorLeftHomEquiv _ D H _).symm.injective ?_
  change H ◁ _ ≫ _ = H ◁ _ ≫ _
  have h := turn_comul H
  generalize (𝒮 ▷ H ≫ μ : H ⊗ H ⟶ H) = q at h ⊢
  symm
  calc _ = H ◁ (Δ ▷ D ≫ (α_ H H D).hom ≫ H ◁ (act H D ≫ coact H D) ≫ (α_ H D H).inv ≫
        (β_ H D).hom ▷ H) ⊗≫ ((H ⊗ D) ◁ q ≫ ε_ D H ▷ H) ≫ (λ_ H).hom := by monoidal
    _ = H ◁ (Δ ▷ D ≫ (α_ H H D).hom ≫ H ◁ (act H D ≫ coact H D)) ⊗≫
        (H ◁ (β_ H D).hom ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom) ▷ H ⊗≫ q := by
      rw [whisker_exchange]
      monoidal
    _ = H ◁ (Δ ▷ D ≫ (α_ H H D).hom) ⊗≫ ((H ⊗ H) ◁ (act H D ≫ coact H D) ≫
        (β_ H H).hom ▷ (D ⊗ H)) ⊗≫ (H ◁ ε_ D H) ▷ H ⊗≫ q := by
      rw [evaluation_pass]
      monoidal
    _ = H ◁ (Δ ▷ D ≫ (α_ H H D).hom) ⊗≫ (β_ H H).hom ▷ (H ⊗ D) ⊗≫ H ◁ (H ◁ act H D ≫
        H ◁ coact H D ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom) ≫ q := by
      rw [whisker_exchange]
      monoidal
    _ = H ◁ (Δ ▷ D ≫ (α_ H H D).hom) ⊗≫ (β_ H H).hom ▷ (H ⊗ D) ⊗≫
        H ◁ ((Δ[H] ≫ (β_ H H).hom) ▷ (H ⊗ D) ⊗≫ H ◁ (H ◁ act H D ≫ ε_ D H) ≫ (ρ_ H).hom) ≫
        q := by
      rw [coact_evaluation, whisker_exchange_assoc]
      monoidal
    _ = H ◁ (Δ ▷ D ≫ (α_ H H D).hom) ⊗≫ (β_ H H).hom ▷ (H ⊗ D) ⊗≫
        H ◁ ((Δ[H] ≫ (β_ H H).hom) ▷ (H ⊗ D) ⊗≫ H ◁ turn H ▷ D) ⊗≫
        ((H ⊗ H) ◁ ε_ D H ≫ q ▷ 𝟙_ C) ≫ (ρ_ H).hom := by
      rw [act_evaluation]
      monoidal
    _ = (α_ H H D).inv ≫ (turn H ≫ Δ[H] ≫ (β_ H H).hom) ▷ D ≫ (α_ H H D).hom ≫ H ◁ ε_ D H ≫
        (ρ_ H).hom := by
      rw [whisker_exchange, h]
      monoidal
    _ = (α_ H H D).inv ≫ (turn H ▷ D ≫ H ◁ coact H D) ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫
        (λ_ H).hom := by
      rw [Category.assoc, coact_evaluation]
      monoidal
    _ = H ◁ H ◁ coact H D ⊗≫ (H ◁ act H D ≫ ε_ D H) ▷ H ≫ (λ_ H).hom := by
      rw [← whisker_exchange, act_evaluation]
      monoidal
    _ = _ := by monoidal

/-- The coaction on the coevaluation `h ⊗ φ` is `h₁ ⊗ φ ⊗ h₂`. -/
theorem coevaluation_coact : (η_ D H ≫ (β_ D H).hom) ≫ H ◁ coact H D =
    η_ D H ≫ D ◁ Δ[H] ≫ (α_ D H H).inv ≫ (β_ D H).hom ▷ H ≫ (α_ H D H).hom := by
  have h : η_ D H ≫ coact H D ▷ H ≫ (α_ D H H).hom = η_ D H ≫ D ◁ (Δ[H] ≫ (β_ H H).hom) := by
    refine (tensorLeftHomEquiv _ D H _).symm.injective ?_
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft]
    change H ◁ _ ≫ _ = _
    calc _ = H ◁ η_ D H ⊗≫ (H ◁ coact H D ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom) ▷ H := by
          monoidal
      _ = 𝟙 (H ⊗ 𝟙_ C) ⊗≫ (H ◁ η_ D H ≫ (Δ[H] ≫ (β_ H H).hom) ▷ (D ⊗ H)) ⊗≫
          H ◁ ε_ D H ▷ H ⊗≫ 𝟙 (H ⊗ H) := by
        rw [coact_evaluation]
        monoidal
      _ = (ρ_ H).hom ≫ (Δ[H] ≫ (β_ H H).hom) ⊗≫ H ◁ (H ◁ η_ D H ⊗≫ ε_ D H ▷ H) ⊗≫
          𝟙 (H ⊗ H) := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_left,
    BraidedCategory.braiding_tensor_left_hom, reassoc_of% h, ← whiskerLeft_comp_assoc]
  simp

end Supplements.DualAction
