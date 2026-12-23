/-
A projector onto the left cointegrals of a Hopf object.
-/
import Canon.Lemmas.Supplements.Kuperberg.DualAction

/-!
# The projector onto the left cointegrals

Let `H` be a Hopf object of a symmetric monoidal category with the dual object `D`, and let `h ⊗ φ`
be its coevaluation, in Sweedler notation. The endomorphism `P x = h₁ φ(𝒮²(h₂) x)` of `H` takes its
values in the left cointegrals, `y (P x) = ε(y) P x`, and fixes all of them. So it is a projector.
It is also a right integral, `P x₁ ⊗ x₂ = P x ⊗ 1`, and the trace of `𝒮` after `P` is `1`.

## Main definitions

* `Supplements.IntegralProjector.leftTrace`: the trace over the first factor.
* `Supplements.IntegralProjector.tensor`: the tensor `h₁ ⊗ 𝒮(h₂) φ`, which is `P` with its
  argument turned into a factor `D`.
* `Supplements.IntegralProjector.projector`: the projector `P`.

## Main results

* `Supplements.IntegralProjector.mul_projector`, `Supplements.IntegralProjector.comp_projector`:
  the image of `P` consists of all left cointegrals.
* `Supplements.IntegralProjector.comul_projector`: `P` is a right integral.
* `Supplements.IntegralProjector.trace_projector`: the trace of `𝒮` after `P`.
* `Supplements.IntegralProjector.projector_eq`: the projector is a trace.
-/

open CategoryTheory MonoidalCategory Supplements.DualAction
open scoped MonObj ComonObj HopfObj

universe v u

namespace Supplements.IntegralProjector

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (H D : C)
  [ExactPairing D H]

section Trace

variable {A B B' : C}

/-- The trace over the first factor. -/
def leftTrace (f : H ⊗ A ⟶ H ⊗ B) : A ⟶ B :=
  (λ_ A).inv ≫ η_ D H ▷ A ≫ (α_ D H A).hom ≫ D ◁ f ≫ (α_ D H B).inv ≫
    ((β_ D H).hom ≫ ε_ D H) ▷ B ≫ (λ_ B).hom

/-- A morphism on the second factor can be applied after the trace. -/
theorem leftTrace_comp (f : H ⊗ A ⟶ H ⊗ B) (g : B ⟶ B') :
    leftTrace H D f ≫ g = leftTrace H D (f ≫ H ◁ g) := by
  simp only [leftTrace, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  simp

/-- The trace is cyclic. -/
theorem leftTrace_whiskerRight (s : H ⟶ H) (f : H ⊗ A ⟶ H ⊗ B) :
    leftTrace H D (s ▷ A ≫ f) = leftTrace H D (f ≫ s ▷ B) := by
  obtain ⟨t, h1, h2⟩ : ∃ t : D ⟶ D, η_ D H ≫ t ▷ H = η_ D H ≫ D ◁ s ∧
      H ◁ t ≫ ε_ D H = s ▷ D ≫ ε_ D H :=
    let : HasLeftDual H := ⟨D⟩
    ⟨ᘁs, coevaluation_comp_leftAdjointMate s, leftAdjointMate_comp_evaluation s⟩
  have h3 : t ▷ H ≫ (β_ D H).hom ≫ ε_ D H = D ◁ s ≫ (β_ D H).hom ≫ ε_ D H := by
    rw [BraidedCategory.braiding_naturality_left_assoc, h2,
      BraidedCategory.braiding_naturality_right_assoc]
  calc _ = (λ_ A).inv ≫ (η_ D H ≫ D ◁ s) ▷ A ≫ (α_ D H A).hom ≫ D ◁ f ≫ (α_ D H B).inv ≫
        ((β_ D H).hom ≫ ε_ D H) ▷ B ≫ (λ_ B).hom := by
        rw [leftTrace]
        monoidal
    _ = (λ_ A).inv ≫ η_ D H ▷ A ≫ (α_ D H A).hom ≫ (t ▷ (H ⊗ A) ≫ D ◁ f) ≫
        (α_ D H B).inv ≫ ((β_ D H).hom ≫ ε_ D H) ▷ B ≫ (λ_ B).hom := by
      rw [← h1]
      monoidal
    _ = (λ_ A).inv ≫ η_ D H ▷ A ≫ (α_ D H A).hom ≫ D ◁ f ≫ (α_ D H B).inv ≫
        (t ▷ H ≫ (β_ D H).hom ≫ ε_ D H) ▷ B ≫ (λ_ B).hom := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [h3, leftTrace]
      monoidal

end Trace

variable [HopfObj H]

/-- The tensor `h₁ ⊗ 𝒮(h₂) φ` for the coevaluation `h ⊗ φ`. -/
def tensor : 𝟙_ C ⟶ H ⊗ D :=
  (η_ D H ≫ (β_ D H).hom) ≫ spread (𝒮 ▷ D ≫ act H D)

/-- The tensor is carried to the coevaluation. -/
theorem tensor_spread : tensor H D ≫ spread (act H D) = η_ D H ≫ (β_ D H).hom := by
  rw [tensor, Category.assoc, (spread_antipode (mul_act H D) (one_act H D)).2,
    Category.comp_id]

/-- The factor `H` of the tensor is a left cointegral. -/
theorem mul_tensor : H ◁ tensor H D ≫ (α_ H H D).inv ≫ μ ▷ D =
    (ρ_ H).hom ≫ ε ≫ tensor H D := by
  have h := (spread_antipode (mul_act H D) (one_act H D)).1
  have : Mono (spread (act H D)) := mono_of_mono_fac h
  rw [← cancel_mono (spread (act H D))]
  simp only [Category.assoc]
  rw [mul_spread (mul_act H D), Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    tensor_spread, coevaluation_diagonal]

/-- The factor `D` of the tensor is a right integral. -/
theorem tensor_coact : tensor H D ≫ H ◁ coact H D =
    tensor H D ≫ H ◁ ((ρ_ D).inv ≫ D ◁ η) := by
  have h := (spread_antipode (mul_act H D) (one_act H D)).1
  have : Mono (spread (act H D) ▷ H) := mono_of_mono_fac (h := 𝟙 _) (by
    rw [← comp_whiskerRight, h, id_whiskerRight])
  rw [← cancel_mono ((α_ H D H).inv ≫ spread (act H D) ▷ H ≫ (α_ H D H).hom)]
  have e1 : (β_ D H).hom ≫ Δ ▷ D ≫ (α_ H H D).hom ≫ H ◁ (β_ H D).hom =
      D ◁ Δ ≫ (α_ D H H).inv ≫ (β_ D H).hom ▷ H ≫ (α_ H D H).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_tensor_right_hom]
    simp [← whiskerLeft_comp]
  have e2 {X Y X' Y' : C} (k : X ⊗ Y ⟶ X' ⊗ Y') : k ≫ X' ◁ ((ρ_ Y').inv ≫ Y' ◁ η[H]) =
      X ◁ ((ρ_ Y).inv ≫ Y ◁ η[H]) ≫ (α_ X Y H).inv ≫ k ▷ H ≫ (α_ X' Y' H).hom := by
    calc _ = (ρ_ (X ⊗ Y)).inv ≫ (k ▷ 𝟙_ C ≫ (X' ⊗ Y') ◁ η[H]) ≫ (α_ X' Y' H).hom := by monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  calc _ = tensor H D ≫ (H ◁ coact H D ≫ Δ ▷ (D ⊗ H)) ≫ (α_ H H (D ⊗ H)).hom ≫
        H ◁ ((α_ H D H).inv ≫ act H D ▷ H) := by
        rw [spread]
        monoidal
    _ = tensor H D ≫ Δ ▷ D ≫ (α_ H H D).hom ≫
        H ◁ (H ◁ coact H D ≫ (α_ H D H).inv ≫ act H D ▷ H) := by
      rw [whisker_exchange]
      monoidal
    _ = tensor H D ≫ (Δ ≫ H ◁ Δ) ▷ D ⊗≫ H ◁ (H ◁ (act H D ≫ coact H D) ≫
        (α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫ (α_ D H H).hom ≫ D ◁ (𝒮 ▷ H ≫ μ)) := by
      rw [coact_act]
      monoidal
    _ = tensor H D ≫ Δ ▷ D ⊗≫ (Δ ▷ (H ⊗ D) ≫ (H ⊗ H) ◁ act H D) ⊗≫
        H ◁ (H ◁ coact H D ≫ (α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫ (α_ D H H).hom ≫
          D ◁ (𝒮 ▷ H ≫ μ)) := by
      rw [ComonObj.comul_assoc]
      monoidal
    _ = (tensor H D ≫ spread (act H D)) ≫ (Δ ▷ D ≫ (H ⊗ H) ◁ coact H D) ⊗≫
        H ◁ ((α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫ (α_ D H H).hom ≫ D ◁ (𝒮 ▷ H ≫ μ)) := by
      rw [← whisker_exchange, spread]
      monoidal
    _ = ((η_ D H ≫ (β_ D H).hom) ≫ H ◁ coact H D) ≫ Δ ▷ (D ⊗ H) ⊗≫
        H ◁ ((α_ H D H).inv ≫ (β_ H D).hom ▷ H ≫ (α_ D H H).hom ≫ D ◁ (𝒮 ▷ H ≫ μ)) := by
      rw [← whisker_exchange, tensor_spread]
      monoidal
    _ = η_ D H ≫ D ◁ Δ[H] ≫ (α_ D H H).inv ≫ ((β_ D H).hom ≫ Δ ▷ D ≫ (α_ H H D).hom ≫
        H ◁ (β_ H D).hom) ▷ H ⊗≫ H ◁ D ◁ (𝒮 ▷ H ≫ μ) := by
      rw [coevaluation_coact]
      monoidal
    _ = η_ D H ≫ D ◁ (Δ[H] ≫ Δ ▷ H ≫ (α_ H H H).hom) ≫ (α_ D H (H ⊗ H)).inv ≫
        ((β_ D H).hom ▷ (H ⊗ H) ≫ (H ⊗ D) ◁ (𝒮 ▷ H ≫ μ)) ≫ (α_ H D H).hom := by
      rw [e1]
      monoidal
    _ = η_ D H ≫ D ◁ (Δ[H] ≫ H ◁ (Δ ≫ 𝒮 ▷ H ≫ μ)) ≫ (α_ D H H).inv ≫ (β_ D H).hom ▷ H ≫
        (α_ H D H).hom := by
      rw [← whisker_exchange, ← ComonObj.comul_assoc]
      monoidal
    _ = η_ D H ≫ D ◁ ((ρ_ H).inv ≫ H ◁ η) ≫ (α_ D H H).inv ≫ (β_ D H).hom ▷ H ≫
        (α_ H D H).hom := by
      rw [HopfObj.antipode_left, whiskerLeft_comp H, ComonObj.comul_counit_assoc]
    _ = (tensor H D ≫ spread (act H D)) ≫ H ◁ ((ρ_ D).inv ≫ D ◁ η) := by
      rw [tensor_spread, Category.assoc, e2]
    _ = _ := by
      rw [Category.assoc, Category.assoc, e2]

/-- The projector `P x = h₁ φ(𝒮²(h₂) x)`. -/
def projector : H ⟶ H :=
  (λ_ H).inv ≫ tensor H D ▷ H ≫ (α_ H D H).hom ≫ H ◁ ((β_ D H).hom ≫ ε_ D H) ≫
    (ρ_ H).hom

/-- The values of the projector are left cointegrals: `y (P x) = ε(y) P x`. -/
theorem mul_projector : H ◁ projector H D ≫ μ = ε ▷ H ≫ (λ_ H).hom ≫ projector H D := by
  calc _ = H ◁ (λ_ H).inv ≫ H ◁ tensor H D ▷ H ⊗≫
        ((H ⊗ H) ◁ ((β_ D H).hom ≫ ε_ D H) ≫ μ ▷ 𝟙_ C) ≫ (ρ_ H).hom := by
        rw [projector]
        monoidal
    _ = H ◁ (λ_ H).inv ⊗≫ (H ◁ tensor H D ≫ (α_ H H D).inv ≫ μ ▷ D) ▷ H ⊗≫
        H ◁ ((β_ D H).hom ≫ ε_ D H) ≫ (ρ_ H).hom := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [mul_tensor, projector]
      monoidal

/-- The projector is a right integral: `P x₁ ⊗ x₂ = P x ⊗ 1`. -/
theorem comul_projector : Δ ≫ projector H D ▷ H = projector H D ≫ (ρ_ H).inv ≫ H ◁ η := by
  have h := coact_evaluation H D
  have e : D ◁ Δ[H] ≫ (α_ D H H).inv ≫ ((β_ D H).hom ≫ ε_ D H) ▷ H ≫ (λ_ H).hom =
      coact H D ▷ H ≫ (β_ (D ⊗ H) H).hom ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom := by
    rw [BraidedCategory.braiding_naturality_left_assoc, h,
      ← BraidedCategory.braiding_naturality_right_assoc, whiskerLeft_comp_assoc]
    have h1 := braiding_reverse D H H
    rw [reassoc_of% h1, ← BraidedCategory.braiding_naturality_left_assoc (ε_ D H),
      braiding_rightUnitor]
    simp
  calc _ = (λ_ H).inv ≫ (𝟙_ C ◁ Δ[H] ≫ tensor H D ▷ (H ⊗ H)) ⊗≫
        H ◁ (((β_ D H).hom ≫ ε_ D H) ▷ H ≫ (λ_ H).hom) := by
        rw [projector]
        monoidal
    _ = (λ_ H).inv ≫ tensor H D ▷ H ≫ (α_ H D H).hom ≫ H ◁ (D ◁ Δ[H] ≫ (α_ D H H).inv ≫
        ((β_ D H).hom ≫ ε_ D H) ▷ H ≫ (λ_ H).hom) := by
      rw [whisker_exchange]
      monoidal
    _ = (λ_ H).inv ≫ (tensor H D ≫ H ◁ coact H D) ▷ H ≫ (α_ H (D ⊗ H) H).hom ≫
        H ◁ ((β_ (D ⊗ H) H).hom ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom) := by
      rw [e]
      monoidal
    _ = (λ_ H).inv ≫ tensor H D ▷ H ≫ (α_ H D H).hom ≫ H ◁ (((ρ_ D).inv ≫ D ◁ η) ▷ H ≫
        (β_ (D ⊗ H) H).hom ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom) := by
      rw [tensor_coact]
      monoidal
    _ = _ := by
      have e3 : H ◁ ((ρ_ D).inv ≫ D ◁ η[H]) ≫ (α_ H D H).inv ≫ ε_ D H ▷ H ≫ (λ_ H).hom =
          ε_ D H ≫ η := by
        calc _ = (ρ_ _).inv ≫ ((H ⊗ D) ◁ η[H] ≫ ε_ D H ▷ H) ≫ (λ_ H).hom := by monoidal
          _ = _ := by
            rw [whisker_exchange]
            monoidal
      rw [BraidedCategory.braiding_naturality_left_assoc, e3, projector]
      monoidal

variable {H} in
omit [ExactPairing D H] in
/-- `𝒮(y) g = ε(y) g` for a left cointegral `g`. -/
theorem turn_cointegral {X : C} {g : X ⟶ H} (hg : H ◁ g ≫ μ = ε ▷ X ≫ (λ_ X).hom ≫ g) :
    g ▷ H ≫ turn H = X ◁ ε ≫ (ρ_ X).hom ≫ g := by
  rw [turn, ← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left_assoc, hg,
    ← BraidedCategory.braiding_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    HopfObj.antipode_counit, ← Category.assoc (β_ X _).hom, braiding_leftUnitor]

/-- The projector fixes every left cointegral. -/
theorem comp_projector {X : C} {g : X ⟶ H} (hg : H ◁ g ≫ μ = ε ▷ X ≫ (λ_ X).hom ≫ g) :
    g ≫ projector H D = g := by
  have h := act_evaluation H D
  have e1 : (𝒮 ▷ D ≫ act H D) ▷ X ≫ D ◁ g ≫ (β_ D H).hom ≫ ε_ D H =
      (ε ▷ D ≫ (λ_ D).hom) ▷ X ≫ D ◁ g ≫ (β_ D H).hom ≫ ε_ D H := by
    calc _ = (𝒮 ▷ D) ▷ X ≫ (β_ (H ⊗ D) X).hom ≫ (α_ X H D).inv ≫
          (g ▷ H ≫ turn H) ▷ D ≫ ε_ D H := by
          rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc,
            BraidedCategory.braiding_naturality_left_assoc,
            BraidedCategory.braiding_naturality_right_assoc]
          rw [comp_whiskerRight_assoc, h]
          monoidal
      _ = (𝒮 ▷ D) ▷ X ≫ (β_ (H ⊗ D) X).hom ≫ X ◁ (ε ▷ D ≫ (λ_ D).hom) ≫ g ▷ D ≫ ε_ D H := by
          rw [turn_cointegral hg]
          monoidal
      _ = _ := by
        rw [← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, HopfObj.antipode_counit,
          BraidedCategory.braiding_naturality_right_assoc]
  have e2 : (η_ D H ≫ (β_ D H).hom) ▷ H ≫ (α_ H D H).hom ≫ H ◁ ((β_ D H).hom ≫ ε_ D H) =
      (λ_ H).hom ≫ (ρ_ H).inv := by
    have h1 : (η_ D H ≫ (β_ H D).inv) ▷ H ≫ (α_ H D H).hom ≫ H ◁ ((β_ D H).hom ≫ ε_ D H) =
        (λ_ H).hom ≫ (ρ_ H).inv := (BraidedCategory.exactPairing_swap D H).evaluation_coevaluation'
    rwa [← SymmetricCategory.braiding_swap_eq_inv_braiding H D] at h1
  calc _ = (λ_ X).inv ≫ (𝟙_ C ◁ g ≫ tensor H D ▷ H) ≫ (α_ H D H).hom ≫
        H ◁ ((β_ D H).hom ≫ ε_ D H) ≫ (ρ_ H).hom := by
        rw [projector]
        monoidal
    _ = (λ_ X).inv ≫ (η_ D H ≫ (β_ D H).hom) ▷ X ≫ Δ ▷ D ▷ X ⊗≫
        H ◁ ((𝒮 ▷ D ≫ act H D) ▷ X ≫ D ◁ g ≫ (β_ D H).hom ≫ ε_ D H) ≫ (ρ_ H).hom := by
      rw [whisker_exchange, tensor, spread]
      monoidal
    _ = (λ_ X).inv ≫ (η_ D H ≫ (β_ D H).hom) ▷ X ≫ (Δ ≫ H ◁ ε) ▷ D ▷ X ⊗≫
        H ◁ (D ◁ g ≫ (β_ D H).hom ≫ ε_ D H) ≫ (ρ_ H).hom := by
      rw [e1]
      monoidal
    _ = (λ_ X).inv ≫ ((η_ D H ≫ (β_ D H).hom) ▷ X ≫ (H ⊗ D) ◁ g) ⊗≫
        H ◁ ((β_ D H).hom ≫ ε_ D H) ≫ (ρ_ H).hom := by
      rw [ComonObj.comul_counit]
      monoidal
    _ = (λ_ X).inv ≫ 𝟙_ C ◁ g ≫ ((η_ D H ≫ (β_ D H).hom) ▷ H ≫ (α_ H D H).hom ≫
        H ◁ ((β_ D H).hom ≫ ε_ D H)) ≫ (ρ_ H).hom := by
      rw [← whisker_exchange]
      monoidal
    _ = g := by
      rw [e2]
      monoidal

/-- The two factors of the tensor pair to `1`, after the antipode. -/
theorem tensor_evaluation : tensor H D ≫ 𝒮 ▷ D ≫ ε_ D H = 𝟙 _ := by
  have h := act_evaluation H D
  have e1 : Δ[H] ≫ (𝒮 ⊗ₘ 𝒮) ≫ H ◁ 𝒮 ≫ (β_ H H).hom ≫ μ = ε ≫ η := by
    calc _ = (Δ[H] ≫ H ◁ 𝒮 ≫ μ) ≫ 𝒮 := by
          simp only [Category.assoc]
          rw [HopfObj.mul_antipode, tensorHom_def, Category.assoc, Category.assoc,
            whisker_exchange_assoc]
      _ = _ := by
        rw [HopfObj.antipode_right, Category.assoc, HopfObj.one_antipode]
  have e2 := ExactPairing.coevaluation_evaluation D H
  calc _ = (η_ D H ≫ (β_ D H).hom) ≫ (Δ[H] ≫ 𝒮 ▷ H) ▷ D ≫ (α_ H H D).hom ≫
        H ◁ 𝒮 ▷ D ≫ (H ◁ act H D ≫ ε_ D H) := by
        rw [tensor, spread]
        calc _ = (η_ D H ≫ (β_ D H).hom) ≫ Δ ▷ D ≫ (α_ H H D).hom ≫
              (H ◁ (𝒮 ▷ D ≫ act H D) ≫ 𝒮 ▷ D) ≫ ε_ D H := by simp only [Category.assoc]
          _ = _ := by
            rw [whisker_exchange]
            monoidal
    _ = (η_ D H ≫ (β_ D H).hom) ≫ (Δ[H] ≫ (𝒮 ⊗ₘ 𝒮) ≫ H ◁ 𝒮 ≫ (β_ H H).hom ≫ μ) ▷ D ≫
        ε_ D H := by
      rw [h, turn, tensorHom_def]
      monoidal
    _ = η_ D H ≫ D ◁ ε ≫ (ρ_ D).hom ≫ (λ_ D).inv ≫ η ▷ D ≫ ε_ D H := by
      rw [e1, Category.assoc, comp_whiskerRight_assoc,
        ← BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
        Category.assoc]
    _ = (λ_ _).inv ≫ (𝟙_ C ◁ η_ D H ≫ η ▷ (D ⊗ H)) ≫ (α_ H D H).inv ≫
        ((H ⊗ D) ◁ ε ≫ ε_ D H ▷ 𝟙_ C) ≫ (λ_ _).hom := by
      calc _ = (λ_ _).inv ≫ 𝟙_ C ◁ η_ D H ⊗≫ ((𝟙_ C ⊗ D) ◁ ε[H] ≫ (η[H] ▷ D) ▷ 𝟙_ C) ⊗≫
            ε_ D H := by monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    _ = (λ_ _).inv ≫ η ▷ 𝟙_ C ≫ (H ◁ η_ D H ≫ (α_ H D H).inv ≫ ε_ D H ▷ H) ≫ 𝟙_ C ◁ ε ≫
        (λ_ _).hom := by
      rw [whisker_exchange, whisker_exchange]
      simp only [Category.assoc]
    _ = (η ≫ ε : 𝟙_ C ⟶ 𝟙_ C) := by
      rw [e2]
      monoidal
    _ = _ := BimonObj.one_counit H

/-- The tensor is the projector with its argument turned into a factor `D`. -/
theorem tensor_eq :
    tensor H D = (η_ D H ≫ (β_ D H).hom) ≫ projector H D ▷ D := by
  have e : D ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ D H D).inv ≫ ((β_ D H).hom ≫ ε_ D H) ▷ D =
      (ρ_ D).hom ≫ (λ_ D).inv := by
    have h1 : D ◁ (η_ D H ≫ (β_ H D).inv) ≫ (α_ D H D).inv ≫ ((β_ D H).hom ≫ ε_ D H) ▷ D =
        (ρ_ D).hom ≫ (λ_ D).inv := (BraidedCategory.exactPairing_swap D H).coevaluation_evaluation'
    rwa [← SymmetricCategory.braiding_swap_eq_inv_braiding H D] at h1
  symm
  calc _ = (λ_ _).inv ≫ (𝟙_ C ◁ (η_ D H ≫ (β_ D H).hom) ≫ tensor H D ▷ (H ⊗ D)) ⊗≫
        H ◁ (((β_ D H).hom ≫ ε_ D H) ▷ D ≫ (λ_ D).hom) := by
        rw [projector]
        monoidal
    _ = tensor H D ⊗≫ H ◁ (D ◁ (η_ D H ≫ (β_ D H).hom) ≫ (α_ D H D).inv ≫
        ((β_ D H).hom ≫ ε_ D H) ▷ D) ≫ H ◁ (λ_ D).hom := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [e]
      monoidal

/-- The trace of the antipode after the projector is `1`. -/
theorem trace_projector : η_ D H ≫ D ◁ (projector H D ≫ 𝒮) ≫ (β_ D H).hom ≫ ε_ D H = 𝟙 _ := by
  rw [BraidedCategory.braiding_naturality_right_assoc, comp_whiskerRight_assoc,
    ← tensor_evaluation H D, tensor_eq]
  simp only [Category.assoc]

/-- The projector is the trace over `h` of `h ⊗ x ↦ 𝒮²(h₂) x ⊗ h₁`. -/
theorem projector_eq : projector H D = leftTrace H D (Δ[H] ▷ H ≫ (α_ H H H).hom ≫
    H ◁ ((𝒮 ≫ 𝒮) ▷ H ≫ μ) ≫ (β_ H H).hom) := by
  have h := act_evaluation H D
  have e1 : (𝒮 ▷ D ≫ act H D) ▷ H ≫ (β_ D H).hom ≫ ε_ D H = (α_ H D H).hom ≫
      H ◁ (β_ D H).hom ≫ (α_ H H D).inv ≫ ((𝒮 ≫ 𝒮) ▷ H ≫ μ) ▷ D ≫ ε_ D H := by
    have e : (β_ H H).hom ≫ H ◁ 𝒮 ≫ (β_ H H).hom ≫ μ = 𝒮 ▷ H ≫ μ := by
      rw [BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]
    calc _ = (𝒮 ▷ D) ▷ H ≫ (β_ (H ⊗ D) H).hom ≫ (α_ H H D).inv ≫ (α_ H H D).hom ≫ H ◁ act H D ≫
          ε_ D H := by
          rw [comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left_assoc,
            Iso.inv_hom_id_assoc]
      _ = (𝒮 ▷ D) ▷ H ≫ (α_ H D H).hom ≫ H ◁ (β_ D H).hom ≫ (α_ H H D).inv ≫
          ((β_ H H).hom ≫ H ◁ 𝒮 ≫ (β_ H H).hom ≫ μ) ▷ D ≫ ε_ D H := by
        rw [h, turn, BraidedCategory.braiding_tensor_left_hom]
        monoidal
      _ = 𝟙 _ ⊗≫ (𝒮 ▷ (D ⊗ H) ≫ H ◁ (β_ D H).hom) ⊗≫ (𝒮 ▷ H ≫ μ) ▷ D ≫ ε_ D H := by
        rw [e]
        monoidal
      _ = _ := by
        rw [← whisker_exchange]
        monoidal
  have e2 : D ◁ (β_ H H).hom ≫ (α_ D H H).inv ≫ ((β_ D H).hom ≫ ε_ D H) ▷ H ≫ (λ_ H).hom =
      (β_ D (H ⊗ H)).hom ≫ (α_ H H D).hom ≫ H ◁ ε_ D H ≫ (ρ_ H).hom := by
    have h1 := braiding_reverse D H H
    rw [← braiding_rightUnitor, comp_whiskerRight_assoc,
      BraidedCategory.braiding_naturality_left_assoc (ε_ D H), ← reassoc_of% h1,
      ← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp]
  have e3 : (β_ D H).hom ▷ H ≫ (α_ H D H).hom ≫ H ◁ (β_ D H).hom ≫ (α_ H H D).inv =
      (α_ D H H).hom ≫ (β_ D (H ⊗ H)).hom := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp
  generalize (𝒮 ≫ 𝒮) ▷ H ≫ μ = q at e1 ⊢
  calc _ = (λ_ H).inv ≫ η_ D H ▷ H ≫ (β_ D H).hom ▷ H ≫ Δ[H] ▷ D ▷ H ⊗≫
        H ◁ ((𝒮 ▷ D ≫ act H D) ▷ H ≫ (β_ D H).hom ≫ ε_ D H) ≫ (ρ_ H).hom := by
        rw [projector, tensor, spread]
        monoidal
    _ = (λ_ H).inv ≫ η_ D H ▷ H ≫ (β_ D H).hom ▷ H ⊗≫ (Δ[H] ▷ (D ⊗ H) ≫
        (H ⊗ H) ◁ (β_ D H).hom) ⊗≫ H ◁ q ▷ D ⊗≫ H ◁ ε_ D H ≫ (ρ_ H).hom := by
      rw [e1]
      monoidal
    _ = (λ_ H).inv ≫ η_ D H ▷ H ≫ ((β_ D H).hom ▷ H ≫ (α_ H D H).hom ≫ H ◁ (β_ D H).hom ≫
        (α_ H H D).inv) ≫ (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ q) ▷ D ≫ (α_ H H D).hom ≫
        H ◁ ε_ D H ≫ (ρ_ H).hom := by
      rw [← whisker_exchange]
      monoidal
    _ = (λ_ H).inv ≫ η_ D H ▷ H ≫ (α_ D H H).hom ≫ D ◁ (Δ[H] ▷ H ≫ (α_ H H H).hom ≫ H ◁ q) ≫
        (β_ D (H ⊗ H)).hom ≫ (α_ H H D).hom ≫ H ◁ ε_ D H ≫ (ρ_ H).hom := by
      rw [e3, BraidedCategory.braiding_naturality_right_assoc]
      simp only [Category.assoc]
    _ = _ := by
      rw [← e2, leftTrace]
      simp only [Category.assoc, whiskerLeft_comp]

end Supplements.IntegralProjector
