/-
Symmetric pairings in a ribbon category.
-/
import Canon.Lemmas.Bimod.ShiftTwist
import Canon.TensorCat.FRS.SpecialFrobenius

/-!
# Symmetric pairings and their copairings

* `Pivotal.braided_copairing_comp_cap`: a strand slid through a copairing followed by the braiding.
* `Pivotal.eq_of_zigzag_eq`: a copairing is determined by its zigzag with a pairing.
* `TensorCat.app_whiskerRight_comp_braiding_comp_of_symmetric`: a form that is symmetric in the
  sense of `TensorCat.IsSymmetricAlgebra` is invariant under the twist followed by the braiding.
* `TensorCat.IsRibbon.copairing_braiding_twist`: the copairing of such a form is invariant under
  the braiding followed by the twist of either factor.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A copairing is determined by its zigzag with a pairing, when this pairing has a copairing
on the other side. -/
theorem eq_of_zigzag_eq {X Y : C} {p : X ⊗ Y ⟶ 𝟙_ C} {b : 𝟙_ C ⟶ Y ⊗ X}
    (hb : (ρ_ X).inv ≫ X ◁ b ≫ (α_ X Y X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) {Z : C}
    {c c' : 𝟙_ C ⟶ Z ⊗ X}
    (h : c ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ p = c' ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ p) : c = c' := by
  have key : ∀ c : 𝟙_ C ⟶ Z ⊗ X, c = 𝟙 _ ⊗≫ 𝟙_ C ◁ b ⊗≫
      (c ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ p) ▷ X ⊗≫ 𝟙 _ := by
    intro c
    symm
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ b ≫ c ▷ (Y ⊗ X)) ⊗≫ Z ◁ (p ▷ X) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ c ⊗≫ Z ◁ (X ◁ b ⊗≫ p ▷ X) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ c ⊗≫
            Z ◁ ((ρ_ X).inv ≫ X ◁ b ≫ (α_ X Y X).inv ≫ p ▷ X ≫ (λ_ X).hom) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by rw [hb]; monoidal
  rw [key c, key c', h]

variable [BraidedCategory C]

/-- A strand `Z` slid through a copairing that is followed by the braiding: the copairing may
be created on the right of `Z`, which is then braided over the first leg. -/
theorem braided_copairing_comp_cap {X Y Z : C} (c : 𝟙_ C ⟶ X ⊗ Y) (p : X ⊗ Z ⟶ 𝟙_ C) :
    (λ_ Z).inv ≫ (c ≫ (β_ X Y).hom) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ p ≫ (ρ_ Y).hom =
      (ρ_ Z).inv ≫ Z ◁ c ≫ (α_ Z X Y).inv ≫ ((β_ Z X).hom ≫ p) ▷ Y ≫ (λ_ Y).hom := by
  have h1 : X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ p ≫ (ρ_ Y).hom = (α_ X Z Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom := by
    have h := braiding_naturality_left p Y
    rw [braiding_tensor_left_hom] at h
    have hu : (β_ (𝟙_ C) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv := braiding_tensorUnit_left Y
    rw [hu] at h
    calc _ = (α_ X Z Y).inv ≫ ((α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫
          (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ p) ≫ (ρ_ Y).hom := by simp
      _ = (α_ X Z Y).inv ≫ ((α_ X Z Y).hom ≫ X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫
          (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom) ≫ Y ◁ p ≫ (ρ_ Y).hom := by simp
      _ = _ := by
        simp only [Category.assoc] at h ⊢
        rw [← reassoc_of% h]
        simp
  have h2 : (ρ_ Z).inv ≫ Z ◁ c ≫ (β_ Z (X ⊗ Y)).hom = (λ_ Z).inv ≫ c ▷ Z := by
    rw [braiding_naturality_right, braiding_tensorUnit_right]; simp
  calc (λ_ Z).inv ≫ (c ≫ (β_ X Y).hom) ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ p ≫ (ρ_ Y).hom
      = ((λ_ Z).inv ≫ c ▷ Z) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ p ≫ (ρ_ Y).hom := by
        simp
    _ = (ρ_ Z).inv ≫ Z ◁ c ≫ (β_ Z (X ⊗ Y)).hom ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
          Y ◁ p ≫ (ρ_ Y).hom := by rw [← h2]; simp
    _ = (ρ_ Z).inv ≫ Z ◁ c ≫ (α_ Z X Y).inv ≫ (β_ Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
          (X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
            Y ◁ p ≫ (ρ_ Y).hom) := by rw [braiding_tensor_right_hom]; simp
    _ = _ := by rw [h1]; simp

end Pivotal

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A form that is symmetric for a ribbon structure is invariant under the twist followed by the
braiding. -/
theorem app_whiskerRight_comp_braiding_comp_of_symmetric (hθ : IsRibbon θ) (A : C) [MonObj A]
    (e : A ⟶ 𝟙_ C) (h : IsSymmetricAlgebra A θ e) :
    θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ e = μ[A] ≫ e := by
  set p := μ[A] ≫ e with hp
  let R : (A ⊗ A ⟶ 𝟙_ C) → (A ⟶ (Aᘁ : C)) := fun q =>
    (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ q ▷ (Aᘁ : C) ≫ (λ_ (Aᘁ : C)).hom
  have hR : ∀ q, R q ▷ A ≫ ε_ A (Aᘁ : C) = q := by
    intro q
    calc _ = 𝟙 _ ⊗≫ A ◁ η_ A (Aᘁ : C) ▷ A ⊗≫
          (q ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ q := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hL : pairingMapLeft A θ e = R ((β_ A A).hom ≫ θ.hom.app A ▷ A ≫ p) := by
    calc pairingMapLeft A θ e
        = (λ_ A).inv ≫ (η_ A (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom) ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
            (Aᘁ : C) ◁ (θ.hom.app A ▷ A ≫ p) ≫ (ρ_ (Aᘁ : C)).hom := by
          simp only [pairingMapLeft, coevaluationTwisted, hp]
          monoidal
      _ = _ := Pivotal.braided_copairing_comp_cap _ _
  have key : (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ p = p := by
    have h1 : R p = R ((β_ A A).hom ≫ θ.hom.app A ▷ A ≫ p) := h.trans hL
    have h2 := congrArg (fun r => r ▷ A ≫ ε_ A (Aᘁ : C)) h1
    simp only [hR] at h2
    exact h2.symm
  exact ((hθ.app_whiskerRight_comp_pairing ((β_ A A).hom ≫ p)).trans
    (braiding_naturality_right_assoc A (θ.hom.app A : A ⟶ A) p)).trans key

omit [RightRigidCategory C] in
/-- The copairing of a form that is invariant under an endomorphism `t` followed by the braiding,
`t` being adjoint for the form and for its composite with the braiding, is invariant under the
braiding followed by `t` on either factor. -/
theorem copairing_braiding_comp_of_adjoint {X : C} (t : X ⟶ X) {p : X ⊗ X ⟶ 𝟙_ C}
    (hadj : ∀ g : X ⊗ X ⟶ 𝟙_ C, t ▷ X ≫ g = X ◁ t ≫ g)
    (hsym : t ▷ X ≫ (β_ X X).hom ≫ p = p) {b : 𝟙_ C ⟶ X ⊗ X}
    (h₁ : b ▷ X ≫ (α_ X X X).hom ≫ X ◁ p = (λ_ X).hom ≫ (ρ_ X).inv)
    (h₂ : (ρ_ X).inv ≫ X ◁ b ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) :
    b ≫ (β_ X X).hom ≫ X ◁ t = b ∧ b ≫ (β_ X X).hom ≫ t ▷ X = b := by
  have hkey : (β_ X X).hom ≫ t ▷ X ≫ p = p := by
    conv_rhs => rw [← hsym, hadj ((β_ X X).hom ≫ p)]
    exact (braiding_naturality_right_assoc X t p).symm
  have ha : b ≫ (β_ X X).hom ≫ X ◁ t = b := by
    refine Pivotal.eq_of_zigzag_eq h₂ ?_
    rw [h₁]
    calc (b ≫ (β_ X X).hom ≫ X ◁ t) ▷ X ≫ (α_ X X X).hom ≫ X ◁ p
        = (λ_ X).hom ≫ ((λ_ X).inv ≫ (b ≫ (β_ X X).hom) ▷ X ≫ (α_ X X X).hom ≫
            X ◁ (t ▷ X ≫ p) ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by monoidal
      _ = (λ_ X).hom ≫ ((ρ_ X).inv ≫ X ◁ b ≫ (α_ X X X).inv ≫
            ((β_ X X).hom ≫ t ▷ X ≫ p) ▷ X ≫ (λ_ X).hom) ≫ (ρ_ X).inv := by
        rw [Pivotal.braided_copairing_comp_cap]
      _ = _ := by rw [hkey, h₂, Category.id_comp]
  refine ⟨ha, ?_⟩
  have hb : b ≫ t ▷ X = b ≫ X ◁ t := by
    refine Pivotal.eq_of_zigzag_eq h₂ ?_
    calc (b ≫ t ▷ X) ▷ X ≫ (α_ X X X).hom ≫ X ◁ p
        = 𝟙 _ ⊗≫ b ▷ X ⊗≫ (t ▷ (X ⊗ X) ≫ X ◁ p) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (b ▷ X ≫ (α_ X X X).hom ≫ X ◁ p) ⊗≫ t ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙_ C ◁ t ≫ (b ▷ X ≫ (α_ X X X).hom ≫ X ◁ p) := by rw [h₁]; monoidal
      _ = 𝟙 _ ⊗≫ (b ▷ X ≫ (X ⊗ X) ◁ t) ⊗≫ X ◁ p := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ b ▷ X ⊗≫ X ◁ (X ◁ t ≫ p) := by monoidal
      _ = 𝟙 _ ⊗≫ b ▷ X ⊗≫ X ◁ (t ▷ X ≫ p) := by rw [hadj]
      _ = _ := by monoidal
  calc b ≫ (β_ X X).hom ≫ t ▷ X
      = (b ≫ X ◁ t) ≫ (β_ X X).hom := by simp
    _ = (b ≫ t ▷ X) ≫ (β_ X X).hom := by rw [hb]
    _ = b ≫ (β_ X X).hom ≫ X ◁ t := by simp
    _ = b := ha

/-- The copairing of a form that is symmetric for a ribbon structure is invariant under the
braiding followed by the twist of either factor. -/
theorem IsRibbon.copairing_braiding_twist (hθ : IsRibbon θ) {X : C} {p : X ⊗ X ⟶ 𝟙_ C}
    (hsym : θ.hom.app X ▷ X ≫ (β_ X X).hom ≫ p = p) {b : 𝟙_ C ⟶ X ⊗ X}
    (h₁ : b ▷ X ≫ (α_ X X X).hom ≫ X ◁ p = (λ_ X).hom ≫ (ρ_ X).inv)
    (h₂ : (ρ_ X).inv ≫ X ◁ b ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) :
    b ≫ (β_ X X).hom ≫ X ◁ θ.hom.app X = b ∧ b ≫ (β_ X X).hom ≫ θ.hom.app X ▷ X = b :=
  copairing_braiding_comp_of_adjoint (θ.hom.app X) (fun g => hθ.app_whiskerRight_comp_pairing g)
    hsym h₁ h₂

end TensorCat
