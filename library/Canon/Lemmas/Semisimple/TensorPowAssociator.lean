/-
Splitting a tensor power into three.
-/
import Canon.Lemmas.Semisimple.HandlePower
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Splitting a tensor power into three

The tensor power `X^{⊗(a + b + c)}` can be split into `X^{⊗a}`, `X^{⊗b}` and `X^{⊗c}` in two ways.
They differ by the associator.

* `CategoryTheory.Semisimple.tensorPowAddIso_assoc`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.Semisimple

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A B D P P' Q R : C}

private theorem succ_step {s : X ⊗ P ⟶ P ⊗ X} {s₁ : X ⊗ A ⟶ A ⊗ X} {s₂ : X ⊗ B ⟶ B ⊗ X}
    {f : P ⟶ A ⊗ B} (h : s ≫ f ▷ X = X ◁ f ≫ (α_ _ _ _).inv ≫ s₁ ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ s₂ ≫
      (α_ _ _ _).inv) :
    (X ◁ s ≫ (α_ _ _ _).inv) ≫ (X ◁ f ≫ (α_ _ _ _).inv ≫ s₁ ▷ B ≫ (α_ _ _ _).hom) ▷ X =
      X ◁ (X ◁ f ≫ (α_ _ _ _).inv ≫ s₁ ▷ B ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        s₁ ▷ (X ⊗ B) ≫ (α_ _ _ _).hom ≫ A ◁ (X ◁ s₂ ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv := by
  calc _ = X ◁ (s ≫ f ▷ X) ⊗≫ s₁ ▷ B ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = X ◁ X ◁ f ⊗≫ X ◁ s₁ ▷ B ⊗≫ ((X ⊗ A) ◁ s₂ ≫ s₁ ▷ (B ⊗ X)) ⊗≫ 𝟙 _ := by
      rw [h]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

private theorem assoc_step {f : P ⟶ A ⊗ Q} {g : Q ⟶ B ⊗ D} {e : P ⟶ P'} {g' : P' ⟶ R ⊗ D}
    {h : R ⟶ A ⊗ B} {s₁ : X ⊗ A ⟶ A ⊗ X} {s₂ : X ⊗ B ⟶ B ⊗ X} {s : X ⊗ R ⟶ R ⊗ X}
    (h₁ : s ≫ h ▷ X = X ◁ h ≫ (α_ _ _ _).inv ≫ s₁ ▷ B ≫ (α_ _ _ _).hom ≫ A ◁ s₂ ≫
      (α_ _ _ _).inv)
    (h₂ : f ≫ A ◁ g = e ≫ g' ≫ h ▷ D ≫ (α_ _ _ _).hom) :
    (X ◁ f ≫ (α_ _ _ _).inv ≫ s₁ ▷ Q ≫ (α_ _ _ _).hom) ≫
        A ◁ (X ◁ g ≫ (α_ _ _ _).inv ≫ s₂ ▷ D ≫ (α_ _ _ _).hom) =
      X ◁ e ≫ (X ◁ g' ≫ (α_ _ _ _).inv ≫ s ▷ D ≫ (α_ _ _ _).hom) ≫ h ▷ (X ⊗ D) ≫
        (α_ _ _ _).hom := by
  calc _ = X ◁ f ⊗≫ (s₁ ▷ Q ≫ (A ⊗ X) ◁ g) ⊗≫ A ◁ s₂ ▷ D ⊗≫ 𝟙 _ := by monoidal
    _ = X ◁ (f ≫ A ◁ g) ⊗≫ s₁ ▷ (B ⊗ D) ⊗≫ A ◁ s₂ ▷ D ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = X ◁ (e ≫ g') ⊗≫ (s ≫ h ▷ X) ▷ D ⊗≫ 𝟙 _ := by
      rw [h₁, h₂]
      monoidal
    _ = _ := by monoidal

variable (X)

/-- Moving a factor past a tensor power is moving it past the two parts of the power. -/
theorem tensorPowSuccIso_comp_tensorPowAddIso (a : ℕ) : ∀ b : ℕ,
    (tensorPowSuccIso X (a + b)).hom ≫ (tensorPowAddIso X a b).hom ▷ X =
      X ◁ (tensorPowAddIso X a b).hom ≫ (α_ _ _ _).inv ≫
        (tensorPowSuccIso X a).hom ▷ BraidRep.tensorPow X b ≫ (α_ _ _ _).hom ≫
          BraidRep.tensorPow X a ◁ (tensorPowSuccIso X b).hom ≫ (α_ _ _ _).inv
  | 0 => by
    simp only [tensorPowAddIso, tensorPowSuccIso, BraidRep.tensorPow, Nat.add_zero]
    dsimp
    monoidal
  | b + 1 => succ_step (tensorPowSuccIso_comp_tensorPowAddIso a b)

/-- The two ways to split `X^{⊗(a + b + c)}` into three tensor powers differ by the associator. -/
theorem tensorPowAddIso_assoc (a b : ℕ) : ∀ c : ℕ,
    (tensorPowAddIso X a (b + c)).hom ≫ BraidRep.tensorPow X a ◁ (tensorPowAddIso X b c).hom =
      eqToHom (congrArg (BraidRep.tensorPow X) (Nat.add_assoc a b c).symm) ≫
        (tensorPowAddIso X (a + b) c).hom ≫ (tensorPowAddIso X a b).hom ▷ BraidRep.tensorPow X c ≫
          (α_ _ _ _).hom
  | 0 => by
    simp only [tensorPowAddIso, BraidRep.tensorPow, Nat.add_zero]
    dsimp
    simp
  | c + 1 => by
    have h : eqToHom (congrArg (BraidRep.tensorPow X) (Nat.add_assoc a b (c + 1)).symm) =
        X ◁ eqToHom (congrArg (BraidRep.tensorPow X) (Nat.add_assoc a b c).symm) :=
      (whiskerLeft_eqToHom _ _).symm
    rw [h]
    exact assoc_step (tensorPowSuccIso_comp_tensorPowAddIso X a b) (tensorPowAddIso_assoc a b c)

end CategoryTheory.Semisimple
