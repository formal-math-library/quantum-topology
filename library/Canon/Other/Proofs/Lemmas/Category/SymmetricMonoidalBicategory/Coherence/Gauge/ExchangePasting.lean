import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The exchange with a pair as a chain of structure cells

A pasting lemma about abstract atoms: a cell characterised behind a bracketing is a chain of
pentagons, naturality squares and cancellations.

## Main results

* `exchange_reading`: the chain.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

namespace BicatSquare

section

variable {B : Type u} [Bicategory.{w, v} B]
variable {s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ : B}
    {A₁ : s₀ ⟶ s₁} {A₁' : s₁ ⟶ s₀} (η₁ : 𝟙 s₀ ≅ A₁ ≫ A₁') (ε₁ : A₁' ≫ A₁ ≅ 𝟙 s₁)
    {A₂ : s₁ ⟶ s₂} {A₂' : s₂ ⟶ s₁} (η₂ : 𝟙 s₁ ≅ A₂ ≫ A₂')
    {A₃ : s₃ ⟶ s₂} {A₃' : s₂ ⟶ s₃} (η₃ : 𝟙 s₃ ≅ A₃ ≫ A₃')
    {W : s₆ ⟶ s₀} {W' : s₀ ⟶ s₆} (εW : W' ≫ W ≅ 𝟙 s₀)
    {A₅ : s₆ ⟶ s₃} (π₁ : W ≫ A₁ ≫ A₂ ≅ A₅ ≫ A₃)
    {P : s₃ ⟶ s₄} {A₄ : s₄ ⟶ s₅} {T₃ : s₆ ⟶ s₇} {A₆ : s₇ ⟶ s₄} {A₆' : s₄ ⟶ s₇}
    (η₆ : 𝟙 s₇ ≅ A₆ ≫ A₆') (ε₆ : A₆' ≫ A₆ ≅ 𝟙 s₄) (first : T₃ ≫ A₆ ≅ A₅ ≫ P)
    {V : s₇ ⟶ s₈} {A₇ : s₈ ⟶ s₉} {A₈ : s₉ ⟶ s₅} {A₈' : s₅ ⟶ s₉} (η₈ : 𝟙 s₉ ≅ A₈ ≫ A₈')
    (π₂ : V ≫ A₇ ≫ A₈ ≅ A₆ ≫ A₄)
    {G : s₈ ⟶ s₁₀} {A₉ : s₁₀ ⟶ s₁₁} {q₂ : s₉ ⟶ s₁₁} (second : G ≫ A₉ ≅ A₇ ≫ q₂)
    {m₇ : s₁₁ ⟶ s₁₂} {S : s₅ ⟶ s₁₂} (H : A₈' ≫ q₂ ≫ m₇ ≅ S)
    {Bc : s₀ ⟶ s₁₃} {Cc : s₁₃ ⟶ s₁₀} (r : T₃ ≫ V ≫ G ≅ W ≫ Bc ≫ Cc)
    {A₁₀ : s₁₃ ⟶ s₁₄} {A₁₁ : s₁₄ ⟶ s₁₂} (π₃ : Cc ≫ A₉ ≫ m₇ ≅ A₁₀ ≫ A₁₁)
    (be : (A₃' ≫ P ≫ A₄) ≫ S ≅ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁)

include η₁ ε₁ η₂ η₃ εW π₁ η₆ ε₆ first η₈ π₂ second H r π₃ be

/-- Pastings with the exchange with a pair, along a chain of atoms. -/
theorem exchange_reading
    (z₁ : η₁.inv ▷ A₁ ≫ (λ_ A₁).hom = (α_ A₁ A₁' A₁).hom ≫ A₁ ◁ ε₁.hom ≫ (ρ_ A₁).hom)
    (z₆ : η₆.inv ▷ A₆ ≫ (λ_ A₆).hom = (α_ A₆ A₆' A₆).hom ≫ A₆ ◁ ε₆.hom ≫ (ρ_ A₆).hom)
    (hbe : 𝟙 ((W' ≫ T₃ ≫ V ≫ G) ≫ A₉ ≫ m₇) ⊗≫ W' ◁ T₃ ◁ V ◁ second.hom ▷ m₇ ⊗≫
          W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.hom ▷ (q₂ ≫ m₇) ⊗≫ W' ◁ T₃ ◁ V ◁ A₇ ◁ A₈ ◁ H.hom ⊗≫
          W' ◁ T₃ ◁ π₂.hom ▷ S ⊗≫ W' ◁ first.hom ▷ (A₄ ≫ S) ⊗≫
          W' ◁ A₅ ◁ η₃.hom ▷ (P ≫ A₄ ≫ S) ⊗≫ W' ◁ π₁.inv ▷ (A₃' ≫ P ≫ A₄ ≫ S) ⊗≫
          εW.hom ▷ (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ S) ⊗≫ A₁ ◁ A₂ ◁ be.hom ⊗≫
          𝟙 (A₁ ≫ A₂ ≫ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁) =
        𝟙 ((W' ≫ T₃ ≫ V ≫ G) ≫ A₉ ≫ m₇) ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
          εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ π₃.hom ⊗≫ η₁.hom ▷ (Bc ≫ A₁₀ ≫ A₁₁) ⊗≫
          A₁ ◁ η₂.hom ▷ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁) ⊗≫
          𝟙 (A₁ ≫ A₂ ≫ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁)) :
    𝟙 (A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        ε₁.inv ▷ (A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ εW.inv ▷ (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ A₆ ◁ (((λ_ A₄).inv ≫ ε₆.inv ▷ A₄ ≫ (α_ _ _ _).hom ≫
            A₆' ◁ π₂.inv)) ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ η₆.inv ▷ (V ≫ A₇ ≫ A₈ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
        A₁' ◁ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫ A₁' ◁ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫
        𝟙 (A₁' ≫ Bc ≫ Cc ≫ A₉ ≫ m₇) =
      𝟙 (A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫ A₂ ◁ be.hom ⊗≫
        η₂.inv ▷ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁) ⊗≫ A₁' ◁ Bc ◁ π₃.inv ⊗≫
        𝟙 (A₁' ≫ Bc ≫ Cc ≫ A₉ ≫ m₇) := by
  refine whiskerLeft_injective_of_iso ε₁ ?_
  let D := A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇
  let X := A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ S
  let Qi : (W' ≫ T₃ ≫ V ≫ G) ≫ A₉ ≫ m₇ ≅ X :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso (W' ≫ T₃ ≫ V) (whiskerRightIso second m₇) ≪⊗≫
      whiskerLeftIso (W' ≫ T₃ ≫ V ≫ A₇) (whiskerRightIso η₈ (q₂ ≫ m₇)) ≪⊗≫
      whiskerLeftIso (W' ≫ T₃ ≫ V ≫ A₇ ≫ A₈) H ≪⊗≫
      whiskerLeftIso (W' ≫ T₃) (whiskerRightIso π₂ S) ≪⊗≫
      whiskerLeftIso W' (whiskerRightIso first (A₄ ≫ S)) ≪⊗≫
      whiskerLeftIso (W' ≫ A₅) (whiskerRightIso η₃ (P ≫ A₄ ≫ S)) ≪⊗≫
      whiskerLeftIso W' (whiskerRightIso π₁.symm (A₃' ≫ P ≫ A₄ ≫ S)) ≪⊗≫
      whiskerRightIso εW (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ S) ≪⊗≫ Iso.refl X
  let R : (W' ≫ T₃ ≫ V ≫ G) ≫ A₉ ≫ m₇ ≅ A₁ ≫ A₂ ≫ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁ :=
    Iso.refl _ ≪⊗≫ whiskerLeftIso W' (whiskerRightIso r (A₉ ≫ m₇)) ≪⊗≫
      whiskerRightIso εW (Bc ≫ Cc ≫ A₉ ≫ m₇) ≪⊗≫ whiskerLeftIso Bc π₃ ≪⊗≫
      whiskerRightIso η₁ (Bc ≫ A₁₀ ≫ A₁₁) ≪⊗≫
      whiskerLeftIso A₁ (whiskerRightIso η₂ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁)) ≪⊗≫ Iso.refl _
  have hq : 𝟙 X ⊗≫ A₁ ◁ A₂ ◁ be.hom ⊗≫ 𝟙 (A₁ ≫ A₂ ≫ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁) =
      Qi.inv ≫ R.hom := by
    rw [← cancel_epi Qi.hom, Iso.hom_inv_id_assoc]
    dsimp [Qi, R, X, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
      BicategoricalCoherence.iso]
    refine Eq.trans ?_ (hbe.trans ?_) <;> bicategory
  have z₁' : η₁.hom ▷ A₁ ≫ (α_ A₁ A₁' A₁).hom ≫ A₁ ◁ ε₁.hom ≫ (ρ_ A₁).hom = (λ_ A₁).hom := by
    rw [← z₁, hom_inv_whiskerRight_assoc]
  let L : A₁ ≫ D ⟶ Bc ≫ Cc ≫ A₉ ≫ m₇ :=
    𝟙 _ ⊗≫ εW.inv ▷ (A₁ ≫ D) ⊗≫ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
      W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
      W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫ W' ◁ T₃ ◁ π₂.inv ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
      W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
      W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _
  symm
  calc
    _ = 𝟙 _ ⊗≫ A₁ ◁ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫
          (𝟙 X ⊗≫ A₁ ◁ A₂ ◁ be.hom ⊗≫ 𝟙 (A₁ ≫ A₂ ≫ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁)) ⊗≫
          A₁ ◁ η₂.inv ▷ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁) ⊗≫ A₁ ◁ A₁' ◁ Bc ◁ π₃.inv ⊗≫ 𝟙 _ := by
      dsimp only [X]; bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫ (Qi.inv ≫ R.hom) ⊗≫
          A₁ ◁ η₂.inv ▷ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁) ⊗≫ A₁ ◁ A₁' ◁ Bc ◁ π₃.inv ⊗≫ 𝟙 _ := by
      rw [hq]
    _ = 𝟙 _ ⊗≫ A₁ ◁ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫
          εW.inv ▷ (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ S) ⊗≫
          W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ S) ⊗≫ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ S) ⊗≫
          W' ◁ first.inv ▷ (A₄ ≫ S) ⊗≫ W' ◁ T₃ ◁ π₂.inv ▷ S ⊗≫
          W' ◁ T₃ ◁ V ◁ A₇ ◁ A₈ ◁ H.inv ⊗≫ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
          W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
          εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ π₃.hom ⊗≫ η₁.hom ▷ (Bc ≫ A₁₀ ≫ A₁₁) ⊗≫
          A₁ ◁ (η₂.hom ≫ η₂.inv) ▷ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁) ⊗≫
          A₁ ◁ A₁' ◁ Bc ◁ π₃.inv ⊗≫ 𝟙 _ := by
      dsimp [Qi, R, X, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
        BicategoricalCoherence.iso]
      bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫
          εW.inv ▷ (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ S) ⊗≫
          W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ S) ⊗≫ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ S) ⊗≫
          W' ◁ first.inv ▷ (A₄ ≫ S) ⊗≫ W' ◁ T₃ ◁ π₂.inv ▷ S ⊗≫
          W' ◁ T₃ ◁ V ◁ A₇ ◁ A₈ ◁ H.inv ⊗≫ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
          W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
          εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ π₃.hom ⊗≫
          (η₁.hom ▷ (Bc ≫ A₁₀ ≫ A₁₁) ≫ (A₁ ≫ A₁') ◁ Bc ◁ π₃.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ A₁ ◁ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫
          εW.inv ▷ (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ≫ S) ⊗≫
          W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ S) ⊗≫ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ S) ⊗≫
          W' ◁ first.inv ▷ (A₄ ≫ S) ⊗≫ W' ◁ T₃ ◁ π₂.inv ▷ S ⊗≫
          W' ◁ T₃ ◁ V ◁ A₇ ◁ A₈ ◁ H.inv ⊗≫ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
          W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
          εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ (π₃.hom ≫ π₃.inv) ⊗≫
          η₁.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ εW.inv ▷ (A₁ ≫ D) ⊗≫ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
          W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
          W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫ W' ◁ T₃ ◁ π₂.inv ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
          W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
          W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫
          η₁.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by
      let K : A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄ ⟶ W' ≫ T₃ ≫ V ≫ A₇ ≫ A₈ :=
        𝟙 _ ⊗≫ εW.inv ▷ (A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄) ⊗≫ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄) ⊗≫
          W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄) ⊗≫ W' ◁ first.inv ▷ A₄ ⊗≫ W' ◁ T₃ ◁ π₂.inv ⊗≫ 𝟙 _
      calc
        _ = 𝟙 _ ⊗≫ ((A₁ ≫ A₂ ≫ A₃' ≫ P ≫ A₄) ◁ H.hom ≫ K ▷ S) ⊗≫
              W' ◁ T₃ ◁ V ◁ A₇ ◁ A₈ ◁ H.inv ⊗≫ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
              W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
              εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ (π₃.hom ≫ π₃.inv) ⊗≫
              η₁.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by dsimp only [K]; bicategory
        _ = 𝟙 _ ⊗≫ K ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
              W' ◁ T₃ ◁ V ◁ A₇ ◁ A₈ ◁ (H.hom ≫ H.inv) ⊗≫
              W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
              W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
              εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ (π₃.hom ≫ π₃.inv) ⊗≫
              η₁.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
        _ = _ := by
          rw [Iso.hom_inv_id H, Iso.hom_inv_id π₃]; dsimp only [K, D]; bicategory
    _ = 𝟙 _ ⊗≫ 𝟙 s₀ ◁ L ⊗≫ η₁.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by
      dsimp only [L, D]; bicategory
    _ = 𝟙 _ ⊗≫ (η₁.hom ▷ (A₁ ≫ D) ≫ (A₁ ≫ A₁') ◁ L) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ η₁.hom ▷ (A₁ ≫ D) ⊗≫ A₁ ◁ (ε₁.hom ≫ ε₁.inv) ▷ D ⊗≫ A₁ ◁ A₁' ◁ L ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (η₁.hom ▷ A₁ ≫ (α_ A₁ A₁' A₁).hom ≫ A₁ ◁ ε₁.hom ≫ (ρ_ A₁).hom) ▷ D ⊗≫
          A₁ ◁ ε₁.inv ▷ D ⊗≫ A₁ ◁ A₁' ◁ L ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [z₁']
      symm
      calc
        _ = 𝟙 _ ⊗≫ A₁ ◁ ε₁.inv ▷ D ⊗≫ A₁ ◁ A₁' ◁ εW.inv ▷ (A₁ ≫ D) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ A₆ ◁ ε₆.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ ((A₆ ≫ A₆') ◁ π₂.inv ≫ η₆.inv ▷ (V ≫ A₇ ≫ A₈)) ▷
              (A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by dsimp only [D]; bicategory
        _ = 𝟙 _ ⊗≫ A₁ ◁ ε₁.inv ▷ D ⊗≫ A₁ ◁ A₁' ◁ εW.inv ▷ (A₁ ≫ D) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ A₆ ◁ ε₆.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ (η₆.inv ▷ A₆ ≫ (λ_ A₆).hom) ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ π₂.inv ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ A₁ ◁ ε₁.inv ▷ D ⊗≫ A₁ ◁ A₁' ◁ εW.inv ▷ (A₁ ≫ D) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ π₁.hom ▷ (A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ A₅ ◁ η₃.inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ A₆ ◁ (ε₆.inv ≫ ε₆.hom) ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ π₂.inv ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
            A₁ ◁ A₁' ◁ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
            A₁ ◁ A₁' ◁ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ 𝟙 _ := by rw [z₆]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; dsimp only [L, D]; bicategory

/-- The chain with its mixed and split pentagons in closed form. -/
theorem exchange_reading'
    (z₁ : η₁.inv ▷ A₁ ≫ (λ_ A₁).hom = (α_ A₁ A₁' A₁).hom ≫ A₁ ◁ ε₁.hom ≫ (ρ_ A₁).hom)
    (z₆ : η₆.inv ▷ A₆ ≫ (λ_ A₆).hom = (α_ A₆ A₆' A₆).hom ≫ A₆ ◁ ε₆.hom ≫ (ρ_ A₆).hom)
    {ηW : 𝟙 s₆ ≅ W ≫ W'} {ε₃ : A₃' ≫ A₃ ≅ 𝟙 s₂}
    (hbe : (BicatSquare.comp
          (BicatSquare.comp
            (BicatSquare.invert (u := A₅) (v := A₁ ≫ A₂) (f := W) (g := A₃) π₁ ⟨ηW, εW⟩
              ⟨η₃, ε₃⟩)
            (BicatSquare.comp (u := A₅) (v := A₆) (w := A₇ ≫ A₈) (f := T₃) (f' := V) (g := P)
              (g' := A₄) first π₂))
          (BicatSquare.paste (u := A₇) (v := A₉) (u' := A₈) (v' := m₇) (f := G) (g := q₂)
            (h := S) second
            (Iso.refl (q₂ ≫ m₇) ≪⊗≫ whiskerRightIso η₈ (q₂ ≫ m₇) ≪⊗≫
              whiskerLeftIso A₈ H))).hom ≫ (A₁ ≫ A₂) ◁ be.hom =
        𝟙 (((W' ≫ T₃ ≫ V) ≫ G) ≫ A₉ ≫ m₇) ⊗≫ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫
          εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫ Bc ◁ π₃.hom ⊗≫ η₁.hom ▷ (Bc ≫ A₁₀ ≫ A₁₁) ⊗≫
          A₁ ◁ η₂.hom ▷ (A₁' ≫ Bc ≫ A₁₀ ≫ A₁₁) ⊗≫
          𝟙 ((A₁ ≫ A₂) ≫ A₂' ≫ (A₁' ≫ Bc ≫ A₁₀) ≫ A₁₁)) :
    𝟙 (A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        ((whiskerLeftIso A₁' (whiskerLeftIso W' ((ρ_ A₅).symm ≪≫
          whiskerLeftIso A₅ η₃ ≪≫ (α_ A₅ A₃ A₃').symm ≪≫
          whiskerRightIso π₁.symm A₃'))) ≪⊗≫
          (whiskerLeftIso A₁' (whiskerRightIso εW (A₁ ≫ A₂ ≫ A₃'))) ≪⊗≫
          whiskerRightIso ε₁ (A₂ ≫ A₃') ≪≫ λ_ _).inv ▷ (P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ first.inv ▷ (A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ A₆ ◁ ((λ_ A₄).symm ≪≫ whiskerRightIso ε₆.symm A₄ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso A₆' π₂.symm).hom ▷ (A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ η₆.inv ▷ (V ≫ A₇ ≫ A₈ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ V ◁ A₇ ◁ η₈.inv ▷ (q₂ ≫ m₇) ⊗≫
        A₁' ◁ W' ◁ T₃ ◁ V ◁ second.inv ▷ m₇ ⊗≫
        A₁' ◁ W' ◁ r.hom ▷ (A₉ ≫ m₇) ⊗≫ A₁' ◁ εW.hom ▷ (Bc ≫ Cc ≫ A₉ ≫ m₇) ⊗≫
        𝟙 (A₁' ≫ Bc ≫ Cc ≫ A₉ ≫ m₇) =
      𝟙 (A₂ ≫ A₃' ≫ P ≫ A₄ ≫ A₈' ≫ q₂ ≫ m₇) ⊗≫ A₂ ◁ A₃' ◁ P ◁ A₄ ◁ H.hom ⊗≫
        (whiskerLeftIso A₂ be ≪≫ (α_ A₂ A₂' _).symm ≪≫ whiskerRightIso η₂.symm _ ≪≫ λ_ _).hom ⊗≫
        A₁' ◁ Bc ◁ π₃.inv ⊗≫ 𝟙 (A₁' ≫ Bc ≫ Cc ≫ A₉ ≫ m₇) := by
  have k := exchange_reading η₁ ε₁ η₂ η₃ εW π₁ η₆ ε₆ first η₈ π₂ second H r π₃ be z₁ z₆ (by
    refine Eq.trans ?_ ((congrArg (fun q => 𝟙 _ ⊗≫ q ⊗≫ 𝟙 _) hbe).trans ?_)
    · dsimp [BicatSquare.invert, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
        BicategoricalCoherence.iso]
      bicategory
    · bicategory)
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  refine Eq.trans ?_ (k.trans ?_) <;> bicategory

end

end BicatSquare

end Canon
