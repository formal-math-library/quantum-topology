import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Fusion.SimpleUnit
import Canon.Other.Proofs.Lemmas.Category.Fusion.Tensor
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualPairing
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Double duals of simple objects in semisimple rigid categories

A simple object of a multifusion category is isomorphic to its double dual, and the unit of a
fusion category is simple.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

section Semisimple

variable {C : Type u} [Category.{v} C] [Abelian C] [IsSemisimpleCategory C]

/-- A non-zero object of a semisimple category without non-trivial idempotents is simple. -/
theorem simple_of_idempotents {X : C} (h0 : 𝟙 X ≠ 0)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Simple X := by
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨φ⟩⟩ := IsSemisimpleCategory.isSemisimpleObject X
  have := hf
  obtain ⟨j, hj⟩ : ∃ j, φ.hom ≫ b.π j ≠ 0 := by
    by_contra! hall
    refine h0 ?_
    have hφ : φ.hom = 0 := by
      rw [← Category.comp_id φ.hom, ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hall i, zero_comp]
    rw [← φ.hom_inv_id, hφ, zero_comp]
  let p : X ⟶ f j := φ.hom ≫ b.π j
  let i : f j ⟶ X := b.ι j ≫ φ.inv
  have hip : i ≫ p = 𝟙 (f j) := by simp [i, p]
  rcases h (p ≫ i) (by rw [Category.assoc, reassoc_of% hip]) with he | he
  · exact absurd
      (show p = 0 by rw [← Category.comp_id p, ← hip, ← Category.assoc, he, zero_comp]) hj
  · exact Simple.of_iso (⟨p, i, he, hip⟩ : X ≅ f j)

/-- A non-zero morphism out of a simple object can be followed by a non-zero morphism back. -/
theorem exists_hom_back {S A : C} [Simple S] (g : S ⟶ A) (hg : g ≠ 0) :
    ∃ q : A ⟶ S, q ≠ 0 := by
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨φ⟩⟩ := IsSemisimpleCategory.isSemisimpleObject A
  have := hf
  obtain ⟨j, hj⟩ : ∃ j, g ≫ φ.hom ≫ b.π j ≠ 0 := by
    by_contra! hall
    refine hg ?_
    have hgφ : g ≫ φ.hom = 0 := by
      rw [← Category.comp_id (g ≫ φ.hom), ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Category.assoc, Category.assoc g, hall i, zero_comp]
    rw [← Category.comp_id g, ← φ.hom_inv_id, ← Category.assoc, hgφ, zero_comp]
  have := isIso_of_hom_simple hj
  refine ⟨φ.hom ≫ b.π j ≫ inv (g ≫ φ.hom ≫ b.π j), fun h => hj ?_⟩
  have hone : 𝟙 S = 0 := by
    rw [← IsIso.hom_inv_id (g ≫ φ.hom ≫ b.π j)]
    simp only [Category.assoc, h, comp_zero]
  rw [← Category.id_comp (g ≫ φ.hom ≫ b.π j), hone, zero_comp]

end Semisimple

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C} [HasRightDual X]
  [HasRightDual Y]

/-- The endomorphism whose transpose is a given one. -/
def untranspose (h : Yᘁ ⟶ Xᘁ) : X ⟶ Y :=
  (λ_ X).inv ≫ η_ Y Yᘁ ▷ X ≫ (α_ _ _ _).hom ≫ Y ◁ (h ▷ X ≫ ε_ X Xᘁ) ≫ (ρ_ Y).hom

theorem untranspose_rightAdjointMate (f : X ⟶ Y) : untranspose (fᘁ) = f := by
  rw [untranspose, rightAdjointMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y Yᘁ ▷ X ≫ (Y ⊗ (Yᘁ : C)) ◁ f) ⊗≫ Y ◁ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = f ⊗≫ (η_ Y Yᘁ ▷ Y ⊗≫ Y ◁ ε_ Y Yᘁ) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = f := by rw [evaluation_coevaluation'']; monoidal

theorem rightAdjointMate_untranspose (h : Yᘁ ⟶ Xᘁ) : (untranspose h)ᘁ = h := by
  refine hom_rightDual_ext (X := X) ?_
  rw [rightAdjointMate_comp_evaluation, untranspose]
  generalize h ▷ X ≫ ε_ X Xᘁ = m
  calc
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (η_ Y Yᘁ ▷ X) ⊗≫
        (((Yᘁ : C) ⊗ Y) ◁ m ≫ ε_ Y Yᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ η_ Y Yᘁ ⊗≫ ε_ Y Yᘁ ▷ (Yᘁ : C)) ▷ X ⊗≫ m := by
      rw [whisker_exchange]; monoidal
    _ = m := by rw [coevaluation_evaluation'']; monoidal

variable [Preadditive C] [MonoidalPreadditive C]

theorem rightAdjointMate_zero : (0 : X ⟶ Y)ᘁ = 0 := by
  simp [rightAdjointMate]

/-- The dual of an object without non-trivial idempotents has none. -/
theorem rightDual_idempotents (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) (e : Xᘁ ⟶ Xᘁ)
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 Xᘁ := by
  have hidem : untranspose e ≫ untranspose e = untranspose e := by
    conv_lhs => rw [← untranspose_rightAdjointMate (untranspose e ≫ untranspose e),
      comp_rightAdjointMate, rightAdjointMate_untranspose, he]
  rcases h _ hidem with h' | h'
  · left; rw [← rightAdjointMate_untranspose e, h', rightAdjointMate_zero]
  · right; rw [← rightAdjointMate_untranspose e, h', rightAdjointMate_id]

theorem rightDual_id_ne_zero (h : 𝟙 X ≠ 0) : 𝟙 (Xᘁ) ≠ 0 := fun h' => h <| by
  rw [← untranspose_rightAdjointMate (𝟙 X), rightAdjointMate_id, h', untranspose]
  simp

end Mate

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

omit [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] in
theorem idempotent_of_simple (X : C) [Simple X] (e : X ⟶ X) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 X := by
  by_cases h : e = 0
  · exact Or.inl h
  · have := isIso_of_hom_simple h
    exact Or.inr ((cancel_epi e).1 (he.trans (Category.comp_id e).symm))

include k in
/-- In a fusion category the tensor unit is simple. -/
theorem simple_unit : Simple (𝟙_ C) :=
  have := IsFusionCategory.isTensorCategory k C
  IsTensorCategory.simple_unit k

omit [IsFusionCategory k C] in
include k in
/-- A simple object of a multifusion category is isomorphic to its double dual. -/
theorem nonempty_doubleDual_iso [IsMultifusionCategory k C] (X : C) [Simple X] :
    Nonempty (X ≅ (Xᘁ)ᘁ) := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have h0 : 𝟙 X ≠ 0 := id_nonzero X
  have : Simple (Xᘁ)ᘁ := simple_of_idempotents
    (rightDual_id_ne_zero (rightDual_id_ne_zero h0))
    (rightDual_idempotents (rightDual_idempotents (idempotent_of_simple X)))
  have hη : η_ X Xᘁ ≠ 0 := fun h => h0 <| by
    have h2 : 𝟙 X = (λ_ X).inv ≫ η_ X Xᘁ ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by
      rw [evaluation_coevaluation_assoc]; simp
    rw [h2, h]
    simp
  obtain ⟨S, _, r, hr⟩ := exists_simple_retract_comp_ne_zero hη
  obtain ⟨q', hq'⟩ := exists_hom_back (r.i ≫ η_ X Xᘁ) hr
  let q : X ⊗ (Xᘁ : C) ⟶ 𝟙_ C := q' ≫ r.i
  have hq : q ≠ 0 := fun h => hq' <| by
    rw [← Category.comp_id q', ← r.retract, ← Category.assoc,
      show q' ≫ r.i = 0 from h, zero_comp]
  let e := tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C)
  have hne : e q ≫ (λ_ _).hom ≠ 0 := fun h => hq <| e.injective <| by
    rw [← cancel_mono (λ_ ((Xᘁ)ᘁ : C)).hom, h]
    simp [e, tensorRightHomEquiv]
  exact ⟨@asIso _ _ _ _ _ (isIso_of_hom_simple hne)⟩

end Fusion

end Canon
