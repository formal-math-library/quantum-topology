import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionHom
import Mathlib.Algebra.Exact.Basic

/-!
# Triangles of a derivation on which operators act

Let operators act on the right on an object of a linear triangulated category, and let one of them,
a derivation along a line, commute with the operators on the base. Then these act on the cone of the
derivation, and the long exact sequence of the maps from the triangle is linear over them: the maps
from the cone are an extension of horizontal sections by forms modulo exact ones.

## Main definitions and results

* `CategoryTheory.Pretriangulated.comp_shift_eq_of_comm`: maps of triangles.
* `CategoryTheory.Pretriangulated.IsDerivationTriangle`: the triangles.
* `CategoryTheory.Pretriangulated.IsDerivationTriangle.connecting`,
  `CategoryTheory.Pretriangulated.IsDerivationTriangle.horizontal`: the sequence.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory.Pretriangulated

open Category Limits

/-- Maps to the translate of an object, from those to the object. -/
def connectingMap {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X Z G G' : C} (h : Z ⟶ X⟦(1 : ℤ)⟧)
    (j : G⟦(1 : ℤ)⟧ ≅ G') : (X ⟶ G) →+ (Z ⟶ G') :=
  AddMonoidHom.mk' (fun x => h ≫ x⟦(1 : ℤ)⟧' ≫ j.hom) fun x y => by
    rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section

variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f g h ∈ distTriang C)

include hT

/-- **Maps of triangles** are compatible with the connecting maps if there are no maps from the
translate of the first object of one to the third object of the other. -/
theorem comp_shift_eq_of_comm {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ X'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk f' g' h' ∈ distTriang C) (h0 : ∀ x : X⟦(1 : ℤ)⟧ ⟶ Z', x = 0) {a : X ⟶ X'}
    {b : Y ⟶ Y'} {c : Z ⟶ Z'} (hab : f ≫ b = a ≫ f') (hbc : g ≫ c = b ≫ g') :
    h ≫ a⟦(1 : ℤ)⟧' = c ≫ h' := by
  obtain ⟨c', h₁, h₂⟩ : ∃ c' : Z ⟶ Z', g ≫ c' = b ≫ g' ∧ h ≫ a⟦(1 : ℤ)⟧' = c' ≫ h' :=
    complete_distinguished_triangle_morphism _ _ hT hT' a b hab
  obtain ⟨x, hx⟩ : ∃ x : X⟦(1 : ℤ)⟧ ⟶ Z', c - c' = h ≫ x := Triangle.yoneda_exact₃ _ hT _ (by
    change g ≫ (c - c') = 0
    rw [Preadditive.comp_sub, sub_eq_zero, hbc, h₁])
  rw [h0 x, comp_zero, sub_eq_zero] at hx
  rw [hx, h₂]

variable {G G' : C} (j : G⟦(1 : ℤ)⟧ ≅ G')

theorem exact_comp_connectingMap :
    Function.Exact (fun y : Y ⟶ G => f ≫ y) (connectingMap h j) := fun x => by
  change h ≫ x⟦(1 : ℤ)⟧' ≫ j.hom = 0 ↔ _
  rw [← assoc, Preadditive.IsIso.comp_right_eq_zero]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ : ∃ y : Y⟦(1 : ℤ)⟧ ⟶ G⟦(1 : ℤ)⟧, x⟦(1 : ℤ)⟧' = (-f⟦(1 : ℤ)⟧' ) ≫ y :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (x⟦(1 : ℤ)⟧' ) hx
    obtain ⟨y, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective y
    refine ⟨-y, (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
    simp only [Functor.map_comp, Functor.map_neg, hy, Preadditive.comp_neg, Preadditive.neg_comp]
  · rintro ⟨y, rfl⟩
    have h0 : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    rw [Functor.map_comp, reassoc_of% h0, zero_comp]

theorem exact_connectingMap_comp :
    Function.Exact (connectingMap h j) fun z : Z ⟶ G' => g ≫ z := fun z => by
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ : ∃ x : X⟦(1 : ℤ)⟧ ⟶ G', z = h ≫ x := Triangle.yoneda_exact₃ _ hT z hz
    obtain ⟨y, hy⟩ := (shiftFunctor C (1 : ℤ)).map_surjective (x ≫ j.inv)
    refine ⟨y, ?_⟩
    change h ≫ y⟦(1 : ℤ)⟧' ≫ j.hom = _
    rw [hy, assoc, j.inv_hom_id, comp_id]
  · rintro ⟨x, rfl⟩
    have h0 : g ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
    change g ≫ h ≫ x⟦(1 : ℤ)⟧' ≫ j.hom = 0
    rw [reassoc_of% h0, zero_comp]

theorem exact_comp_comp : Function.Exact (fun z : Z ⟶ G => g ≫ z) fun y : Y ⟶ G => f ≫ y :=
  fun y => by
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := Triangle.yoneda_exact₂ _ hT y hy
      exact ⟨z, hz.symm⟩
    · rintro ⟨z, rfl⟩
      have h0 : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      simp only [reassoc_of% h0, zero_comp]

end

variable {k A D E : Type*} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D] [Ring E]
  [Algebra k E] [Linear k C] {X Z G G' : C}

/-- An object on which operators act on the right, with a triangle of a derivation. -/
structure IsDerivationTriangle (φ : D →ₐ[k] E) (ρ : E →ₐ[k] (End X)ᵐᵒᵖ) (τ : D →ₐ[k] (End Z)ᵐᵒᵖ)
    (d : E) (q : X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧) : Prop where
  distinguished : Triangle.mk (ρ d).unop q δ ∈ distTriang C
  φ_d : ∀ Q, φ Q * d = d * φ Q
  ρ_q : ∀ Q, (ρ (φ Q)).unop ≫ q = q ≫ (τ Q).unop
  eq_zero : ∀ f : X⟦(1 : ℤ)⟧ ⟶ Z, f = 0

namespace IsDerivationTriangle

variable {φ : D →ₐ[k] E} {ρ : E →ₐ[k] (End X)ᵐᵒᵖ} {τ : D →ₐ[k] (End Z)ᵐᵒᵖ} {d : E} {q : X ⟶ Z}
  {δ : Z ⟶ X⟦(1 : ℤ)⟧} (h : IsDerivationTriangle φ ρ τ d q δ)

include h

theorem δ_ρ (Q : D) : δ ≫ ((ρ (φ Q)).unop)⟦(1 : ℤ)⟧' = (τ Q).unop ≫ δ :=
  comp_shift_eq_of_comm h.distinguished h.distinguished h.eq_zero (by
    have h1 := congrArg (fun Q' => (ρ Q').unop) (h.φ_d Q)
    rw [map_mul, map_mul] at h1
    exact h1.symm) (h.ρ_q Q).symm

variable {α : A →ₐ[k] End G} {α' : A →ₐ[k] End G'} (j : G⟦(1 : ℤ)⟧ ≅ G')
  (hj : ∀ a, (α a)⟦(1 : ℤ)⟧' ≫ j.hom = j.hom ≫ α' a)

/-- The connecting map. -/
def connecting : ActionHom (ρ.comp φ) α →ₗ[A ⊗[k] D] ActionHom τ α' :=
  ActionHom.linearMap (connectingMap δ j) (fun a x => by
    change δ ≫ (x ≫ α a)⟦(1 : ℤ)⟧' ≫ j.hom = (δ ≫ x⟦(1 : ℤ)⟧' ≫ j.hom) ≫ α' a
    rw [Functor.map_comp, assoc, assoc, assoc, hj]) fun Q x => by
      change δ ≫ ((ρ (φ Q)).unop ≫ x)⟦(1 : ℤ)⟧' ≫ j.hom = (τ Q).unop ≫ δ ≫ x⟦(1 : ℤ)⟧' ≫ j.hom
      rw [Functor.map_comp, assoc, reassoc_of% (h.δ_ρ Q)]

variable (α) in
/-- The map to horizontal sections. -/
def horizontal : ActionHom τ α →ₗ[A ⊗[k] D] ActionHom (ρ.comp φ) α :=
  ActionHom.comp q fun Q => (h.ρ_q Q).symm

theorem exact_smulEnd_connecting :
    Function.Exact (ActionHom.smulEnd α ρ d h.φ_d) (h.connecting j hj) :=
  exact_comp_connectingMap h.distinguished j

theorem exact_connecting_horizontal :
    Function.Exact (h.connecting j hj) (h.horizontal α') :=
  exact_connectingMap_comp h.distinguished j

theorem exact_horizontal_smulEnd :
    Function.Exact (h.horizontal α) (ActionHom.smulEnd α ρ d h.φ_d) :=
  exact_comp_comp h.distinguished

end IsDerivationTriangle

end CategoryTheory.Pretriangulated
