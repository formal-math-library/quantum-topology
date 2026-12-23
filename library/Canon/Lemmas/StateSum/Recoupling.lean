/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TwoThree

/-!
# A flip is a change of the bracketing

A quadrilateral with its four corners in increasing order is cut in two ways.  Either way gives a
morphism from the object of the long edge to the tensor product of the objects of the other three,
and completeness expands one kind in the other, the coefficients being the weights of the
tetrahedron of the flip, positive in one direction and negative in the other.  Hence the weights
of the two signs are inverse to each other.

## Main results

* `StateSum.tree_eq_sum_posWeight`: the first bracketing in terms of the second.
* `StateSum.tree_eq_sum_negWeight`: the second in terms of the first.
* `StateSum.sum_posWeight_mul_negWeight_eq_tr`: a flip and the flip back.
* `StateSum.sum_negWeight_mul_posWeight_eq_tr`: a flip back and the flip.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k)

section Positive

variable {J : Type*} (A : Finset J) {e : J → C} {a b c d f : C} {κ μ : J → Type*}
  [∀ j, Fintype (κ j)] [∀ j, Fintype (μ j)]
  (b₀ : ∀ j, κ j → (e j ⟶ d ⊗ c)) (c₀ : ∀ j, κ j → (d ⊗ c ⟶ e j))
  (b₂ : ∀ j, μ j → (f ⟶ e j ⊗ a)) (c₂ : ∀ j, μ j → (e j ⊗ a ⟶ f))
  (hcompl : ∑ j ∈ A, tr (e j) (𝟙 (e j)) • ∑ i, c₀ j i ≫ b₀ j i = 𝟙 (d ⊗ c))
  (h₂ : ∀ j ∈ A, IsDualPair (tracePairing tr f (e j ⊗ a)) (b₂ j) (c₂ j))

include hcompl h₂

/-- **The first bracketing in terms of the second**, by positive weights. -/
theorem tree_eq_sum_posWeight (x₁ : f ⟶ d ⊗ b) (x₃ : b ⟶ c ⊗ a) :
    x₁ ≫ d ◁ x₃ ≫ (α_ d c a).inv =
      ∑ j ∈ A, tr (e j) (𝟙 (e j)) • ∑ i, ∑ l,
        posWeight tr a b c d (e j) f x₁ x₃ (c₀ j i) (c₂ j l) • (b₂ j l ≫ b₀ j i ▷ a) := by
  conv_lhs => rw [← Category.comp_id (x₁ ≫ d ◁ x₃ ≫ (α_ d c a).inv), ← id_whiskerRight, ← hcompl]
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Linear.comp_smul, comp_whiskerRight]
  refine Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Category.assoc]
  conv_lhs => rw [← (h₂ j hj).1 ((x₁ ≫ d ◁ x₃ ≫ (α_ d c a).inv) ≫ c₀ j i ▷ a)]
  simp only [Preadditive.sum_comp, Linear.smul_comp, tracePairing_apply, posWeight, Category.assoc]

/-- **A flip and the flip back**: positive weights times negative weights, summed over the new
edge and the new triangles. -/
theorem sum_posWeight_mul_negWeight_eq_tr {b' : C} (x₁ : f ⟶ d ⊗ b) (x₃ : b ⟶ c ⊗ a)
    (y₁ : d ⊗ b' ⟶ f) (y₃ : c ⊗ a ⟶ b') :
    ∑ j ∈ A, tr (e j) (𝟙 (e j)) * ∑ i, ∑ l,
        posWeight tr a b c d (e j) f x₁ x₃ (c₀ j i) (c₂ j l) *
          negWeight tr a b' c d (e j) f (b₀ j i) (b₂ j l) y₁ y₃ =
      tr f (x₁ ≫ d ◁ (x₃ ≫ y₃) ≫ y₁) := by
  have h := congrArg (fun z => tr f (z ≫ (α_ d c a).hom ≫ d ◁ y₃ ≫ y₁))
    (tree_eq_sum_posWeight tr A b₀ c₀ b₂ c₂ hcompl h₂ x₁ x₃)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Preadditive.sum_comp, Linear.smul_comp,
    map_sum, map_smul, smul_eq_mul] at h
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h]
  simp only [negWeight]

end Positive

section Negative

variable {J : Type*} (A : Finset J) {b : J → C} {a c d e f : C} {κ μ : J → Type*}
  [∀ j, Fintype (κ j)] [∀ j, Fintype (μ j)]
  (b₁ : ∀ j, κ j → (f ⟶ d ⊗ b j)) (c₁ : ∀ j, κ j → (d ⊗ b j ⟶ f))
  (b₃ : ∀ j, μ j → (b j ⟶ c ⊗ a)) (c₃ : ∀ j, μ j → (c ⊗ a ⟶ b j))
  (hcompl : ∑ j ∈ A, tr (b j) (𝟙 (b j)) • ∑ i, c₃ j i ≫ b₃ j i = 𝟙 (c ⊗ a))
  (h₁ : ∀ j ∈ A, IsDualPair (tracePairing tr f (d ⊗ b j)) (b₁ j) (c₁ j))

include hcompl h₁

/-- **The second bracketing in terms of the first**, by negative weights. -/
theorem tree_eq_sum_negWeight (x₀ : e ⟶ d ⊗ c) (x₂ : f ⟶ e ⊗ a) :
    x₂ ≫ x₀ ▷ a ≫ (α_ d c a).hom =
      ∑ j ∈ A, tr (b j) (𝟙 (b j)) • ∑ i, ∑ l,
        negWeight tr a (b j) c d e f x₀ x₂ (c₁ j l) (c₃ j i) • (b₁ j l ≫ d ◁ b₃ j i) := by
  conv_lhs => rw [← Category.comp_id (x₂ ≫ x₀ ▷ a ≫ (α_ d c a).hom),
    ← MonoidalCategory.whiskerLeft_id, ← hcompl]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Linear.comp_smul, MonoidalCategory.whiskerLeft_comp]
  refine Finset.sum_congr rfl fun j hj => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Category.assoc]
  conv_lhs => rw [← (h₁ j hj).1 ((x₂ ≫ x₀ ▷ a ≫ (α_ d c a).hom) ≫ d ◁ c₃ j i)]
  simp only [Preadditive.sum_comp, Linear.smul_comp, tracePairing_apply, negWeight, Category.assoc]

/-- **A flip back and the flip**: negative weights times positive weights, summed over the new
edge and the new triangles. -/
theorem sum_negWeight_mul_posWeight_eq_tr {e' : C} (x₀ : e ⟶ d ⊗ c) (x₂ : f ⟶ e ⊗ a)
    (y₀ : d ⊗ c ⟶ e') (y₂ : e' ⊗ a ⟶ f) :
    ∑ j ∈ A, tr (b j) (𝟙 (b j)) * ∑ i, ∑ l,
        negWeight tr a (b j) c d e f x₀ x₂ (c₁ j l) (c₃ j i) *
          posWeight tr a (b j) c d e' f (b₁ j l) (b₃ j i) y₀ y₂ =
      tr f (x₂ ≫ (x₀ ≫ y₀) ▷ a ≫ y₂) := by
  have h := congrArg (fun z => tr f (z ≫ (α_ d c a).inv ≫ y₀ ▷ a ≫ y₂))
    (tree_eq_sum_negWeight tr A b₁ c₁ b₃ c₃ hcompl h₁ x₀ x₂)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Preadditive.sum_comp, Linear.smul_comp,
    map_sum, map_smul, smul_eq_mul] at h
  rw [comp_whiskerRight, Category.assoc, h]
  simp only [posWeight]

end Negative

end StateSum
