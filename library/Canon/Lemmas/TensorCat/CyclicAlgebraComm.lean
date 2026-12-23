import Canon.Lemmas.BraidRep.ShiftCentral
import Canon.Lemmas.TensorCat.CyclicAlgebra
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Commutativity of the cyclic algebra of an object with trivial self-braiding

Let `z` be an object of a braided monoidal category whose braiding with itself is the identity.
Every morphism `φ : z^{⊗(m+1)} ⟶ 𝟙` is then central
(`BraidRep.whiskerRight_comp_leftUnitor_hom_of_braiding_eq_id`), and the cyclic algebra
`A = 𝟙 ⊕ z ⊕ ⋯ ⊕ z^{⊗m}` that it defines (`TensorCat.CyclicAlgebra.monObj`) is commutative.

For each summand `z^{⊗i}` the two morphisms `z^{⊗i} ⊗ A ⟶ A` given by multiplication on the
left and, after the braiding, on the right, both commute with the shift and agree on the unit,
so they are equal (`TensorCat.CyclicAlgebra.eq_of_whiskerLeft_shift_comp`).

## Main results

* `TensorCat.CyclicAlgebra.braiding_comp_mul`: the braiding followed by the multiplication is
  the multiplication.
* `TensorCat.CyclicAlgebra.isCommMonObj`: the cyclic algebra is a commutative monoid object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep FrobeniusSchur

universe v u

namespace TensorCat

namespace CyclicAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] (z : C) (m : ℕ)
  (φ : tensorPow z (m + 1) ⟶ 𝟙_ C)

/-- Morphisms out of `A ⊗ Y` are determined by their restrictions to the summands of `A`. -/
theorem hom_ext_whiskerRight {X Y : C} {f g : obj z m ⊗ X ⟶ Y}
    (h : ∀ i, incl z m i ▷ X ≫ f = incl z m i ▷ X ≫ g) : f = g := by
  have key : ∀ u : obj z m ⊗ X ⟶ Y, u = ∑ i, proj z m i ▷ X ≫ incl z m i ▷ X ≫ u := fun u => by
    simp only [← comp_whiskerRight_assoc]
    rw [← Preadditive.sum_comp, ← sum_whiskerRight, sum_proj_incl, id_whiskerRight,
      Category.id_comp]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

variable [BraidedCategory C]

/-- In the cyclic algebra of an object `z` whose braiding with itself is the identity,
multiplying on the right by a summand `z^{⊗N}`, after the braiding, commutes with the shift in
the same way as multiplying by it on the left. -/
theorem whiskerLeft_shift_comp_braiding_mul (hβ : (β_ z z).hom = 𝟙 (z ⊗ z))
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) {N : ℕ}
    (p : tensorPow z N ⟶ obj z m) :
    tensorPow z N ◁ shift z m φ ≫ (β_ (tensorPow z N) (obj z m)).hom ≫ obj z m ◁ p ≫
        mul z m φ =
      (α_ (tensorPow z N) z (obj z m)).inv ≫ (tensorPowShift z N).hom ▷ obj z m ≫
        (α_ z (tensorPow z N) (obj z m)).hom ≫
          z ◁ ((β_ (tensorPow z N) (obj z m)).hom ≫ obj z m ◁ p ≫ mul z m φ) ≫
            shift z m φ := by
  have hs : shift z m φ = gen z m φ ▷ obj z m ≫ mul z m φ := (gen_whiskerRight_mul z m φ hφ).symm
  have h1 : tensorPow z N ◁ shift z m φ ≫ (β_ (tensorPow z N) (obj z m)).hom ≫ obj z m ◁ p ≫
      mul z m φ = (β_ (tensorPow z N) (z ⊗ obj z m)).hom ≫ (α_ z (obj z m) (tensorPow z N)).hom ≫
        gen z m φ ▷ (obj z m ⊗ tensorPow z N) ≫ obj z m ◁ (obj z m ◁ p ≫ mul z m φ) ≫
          mul z m φ := by
    rw [BraidedCategory.braiding_naturality_right_assoc, hs, comp_whiskerRight, Category.assoc,
      ← whisker_exchange_assoc, mul_assoc z m φ hφ, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, associator_naturality_right_assoc, associator_naturality_left_assoc]
  have h2 : (β_ (tensorPow z N) (z ⊗ obj z m)).hom =
      (α_ (tensorPow z N) z (obj z m)).inv ≫ (tensorPowShift z N).hom ▷ obj z m ≫
        (α_ z (tensorPow z N) (obj z m)).hom ≫ z ◁ (β_ (tensorPow z N) (obj z m)).hom ≫
          (α_ z (obj z m) (tensorPow z N)).inv := by
    rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorPow_hom_of_braiding_eq_id z hβ N]
  rw [h1, h2, hs, MonoidalCategory.whiskerLeft_comp z (β_ (tensorPow z N) (obj z m)).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]

/-- **The cyclic algebra of an object with trivial self-braiding is commutative**: the braiding
of `A` with itself followed by the multiplication is the multiplication. -/
theorem braiding_comp_mul (hβ : (β_ z z).hom = 𝟙 (z ⊗ z))
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    (β_ (obj z m) (obj z m)).hom ≫ mul z m φ = mul z m φ := by
  refine hom_ext_whiskerRight z m fun i => ?_
  rw [BraidedCategory.braiding_naturality_left_assoc, incl_whiskerRight_mul]
  refine eq_of_whiskerLeft_shift_comp z m φ
    (whiskerLeft_shift_comp_braiding_mul z m φ hβ hφ (incl z m i)) (whiskerLeft_comp_act _ _) ?_
  rw [whiskerLeft_unit_act, pow_val, BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc, unit_whiskerRight_mul, leftUnitor_naturality,
    braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc]

/-- The cyclic algebra of an object whose braiding with itself is the identity is a commutative
monoid object. -/
theorem isCommMonObj (hβ : (β_ z z).hom = 𝟙 (z ⊗ z))
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    letI := monObj z m φ hφ
    IsCommMonObj (obj z m) :=
  letI := monObj z m φ hφ
  ⟨braiding_comp_mul z m φ hβ hφ⟩

end CyclicAlgebra

end TensorCat
