/-
Duals in a graded monoidal category: a dual of an object of degree `g` has degree `g⁻¹`.
-/
import Canon.Lemmas.TensorCat.Grading
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of homogeneous objects

For a grading `γ : TensorCat.Grading G C`:

* `TensorCat.Grading.of_forall_hom_eq_zero`: an object whose morphisms to the homogeneous
  objects of the degrees other than `g` all vanish is homogeneous of degree `g`;
* `TensorCat.Grading.of_exactPairing_right`, `TensorCat.Grading.of_exactPairing_left`: when
  the tensor product is additive, in an exact pairing of `X` and `Y` the two objects have
  inverse degrees, so that the duals of an object of degree `g` have degree `g⁻¹`;
* `TensorCat.Grading.dual_mem`: the right dual of an object of degree `g` has degree `g⁻¹`;
* `TensorCat.Grading.rightDual_mem`, `TensorCat.Grading.leftDual_mem`: the component of degree
  `1` is closed under duals.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- An object whose morphisms to the homogeneous objects of the degrees other than `g` all
vanish is homogeneous of degree `g`. -/
theorem of_forall_hom_eq_zero {g : G} {X : C}
    (h : ∀ (a : G) (Z : C), a ≠ g → γ.component a Z → ∀ f : X ⟶ Z, f = 0) :
    γ.component g X := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine γ.of_isZero g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : e.hom ≫ b.π j = 0 := h (d j) (Y j) hj (hY j) _
    calc 𝟙 (Y j) = b.ι j ≫ e.inv ≫ e.hom ≫ b.π j := by simp
      _ = 0 := by rw [h0, comp_zero, comp_zero]

variable [MonoidalPreadditive C]

/-- In an exact pairing of `X` and `Y`, so that `Y` is a right dual of `X`, if `X` is
homogeneous of degree `g` then `Y` is homogeneous of degree `g⁻¹`. -/
theorem of_exactPairing_right {g : G} (X Y : C) [ExactPairing X Y] (hX : γ.component g X) :
    γ.component g⁻¹ Y := by
  refine γ.of_forall_hom_eq_zero fun a Z ha hZ f => ?_
  have hne : (1 : G) ≠ g * a := fun h => ha (eq_inv_of_mul_eq_one_right h.symm)
  have h0 : η_ X Y ≫ X ◁ f = 0 :=
    γ.eq_zero_of_ne hne γ.unit_mem (γ.tensor_mem hX hZ) _
  have key : f = (ρ_ Y).inv ≫ Y ◁ (η_ X Y ≫ X ◁ f) ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫
      (λ_ Z).hom := by
    have h1 := ExactPairing.coevaluation_evaluation X Y
    calc f = (ρ_ Y).inv ≫ ((ρ_ Y).hom ≫ (λ_ Y).inv) ≫ (λ_ Y).hom ≫ f := by simp
      _ = (ρ_ Y).inv ≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ≫ (λ_ Y).hom ≫ f := by
          rw [h1]
      _ = _ := by
          rw [MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
          rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
            associator_inv_naturality_right_assoc]
  rw [key, h0, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

/-- In an exact pairing of `X` and `Y`, so that `X` is a left dual of `Y`, if `Y` is
homogeneous of degree `g` then `X` is homogeneous of degree `g⁻¹`. -/
theorem of_exactPairing_left {g : G} (X Y : C) [ExactPairing X Y] (hY : γ.component g Y) :
    γ.component g⁻¹ X := by
  refine γ.of_forall_hom_eq_zero fun a Z ha hZ f => ?_
  have hne : (1 : G) ≠ a * g := fun h => ha (eq_inv_of_mul_eq_one_left h.symm)
  have h0 : η_ X Y ≫ f ▷ Y = 0 :=
    γ.eq_zero_of_ne hne γ.unit_mem (γ.tensor_mem hZ hY) _
  have key : f = (λ_ X).inv ≫ (η_ X Y ≫ f ▷ Y) ▷ X ≫ (α_ Z Y X).hom ≫ Z ◁ ε_ X Y ≫
      (ρ_ Z).hom := by
    have h1 := ExactPairing.evaluation_coevaluation X Y
    calc f = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom ≫ f := by simp
      _ = (λ_ X).inv ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫ (ρ_ X).hom ≫ f := by
          rw [h1]
      _ = _ := by
          rw [MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
          rw [← rightUnitor_naturality, whisker_exchange_assoc,
            associator_naturality_left_assoc]
  rw [key, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

omit [MonoidalPreadditive C] in
/-- The right dual of an object of degree `g` has degree `g⁻¹`. -/
theorem dual_mem {g : G} {X : C} [HasRightDual X] (hX : γ.component g X) :
    γ.component g⁻¹ Xᘁ :=
  haveI := γ.monoidalPreadditive
  γ.of_exactPairing_right X Xᘁ hX

/-- The component of degree `1` of a grading is closed under right duals. -/
theorem rightDual_mem {X : C} [HasRightDual X] (hX : γ.component 1 X) : γ.component 1 Xᘁ := by
  have h := γ.of_exactPairing_right X Xᘁ hX
  rwa [inv_one] at h

/-- The component of degree `1` of a grading is closed under left duals. -/
theorem leftDual_mem {X : C} [HasLeftDual X] (hX : γ.component 1 X) : γ.component 1 (ᘁX) := by
  have h := γ.of_exactPairing_left (ᘁX) X hX
  rwa [inv_one] at h

end Grading

end TensorCat
