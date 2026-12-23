import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimensions of Hom spaces into direct sums

In a linear category with finite-dimensional Hom spaces we compute the dimension of Hom spaces
into finite biproducts, and, over an algebraically closed field, from a simple object into a
biproduct of simple objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace Canon.HomFinrank

/-- Endomorphisms of the unit object of a monoidal category commute. -/
theorem unit_end_comm {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (f g : 𝟙_ D ⟶ 𝟙_ D) : f ≫ g = g ≫ f := by
  have h := (whisker_exchange f g).symm
  rw [MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerRight_id, unitors_equal,
    unitors_inv_equal] at h
  apply (cancel_epi (ρ_ (𝟙_ D)).hom).1
  apply (cancel_mono (ρ_ (𝟙_ D)).inv).1
  simpa using h

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Morphisms into a finite biproduct are families of morphisms, linearly. -/
noncomputable def homBiproductEquiv {J : Type} [Finite J] (X : C) (f : J → C) [HasBiproduct f] :
    (X ⟶ ⨁ f) ≃ₗ[k] ∀ j, X ⟶ f j where
  toFun φ j := φ ≫ biproduct.π f j
  invFun φ := biproduct.lift φ
  map_add' φ ψ := by ext j; simp
  map_smul' r φ := by ext j; simp
  left_inv φ := by ext j; simp
  right_inv φ := by ext j; simp

/-- Morphisms out of a finite biproduct are families of morphisms, linearly. -/
noncomputable def biproductHomEquiv {J : Type} [Finite J] (f : J → C) [HasBiproduct f] (X : C) :
    (⨁ f ⟶ X) ≃ₗ[k] ∀ j, f j ⟶ X where
  toFun φ j := biproduct.ι f j ≫ φ
  invFun φ := biproduct.desc φ
  map_add' φ ψ := by ext j; simp
  map_smul' r φ := by ext j; simp
  left_inv φ := by ext j; simp
  right_inv φ := by ext j; simp

section Adjunction

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- `tensorLeftHomEquiv` is linear. -/
noncomputable def tensorLeftLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorLeftHomEquiv]
    map_smul' := fun r f => by simp [tensorLeftHomEquiv] }

/-- `tensorRightHomEquiv` is linear. -/
noncomputable def tensorRightLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorRightHomEquiv]
    map_smul' := fun r f => by simp [tensorRightHomEquiv] }

end Adjunction

variable {k}

theorem finrank_hom_congr {X Y W Z : C} (e : X ≅ Y) (e' : W ≅ Z) :
    finrank k (X ⟶ W) = finrank k (Y ⟶ Z) :=
  LinearEquiv.finrank_eq (Linear.homCongr k e e')

section Dual

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Taking duals of morphisms preserves dimensions of Hom spaces. -/
theorem finrank_hom_dual (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y'] :
    finrank k (Y' ⟶ X') = finrank k (X ⟶ Y) :=
  calc finrank k (Y' ⟶ X') = finrank k (Y' ⊗ 𝟙_ C ⟶ X') :=
        finrank_hom_congr (ρ_ Y').symm (Iso.refl X')
    _ = finrank k (𝟙_ C ⟶ Y ⊗ X') :=
        (tensorLeftLinearEquiv k (𝟙_ C) Y Y' X').finrank_eq
    _ = finrank k (𝟙_ C ⊗ X ⟶ Y) := (tensorRightLinearEquiv k (𝟙_ C) X X' Y).finrank_eq.symm
    _ = finrank k (X ⟶ Y) := finrank_hom_congr (λ_ X) (Iso.refl Y)

/-- Morphisms from the unit into `Y ⊗ Z` correspond to morphisms from the dual of `Y` to `Z`. -/
theorem finrank_hom_unit_tensor (Y Y' Z : C) [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Z) = finrank k (Y' ⟶ Z) :=
  calc finrank k (𝟙_ C ⟶ Y ⊗ Z) = finrank k (Y' ⊗ 𝟙_ C ⟶ Z) :=
        (tensorLeftLinearEquiv k (𝟙_ C) Y Y' Z).finrank_eq.symm
    _ = finrank k (Y' ⟶ Z) := finrank_hom_congr (ρ_ Y') (Iso.refl Z)

/-- Morphisms from `Z ⊗ Y` to the unit correspond to morphisms from `Z` to the dual of `Y`. -/
theorem finrank_hom_tensor_unit (Y Y' Z : C) [ExactPairing Y Y'] :
    finrank k (Z ⊗ Y ⟶ 𝟙_ C) = finrank k (Z ⟶ Y') :=
  calc finrank k (Z ⊗ Y ⟶ 𝟙_ C) = finrank k (Z ⟶ 𝟙_ C ⊗ Y') :=
        (tensorRightLinearEquiv k Z Y Y' (𝟙_ C)).finrank_eq
    _ = finrank k (Z ⟶ Y') := finrank_hom_congr (Iso.refl Z) (λ_ Y')

end Dual

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

theorem finrank_hom_biproduct {J : Type} [Fintype J] (X : C) (f : J → C) [HasBiproduct f] :
    finrank k (X ⟶ ⨁ f) = ∑ j, finrank k (X ⟶ f j) := by
  rw [LinearEquiv.finrank_eq (homBiproductEquiv k X f), Module.finrank_pi_fintype]

theorem finrank_biproduct_hom {J : Type} [Fintype J] (f : J → C) [HasBiproduct f] (X : C) :
    finrank k (⨁ f ⟶ X) = ∑ j, finrank k (f j ⟶ X) := by
  rw [LinearEquiv.finrank_eq (biproductHomEquiv k f X), Module.finrank_pi_fintype]

open scoped Classical in
/-- Over an algebraically closed field, the dimension of Hom from a simple object into a finite
direct sum of simple objects counts the summands isomorphic to it. -/
theorem finrank_hom_biproduct_simple [IsAlgClosed k] [HasKernels C] {J : Type} [Fintype J]
    (S : C) [Simple S] (f : J → C) [∀ j, Simple (f j)] [HasBiproduct f] :
    finrank k (S ⟶ ⨁ f) = (Finset.univ.filter fun j => Nonempty (S ≅ f j)).card := by
  rw [finrank_hom_biproduct, Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => finrank_hom_simple_simple k S (f j)

variable [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

theorem finrank_hom_tensor_biproduct {I J : Type} [Fintype I] [Fintype J] (U : C)
    (f : I → C) (g : J → C) :
    finrank k (U ⟶ (⨁ f) ⊗ (⨁ g)) = ∑ i, ∑ j, finrank k (U ⟶ f i ⊗ g j) := by
  rw [finrank_hom_congr (Iso.refl U) (rightDistributor f (⨁ g)), finrank_hom_biproduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_hom_congr (Iso.refl U) (leftDistributor (f i) g), finrank_hom_biproduct]

end Canon.HomFinrank
