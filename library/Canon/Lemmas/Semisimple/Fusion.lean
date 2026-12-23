import Canon.Lemmas.Semisimple.Multiplicity
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Multiplicities in tensor products of a linear monoidal category with duals

Let `C` be a monoidal linear category over an algebraically closed field `k` with
finite-dimensional spaces of morphisms. Semisimplicity of an object is given, as in
`Canon.Lemmas.Semisimple.Multiplicity`, by an isomorphism with a finite biproduct of simple
objects, and duals by Mathlib's `ExactPairing`.

## Main results

* `CategoryTheory.Semisimple.tensorRightHomLinearEquiv`, `tensorLeftHomLinearEquiv`: the
  adjunction bijections of an exact pairing are linear.
* `CategoryTheory.Semisimple.finrank_unit_hom_tensor_of_simple`: the unit occurs once in
  `Y ⊗ Y'` for `Y` simple.
* `CategoryTheory.Semisimple.finrank_hom_tensor_eq_finrank_hom_tensor_dual`: Frobenius
  reciprocity `dim (Z ⟶ X ⊗ Y) = dim (X ⟶ Z ⊗ Y')`.
* `CategoryTheory.Semisimple.simple_of_exactPairing_left`: the dual of a simple object is simple.
* `CategoryTheory.Semisimple.coevaluation_comp_ne_zero`: the coevaluation of a simple object
  followed by a nonzero morphism to the unit is nonzero; this is the non-vanishing of
  dimensions of simple objects.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The bijection `(X ⊗ Y ⟶ Z) ≃ (X ⟶ Z ⊗ Y')` of an exact pairing `(Y, Y')`, as a linear
equivalence. -/
noncomputable def tensorRightHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorRightHomEquiv]
    map_smul' := fun r f => by simp [tensorRightHomEquiv] }

/-- The bijection `(Y' ⊗ X ⟶ Z) ≃ (X ⟶ Y ⊗ Z)` of an exact pairing `(Y, Y')`, as a linear
equivalence. -/
noncomputable def tensorLeftHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' := fun f g => by simp [tensorLeftHomEquiv]
    map_smul' := fun r f => by simp [tensorLeftHomEquiv] }

/-- For an exact pairing `(Y, Y')`, morphisms `𝟙 ⟶ Y ⊗ Y'` correspond to endomorphisms of
`Y`. -/
theorem finrank_unit_hom_tensor (Y Y' : C) [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Y') = finrank k (Y ⟶ Y) := by
  rw [← (tensorRightHomLinearEquiv (k := k) (𝟙_ C) Y Y' Y).finrank_eq]
  exact (Linear.homCongr k (λ_ Y) (Iso.refl Y)).finrank_eq

/-- For an exact pairing `(Y, Y')`, morphisms `Y' ⊗ Y ⟶ 𝟙` correspond to endomorphisms of
`Y`. -/
theorem finrank_tensor_hom_unit (Y Y' : C) [ExactPairing Y Y'] :
    finrank k (Y' ⊗ Y ⟶ 𝟙_ C) = finrank k (Y ⟶ Y) := by
  rw [(tensorLeftHomLinearEquiv (k := k) Y Y Y' (𝟙_ C)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl Y) (ρ_ Y)).finrank_eq

/-- The two objects of an exact pairing have endomorphism spaces of the same dimension. -/
theorem finrank_end_eq_of_exactPairing (Y Y' : C) [ExactPairing Y Y'] :
    finrank k (Y' ⟶ Y') = finrank k (Y ⟶ Y) := by
  rw [← finrank_tensor_hom_unit (k := k) Y Y',
    (tensorRightHomLinearEquiv (k := k) Y' Y Y' (𝟙_ C)).finrank_eq]
  exact (Linear.homCongr k (Iso.refl Y') (λ_ Y')).finrank_eq.symm

omit [Linear k C] [MonoidalLinear k C] in
/-- The coevaluation of an exact pairing on a nonzero object is nonzero. -/
theorem coevaluation_ne_zero (Y Y' : C) [ExactPairing Y Y'] (hY : 𝟙 Y ≠ 0) : η_ Y Y' ≠ 0 := by
  intro h
  have := ExactPairing.evaluation_coevaluation Y Y'
  rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at this
  apply hY
  have h2 : (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (ρ_ Y).hom = 𝟙 Y := by simp
  rw [← h2, ← this]; simp

omit [Linear k C] [MonoidalLinear k C] in
/-- The evaluation of an exact pairing on a nonzero object is nonzero. -/
theorem evaluation_ne_zero (Y Y' : C) [ExactPairing Y Y'] (hY : 𝟙 Y ≠ 0) : ε_ Y Y' ≠ 0 := by
  intro h
  have := ExactPairing.evaluation_coevaluation Y Y'
  rw [h, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at this
  apply hY
  have h2 : (λ_ Y).inv ≫ ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ (ρ_ Y).hom = 𝟙 Y := by simp
  rw [← h2, ← this]; simp

section Fusion

variable [HasKernels C]
variable {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)]

section

variable [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- A simple object `Y` and an object `Y'` in exact pairing with it: the unit occurs exactly
once in `Y ⊗ Y'`, counted by morphisms from the unit. -/
theorem finrank_unit_hom_tensor_of_simple (Y Y' : C) [Simple Y] [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Y') = 1 := by
  rw [finrank_unit_hom_tensor, finrank_endomorphism_simple_eq_one k Y]

/-- **Frobenius reciprocity for multiplicities.** For an exact pairing `(Y', Y)`, a simple
object `X` and `Z ⊗ Y'` a finite biproduct of simple objects, the multiplicity of `Z` in
`X ⊗ Y` (morphisms `Z ⟶ X ⊗ Y`) equals the multiplicity of `X` in `Z ⊗ Y'`. -/
theorem finrank_hom_tensor_eq_finrank_hom_tensor_dual (X Y Y' Z : C) [Simple X]
    [ExactPairing Y' Y] (e : Z ⊗ Y' ≅ ⨁ S) :
    finrank k (Z ⟶ X ⊗ Y) = finrank k (X ⟶ Z ⊗ Y') := by
  rw [← (tensorRightHomLinearEquiv (k := k) Z Y' Y X).finrank_eq,
    finrank_hom_comm_of_iso_biproduct e X]

end

/-- In an exact pairing `(Y, Y')` with `Y` simple and `Y'` a finite biproduct of simple objects,
`Y'` is simple. -/
theorem simple_of_exactPairing_left (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (Y Y' : C) [Simple Y] [ExactPairing Y Y'] (e : Y' ≅ ⨁ S) :
    Simple Y' :=
  simple_of_finrank_end_eq_one (k := k) e
    ((finrank_end_eq_of_exactPairing Y Y').trans (finrank_endomorphism_simple_eq_one k Y))

/-- In an exact pairing `(Y, Y')` with `Y'` simple and `Y` a finite biproduct of simple objects,
`Y` is simple. -/
theorem simple_of_exactPairing_right (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (Y Y' : C) [Simple Y'] [ExactPairing Y Y'] (e : Y ≅ ⨁ S) :
    Simple Y :=
  simple_of_finrank_end_eq_one (k := k) e
    ((finrank_end_eq_of_exactPairing Y Y').symm.trans (finrank_endomorphism_simple_eq_one k Y'))

/-- **Non-vanishing of dimensions.** Let `X` be simple with the unit simple, `(X, X')` an exact
pairing and `X ⊗ X'` a finite biproduct of simple objects. Then the composite of the
coevaluation `𝟙 ⟶ X ⊗ X'` with any nonzero morphism `X ⊗ X' ⟶ 𝟙` is nonzero. -/
theorem coevaluation_comp_ne_zero (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsAlgClosed k] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    (X X' : C) [Simple X] [Simple (𝟙_ C)] [ExactPairing X X']
    (e : X ⊗ X' ≅ ⨁ S) {ε' : X ⊗ X' ⟶ 𝟙_ C} (hε' : ε' ≠ 0) : η_ X X' ≫ ε' ≠ 0 :=
  comp_ne_zero_of_finrank_eq_one (k := k) e (𝟙_ C) (finrank_unit_hom_tensor_of_simple X X')
    (coevaluation_ne_zero X X' (id_nonzero X)) hε'

end Fusion

end CategoryTheory.Semisimple
