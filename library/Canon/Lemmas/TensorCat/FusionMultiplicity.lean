import Canon.TensorCat.Basic
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Multiplicities of simple objects in a fusion category

The lemmas of `Canon.Lemmas.Semisimple` restated for the classes of `Canon.TensorCat.Basic`
over an algebraically closed field `k`: the unit object and the duals of simple objects are
simple, multiplicities can be counted by morphisms in either direction, and the fusion
multiplicities `dim Hom(Z, X ⊗ Y)` satisfy Frobenius reciprocity and, with a braiding, are
symmetric. Duals are given by Mathlib's `ExactPairing`, so that the lemmas apply to the chosen
duals of a `RigidCategory` and to any other duals.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace TensorCat

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A direct sum of finitely many simple objects, given by a bilimit bicone, is isomorphic to
a chosen biproduct `⨁ S` of finitely many simple objects. -/
theorem IsSemisimpleObject.exists_iso_biproduct {X : C}
    (h : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ (n : ℕ) (S : Fin n → C) (_ : HasBiproduct S) (_ : ∀ i, Simple (S i)),
      Nonempty (X ≅ ⨁ S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  have : HasBiproduct S := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨n, S, this, hS, ⟨e ≪≫ (biproduct.uniqueUpToIso S hb)⟩⟩

end

section LocallyFinite

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

/-- In a locally finite semisimple linear category over an algebraically closed field, a simple
object `W` occurs in an object `X` with the same multiplicity whether counted by morphisms
`W ⟶ X` or `X ⟶ W`. -/
theorem finrank_hom_simple_comm (X W : C) [Simple W] :
    finrank k (W ⟶ X) = finrank k (X ⟶ W) := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ :=
    IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k X)
  exact Semisimple.finrank_hom_comm_of_iso_biproduct e W

include k in
/-- In a locally finite semisimple linear category over an algebraically closed field, an
object with one-dimensional endomorphism space is simple. -/
theorem simple_of_finrank_end_eq_one (X : C) (h : finrank k (X ⟶ X) = 1) : Simple X := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k X)
  exact Semisimple.simple_of_finrank_end_eq_one (k := k) e h

end LocallyFinite

section Tensor

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

include k in
/-- The unit object of a semisimple tensor category (for instance a fusion category) over an
algebraically closed field is simple. -/
theorem simple_unit [IsTensor k C] [IsSemisimple C] : Simple (𝟙_ C) := by
  refine simple_of_finrank_end_eq_one k (𝟙_ C) ?_
  have h := IsTensor.unit_end (k := k) (C := C)
  have := (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C))) h).finrank_eq
  rw [finrank_self] at this
  exact this.symm

variable [IsMultitensor k C] [IsSemisimple C]

include k in
/-- In a semisimple multitensor category, if `(Y, Y')` is an exact pairing and `Y` is simple,
then `Y'` is simple: the dual of a simple object is simple. -/
theorem simple_of_exactPairing_left (Y Y' : C) [Simple Y] [ExactPairing Y Y'] : Simple Y' := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k Y')
  exact Semisimple.simple_of_exactPairing_left k Y Y' e

include k in
/-- In a semisimple multitensor category, if `(Y, Y')` is an exact pairing and `Y'` is simple,
then `Y` is simple. -/
theorem simple_of_exactPairing_right (Y Y' : C) [Simple Y'] [ExactPairing Y Y'] : Simple Y := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k Y)
  exact Semisimple.simple_of_exactPairing_right k Y Y' e

/-- In a semisimple multitensor category, the unit occurs exactly once in `Y ⊗ Y'` for `Y`
simple and `(Y, Y')` an exact pairing. -/
theorem finrank_unit_hom_tensor_dual (Y Y' : C) [Simple Y] [ExactPairing Y Y'] :
    finrank k (𝟙_ C ⟶ Y ⊗ Y') = 1 := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  exact Semisimple.finrank_unit_hom_tensor_of_simple Y Y'

/-- Frobenius reciprocity in a semisimple multitensor category: for `X` simple and an exact
pairing `(Y', Y)`, `dim Hom(Z, X ⊗ Y) = dim Hom(X, Z ⊗ Y')`. -/
theorem finrank_hom_tensor_eq_finrank_hom_tensor_dual (X Y Y' Z : C) [Simple X]
    [ExactPairing Y' Y] : finrank k (Z ⟶ X ⊗ Y) = finrank k (X ⟶ Z ⊗ Y') := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct
    (exists_bicone_simple k (Z ⊗ Y'))
  exact Semisimple.finrank_hom_tensor_eq_finrank_hom_tensor_dual X Y Y' Z e

/-- Frobenius reciprocity in a braided semisimple multitensor category, with a right dual `Y'`
of `Y`: `dim Hom(Z, X ⊗ Y) = dim Hom(X, Z ⊗ Y')` for `X` simple. -/
theorem finrank_hom_tensor_eq_finrank_hom_tensor_rightDual [BraidedCategory C] (X Y Y' Z : C)
    [Simple X] [ExactPairing Y Y'] : finrank k (Z ⟶ X ⊗ Y) = finrank k (X ⟶ Z ⊗ Y') :=
  letI := BraidedCategory.exactPairing_swap Y Y'
  finrank_hom_tensor_eq_finrank_hom_tensor_dual k X Y Y' Z

omit [IsAlgClosed k] [IsMultitensor k C] [IsSemisimple C] in
/-- In a braided linear category, `dim Hom(Z, X ⊗ Y) = dim Hom(Z, Y ⊗ X)`. -/
theorem finrank_hom_tensor_comm [BraidedCategory C] (X Y Z : C) :
    finrank k (Z ⟶ X ⊗ Y) = finrank k (Z ⟶ Y ⊗ X) :=
  (Linear.homCongr k (Iso.refl Z) (β_ X Y)).finrank_eq

end Tensor

end TensorCat
