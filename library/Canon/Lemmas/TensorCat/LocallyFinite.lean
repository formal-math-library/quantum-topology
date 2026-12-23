/-
The Mathlib structures behind the classes of `Canon.TensorCat.Basic`.
-/
import Canon.TensorCat.Basic

/-!
# Structures carried by locally finite and multitensor categories

The classes `TensorCat.IsLocallyFinite` and `TensorCat.IsMultitensor` state that a category
is abelian, rigid and has a bilinear tensor product as propositions. This file turns
these propositions back into Mathlib's structures, for use with `letI` and `haveI`:

* `TensorCat.IsLocallyFinite.toAbelian`: the abelian structure, whose preadditive
  structure is the given one by definition;
* `TensorCat.IsMultitensor.rigidCategory`: a rigid structure, by choice;
* `TensorCat.IsMultitensor.exists_rightDual`, `exists_leftDual`: duals of single objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Abelian

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [inst : Preadditive C]
  [Linear k C]

/-- The abelian structure of a locally finite category. Its preadditive structure is the
given one by definition, so that no two additions on morphisms are in play. -/
@[reducible]
def IsLocallyFinite.toAbelian [h : IsLocallyFinite k C] : Abelian C :=
  { inst with
    normalMonoOfMono := by
      obtain ⟨a, rfl⟩ := h.abelian
      exact a.normalMonoOfMono
    normalEpiOfEpi := by
      obtain ⟨a, rfl⟩ := h.abelian
      exact a.normalEpiOfEpi
    has_finite_products := by
      obtain ⟨a, rfl⟩ := h.abelian
      exact a.has_finite_products
    has_kernels := by
      obtain ⟨a, rfl⟩ := h.abelian
      exact a.has_kernels
    has_cokernels := by
      obtain ⟨a, rfl⟩ := h.abelian
      exact a.has_cokernels }

/-- A locally finite category has kernels. -/
theorem IsLocallyFinite.hasKernels [IsLocallyFinite k C] : HasKernels C :=
  (IsLocallyFinite.toAbelian k C).has_kernels

/-- A locally finite category has cokernels. -/
theorem IsLocallyFinite.hasCokernels [IsLocallyFinite k C] : HasCokernels C :=
  (IsLocallyFinite.toAbelian k C).has_cokernels

/-- A locally finite category has finite biproducts. -/
theorem IsLocallyFinite.hasFiniteBiproducts [IsLocallyFinite k C] : HasFiniteBiproducts C :=
  letI := IsLocallyFinite.toAbelian k C
  Abelian.hasFiniteBiproducts

end Abelian

section Rigid

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A rigid structure on a multitensor category, chosen among those that exist. -/
@[reducible]
noncomputable def IsMultitensor.rigidCategory [h : IsMultitensor k C] : RigidCategory C :=
  Classical.choice h.rigid

variable {C}

/-- Every object of a multitensor category has a right dual. -/
theorem IsMultitensor.exists_rightDual [h : IsMultitensor k C] (X : C) :
    ∃ Y : C, Nonempty (ExactPairing X Y) := by
  obtain ⟨r⟩ := h.rigid
  exact ⟨Xᘁ, ⟨inferInstance⟩⟩

/-- Every object of a multitensor category has a left dual. -/
theorem IsMultitensor.exists_leftDual [h : IsMultitensor k C] (X : C) :
    ∃ Y : C, Nonempty (ExactPairing Y X) := by
  obtain ⟨r⟩ := h.rigid
  exact ⟨ᘁX, ⟨inferInstance⟩⟩

end Rigid

end TensorCat
