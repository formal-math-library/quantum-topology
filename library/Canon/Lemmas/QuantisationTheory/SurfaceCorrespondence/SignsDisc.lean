/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FiniteGroup

/-!
# The group of the two signs

The matrices `1` and `-1` of size one are a finite group of unitary matrices, so it has no Lie
algebra.

## Main definitions

* `QuantisationTheory.SurfaceCorrespondence.signMatrices`: the group.
* `QuantisationTheory.SurfaceCorrespondence.minusOne`: the sign other than one.
-/

open KTheory

namespace QuantisationTheory.SurfaceCorrespondence

/-- The two signs, as the group of the matrices `1` and `-1` of size one. -/
def signMatrices : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) where
  carrier := {u | u = 1 ∨ u = -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

instance : Finite signMatrices :=
  ((Set.finite_singleton (-1 : Matrix.unitaryGroup (Fin 1) ℂ)).insert 1).to_subtype

instance : Subsingleton (AdjointSpace signMatrices) :=
  subsingleton_adjointSpace_of_finite

/-- The sign other than one. -/
def minusOne : signMatrices :=
  ⟨-1, Or.inr rfl⟩

theorem minusOne_ne_one : minusOne ≠ 1 := fun h => by
  have h' := congrArg (fun u : signMatrices => u.1.1 0 0) h
  change -(1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 at h'
  norm_num at h'

end QuantisationTheory.SurfaceCorrespondence
