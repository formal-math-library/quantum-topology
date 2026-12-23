/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.PolyTorsionFree
import Mathlib.RingTheory.OreLocalization.Ring

/-!
# The skew field of fractions of a group algebra

The Ore localisation of the group algebra of a poly-torsion-free-abelian group at its nonzero
elements, in the form that the semicontinuity lemmas use: a division ring with an injective map
from the group algebra in which every element has a left denominator.
-/

namespace TopologicalFour

open OreLocalization
open scoped nonZeroDivisors

universe u v

/-- The group algebra of a poly-torsion-free-abelian group over a field has a division ring of left
fractions. -/
theorem exists_fractions (k : Type u) [Field k] {G : Type v} [Group G]
    (h : Group.IsPolyTorsionFreeAbelian G) :
    ∃ (K : Type max u v) (_ : DivisionRing K) (φ : MonoidAlgebra k G →+* K),
      Function.Injective φ ∧ ∀ x : K, ∃ d ≠ 0, ∃ r, φ d * x = φ r := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian h
  let := oreSet (k := k) (hasFolnerSets_of_isPolyTorsionFreeAbelian h)
  refine ⟨(MonoidAlgebra k G)[(MonoidAlgebra k G)⁰⁻¹], inferInstance, numeratorRingHom,
    numeratorHom_inj inf_le_left, fun x => ?_⟩
  induction x with
  | _ r s => exact ⟨s, nonZeroDivisors.coe_ne_zero s, r, OreLocalization.mul_cancel⟩

end TopologicalFour
