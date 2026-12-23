/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tilting.General.RadicalNegligible

/-!
# Tilting modules with negligible identity

In the pivotal category of the tilting modules of the restricted quantum group, assumed
spherical, the endomorphisms of a module whose identity is negligible have left and right trace
zero.

* `Tilting.leftTrace_eq_zero_and_rightTrace_eq_zero_of_id_mem_negligible`: the endomorphisms of
  a tilting module with negligible identity have left and right trace zero.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ) [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal] [IsSpherical (isTilting C ζ).FullSubcategory]

/-- Every endomorphism of a tilting module whose identity is negligible has left and right
trace zero. -/
theorem leftTrace_eq_zero_and_rightTrace_eq_zero_of_id_mem_negligible
    {T : (isTilting C ζ).FullSubcategory}
    (hT : 𝟙 T ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom T T)
    (f : T ⟶ T) : PivotalCategoryB.leftTrace f = 0 ∧ PivotalCategoryB.rightTrace f = 0 := by
  have h := (TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero (k := k) (𝟙 T)).mp
    hT f
  rw [Category.id_comp] at h
  exact ⟨h, (IsSpherical.leftTrace_eq_rightTrace f).symm.trans h⟩

end Tilting
