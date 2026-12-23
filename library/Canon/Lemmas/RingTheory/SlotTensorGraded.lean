import Canon.Lemmas.RingTheory.SlotTensor
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Degrees in the quotient of a tensor power

For a graded commutative ring `R`, the multiplication of all slots of the quotient
`SlotTensor.Glued s x` of a tensor power of `R` sends a sum of products of homogeneous elements
put in the slots, whose degrees add up to `n`, to an element of degree `n` of `R`.
-/

namespace SlotTensor

variable {R : Type*} [CommRing R] {ι : Type*} (s : ι → R →+* R) {m : ℕ} (x : Fin m → ι)
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- The multiplication of all slots sends a sum of products of homogeneous elements put in the
slots, of degrees adding up to `n`, to an element of degree `n`. -/
theorem mulAll_mem {n : ℤ} {y : Glued s x}
    (hy : y ∈ AddSubgroup.closure {y : Glued s x | ∃ (r : Fin (m + 1) → R)
      (e : Fin (m + 1) → ℤ), (∀ k, r k ∈ 𝒜 (e k)) ∧ ∑ k, e k = n ∧
        y = ∏ k, slotHom s x k (r k)}) :
    mulAll s x y ∈ 𝒜 n := by
  refine AddSubgroup.closure_induction (p := fun y _ => mulAll s x y ∈ 𝒜 n) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨r, e, hr, he, rfl⟩
    rw [map_prod, ← he]
    simp only [mulAll_slotHom]
    exact SetLike.prod_mem_graded 𝒜 e r fun k _ => hr k
  · rw [map_zero]
    exact zero_mem _
  · intro y y' _ _ h h'
    rw [map_add]
    exact add_mem h h'
  · intro y _ h
    rw [map_neg]
    exact neg_mem h

end SlotTensor
