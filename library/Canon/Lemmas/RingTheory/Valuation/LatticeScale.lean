import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Multiples of lattices

A basis of a vector space over a field with a valuation ring `𝒱` spans a lattice over `𝒱`. If the
values are those of a subfield, then each lattice has a multiple by a number of the subfield that is
in a given one, but not in its maximal multiple.

## Main result

* `ValuationSubring.exists_forall_mul_repr_mem`
-/

open Module

namespace ValuationSubring

variable {F K : Type*} [Field F] {𝒱 : ValuationSubring F} {M : Type*} [AddCommGroup M] [Module F M]
  {n : ℕ} {e₀ e : Basis (Fin n) F M}

/-- **A lattice has a multiple** that is in another one, but not in its maximal multiple. -/
theorem exists_forall_mul_repr_mem [Field K] [Algebra K F]
    (hK : ∀ z : F, z ≠ 0 → ∃ r : K, 𝒱.valuation (algebraMap K F r * z) = 1) [NeZero n] :
    ∃ r : K, r ≠ 0 ∧ (∀ i j, algebraMap K F r * e₀.repr (e i) j ∈ 𝒱) ∧
      ∃ i j, 𝒱.valuation (algebraMap K F r * e₀.repr (e i) j) = 1 := by
  obtain ⟨⟨i, j⟩, h1⟩ := Finite.exists_max fun p : Fin n × Fin n =>
    𝒱.valuation (e₀.repr (e p.1) p.2)
  have h0 : e₀.repr (e i) j ≠ 0 := fun h => by
    refine e.ne_zero 0 ((LinearEquiv.map_eq_zero_iff e₀.repr).1 (Finsupp.ext fun l => ?_))
    have h2 : 𝒱.valuation (e₀.repr (e 0) l) ≤ 𝒱.valuation (e₀.repr (e i) j) := h1 (0, l)
    rwa [h, map_zero 𝒱.valuation, le_zero_iff, map_eq_zero] at h2
  obtain ⟨r, hr⟩ := hK _ h0
  refine ⟨r, fun h => ?_, fun i' j' => (𝒱.valuation_le_one_iff _).1 ?_, i, j, hr⟩
  · simp [h] at hr
  · rw [map_mul] at hr ⊢
    exact (mul_le_mul_right (h1 (i', j')) _).trans_eq hr

end ValuationSubring
