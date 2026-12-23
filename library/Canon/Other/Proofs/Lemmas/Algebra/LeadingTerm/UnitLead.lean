import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Independence from unit leading coefficients

A family in a module with a basis indexed by a partial order is linearly independent if each
member has a unit coefficient at an exponent of its own and no coefficient outside the exponents
below it.
-/

namespace Module.Basis

/-- Members with distinct leading exponents and unit leading coefficients are independent, over
any ring and for any partial order of the exponents. -/
theorem linearIndependent_of_isUnit_lead {ι σ R M : Type*} [PartialOrder ι] [Ring R]
    [AddCommGroup M] [Module R M] (e : Basis ι R M) {v : σ → M} {m : σ → ι}
    (hinj : Function.Injective m) (hunit : ∀ x, IsUnit (e.repr (v x) (m x)))
    (hle : ∀ x a, e.repr (v x) a ≠ 0 → a ≤ m x) : LinearIndependent R v := by
  classical
  refine linearIndependent_iff'.2 fun s g hg x hx => ?_
  by_contra hgx
  obtain ⟨y, hy, hmax⟩ := (s.filter (g · ≠ 0)).exists_maximalFor m
    ⟨x, Finset.mem_filter.2 ⟨hx, hgx⟩⟩
  obtain ⟨hys, hgy⟩ := Finset.mem_filter.1 hy
  have h0 := congrArg (fun z => e.repr z (m y)) hg
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single_of_mem y hys fun z hz hzy => ?_] at h0
  · exact hgy ((hunit y).mul_left_eq_zero.1 h0)
  by_cases hgz : g z = 0
  · simp [hgz]
  by_contra hne
  have h := hle z _ fun h => hne (by rw [h, mul_zero])
  exact hzy (hinj (le_antisymm (hmax (Finset.mem_filter.2 ⟨hz, hgz⟩) h) h))

end Module.Basis
