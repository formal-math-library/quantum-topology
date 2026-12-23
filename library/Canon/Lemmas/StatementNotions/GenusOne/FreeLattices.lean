/-
Members of a free module over a factorial ring are recognised at the prime ideals of height at
most one.
-/
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Free lattices in codimension one

Lemmas only: a member of a torsion-free module over a Noetherian unique factorisation domain lies
in a given free submodule, if at each prime ideal of height at most one some multiple by an
element outside this ideal does so.

## Main result

* `StatementNotions.GenusOne.mem_range_of_forall_height_le_one`
-/

namespace StatementNotions.GenusOne

/-- Members of a free lattice are recognised in codimension one. -/
theorem mem_range_of_forall_height_le_one {R E M : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] {ρ : E →ₗ[R] M}
    (hρ : Function.Injective ρ) {m : M}
    (h : ∀ (ξ : Ideal R) [ξ.IsPrime], ξ.height ≤ 1 → ∃ s ∉ ξ, s • m ∈ LinearMap.range ρ) :
    m ∈ LinearMap.range ρ := by
  -- the least denominator of `m` is a unit
  obtain ⟨s, ⟨hs0, a, ha⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min
    {s | s ≠ 0 ∧ s • m ∈ LinearMap.range ρ} (h ⊥ (by simp))
  by_cases hu : IsUnit s
  · obtain ⟨u, rfl⟩ := hu
    exact (Submodule.smul_mem_iff' _ u).1 ⟨a, ha⟩
  · exfalso
    obtain ⟨p, hp, s₁, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hs0
    have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hp
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp'
    obtain ⟨t, ht, c, hc⟩ := h (.span {p}) (Ideal.height_span_singleton_le_one hp.not_isUnit)
    rw [Ideal.mem_span_singleton] at ht
    have h1 : t • a = p • s₁ • c := hρ <| by
      rw [smul_smul, map_smul, map_smul, ha, hc, smul_comm]
    let b := Module.Free.chooseBasis R E
    have h2 (i) : p ∣ b.repr a i := by
      refine (hp'.dvd_or_dvd ⟨b.repr (s₁ • c) i, ?_⟩).resolve_left ht
      simpa using congr(b.repr $h1 i)
    choose d hd using h2
    obtain ⟨a₁, rfl⟩ : ∃ a₁, a = p • a₁ := by
      refine ⟨∑ i ∈ (b.repr a).support, d i • b i, ?_⟩
      nth_rw 1 [← b.linearCombination_repr a]
      rw [Finset.smul_sum, Finsupp.linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← hd]
    refine hmin s₁ ⟨right_ne_zero_of_mul hs0, a₁, smul_right_injective _ hp.ne_zero ?_⟩
      ⟨right_ne_zero_of_mul hs0, p, hp.not_isUnit, mul_comm _ _⟩
    exact (map_smul ρ p a₁).symm.trans (ha.trans (mul_smul _ _ _))

end StatementNotions.GenusOne
