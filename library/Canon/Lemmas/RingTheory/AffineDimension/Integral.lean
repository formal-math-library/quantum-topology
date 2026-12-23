/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Dimension and height along integral extensions

An injective integral ring map does not change the Krull dimension, and, when it has going down,
it does not change the height of a prime ideal either.

## Main results

* `Algebra.IsIntegral.ringKrullDim_eq`
* `Algebra.IsIntegral.ringKrullDim_quotient_eq`
* `Ideal.height_eq_height_of_liesOver_of_isIntegral`
-/

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

/-- An injective integral extension does not change the Krull dimension. -/
theorem Algebra.IsIntegral.ringKrullDim_eq [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm ?_ ?_
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      fun I J h => Ideal.IsIntegral.comap_lt_comap h
  · refine iSup_le fun l => ?_
    have : Nonempty (Ideal.primesOver l.head.asIdeal S) := inferInstance
    obtain ⟨P, hP⟩ := this
    have : P.IsPrime := hP.1
    have : P.LiesOver l.head.asIdeal := hP.2
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [hL])

/-- The quotient of an integral extension by a prime ideal has the dimension of the quotient of
the base by the prime below. -/
theorem Algebra.IsIntegral.ringKrullDim_quotient_eq (P : Ideal S) (p : Ideal R)
    [P.LiesOver p] : ringKrullDim (S ⧸ P) = ringKrullDim (R ⧸ p) := by
  have : FaithfulSMul (R ⧸ p) (S ⧸ P) := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 ?_
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.LiesOver.over (P := P) (p := p), Ideal.mem_comap,
      ← Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  exact Algebra.IsIntegral.ringKrullDim_eq

/-- Along an integral extension with going down, a prime ideal has the height of the prime
below it. -/
theorem Ideal.height_eq_height_of_liesOver_of_isIntegral [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] : P.height = p.height := by
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  have hle : p.map (algebraMap R S) ≤ P :=
    Ideal.map_le_iff_le_comap.2 (Ideal.LiesOver.over (P := P) (p := p)).le
  have : (P.map (Ideal.Quotient.mk (p.map (algebraMap R S)))).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hle
  have h0 : (P.map (Ideal.Quotient.mk (p.map (algebraMap R S)))).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    have hmin : P ∈ (p.map (algebraMap R S)).minimalPrimes := by
      rw [Ideal.LiesOver.over (P := P) (p := p)]
      exact Ideal.IsIntegral.mem_minimalPrimes_map_under P
    rw [Ideal.minimalPrimes_eq_comap] at hmin
    obtain ⟨Q, hQ, rfl⟩ := hmin
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [h0, add_zero]
