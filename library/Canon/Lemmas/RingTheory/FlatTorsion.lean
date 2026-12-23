/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Modules that vanish after flat base changes away from a closed subset

A module that vanishes after flat base changes whose spectra reach all primes outside a closed
subset is torsion for the ideal of this subset.  No finiteness of the module is needed.

## Main result

* `Module.exists_pow_smul_eq_zero_of_flat`
-/

universe u v w

open TensorProduct

/-- The elements of a module are killed by powers of a finitely generated ideal if the module
vanishes after flat base changes that reach all primes which do not contain the ideal. -/
theorem Module.exists_pow_smul_eq_zero_of_flat {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} (hI : I.FG) (h : ∀ p : PrimeSpectrum R,
      ¬ I ≤ p.asIdeal → ∃ (S : Type w) (_ : CommRing S) (_ : Algebra R S), Module.Flat R S ∧
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧ Subsingleton (S ⊗[R] M)) (x : M) :
    ∃ q : ℕ, ∀ b ∈ I ^ q, b • x = 0 := by
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
  suffices hJ : I ≤ J.radical by
    obtain ⟨q, hq⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ hI
    exact ⟨q, fun b hb => hq hb⟩
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨hp, hp'⟩ => by_contra fun hI' => ?_
  obtain ⟨S, _, _, _, ⟨q, hq⟩, _⟩ := h ⟨p, hp'⟩ hI'
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (J.liftQ (LinearMap.toSpanSingleton R M x) le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have hs : Subsingleton (S ⊗[R] (R ⧸ J)) := hinj.subsingleton
  have h1 := Ideal.Quotient.subsingleton_iff.1
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J).toEquiv.subsingleton
  have hq' : J.map (algebraMap R S) ≤ q.asIdeal := Ideal.map_le_iff_le_comap.2
    (hp.trans (le_of_eq (congrArg PrimeSpectrum.asIdeal hq).symm))
  exact q.isPrime.ne_top (top_le_iff.1 (h1 ▸ hq'))
