import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Modules that vanish after flat base changes

A module is zero if it is zero after flat base changes whose spectra reach all primes.  No
finiteness is needed.

## Main results

* `Module.subsingleton_of_forall_flat`
-/

universe u v w

open TensorProduct

/-- A module is zero if it is after flat base changes that reach all primes. -/
theorem Module.subsingleton_of_forall_flat {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] (h : ∀ p : PrimeSpectrum R, ∃ (S : Type w) (_ : CommRing S) (_ : Algebra R S),
      Module.Flat R S ∧ p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
        Subsingleton (S ⊗[R] M)) : Subsingleton M := by
  refine subsingleton_of_forall_eq 0 fun x => by_contra fun hx => ?_
  let I : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
  have hI : I ≠ ⊤ := fun hI => hx (by
    have h : (1 : R) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨S, _, _, _, ⟨q, hq⟩, _⟩ := h ⟨m, hm.isPrime⟩
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    (I.liftQ (LinearMap.toSpanSingleton R M x) le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have hs : Subsingleton (S ⊗[R] (R ⧸ I)) := hinj.subsingleton
  have h1 := Ideal.Quotient.subsingleton_iff.1
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toEquiv.subsingleton
  have hq' : I.map (algebraMap R S) ≤ q.asIdeal := Ideal.map_le_iff_le_comap.2
    (hIm.trans (le_of_eq (congrArg PrimeSpectrum.asIdeal hq).symm))
  exact q.isPrime.ne_top (top_le_iff.1 (h1 ▸ hq'))
