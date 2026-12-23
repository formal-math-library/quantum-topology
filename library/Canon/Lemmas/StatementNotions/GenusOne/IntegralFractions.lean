/-
Fractions that are integral over a smooth algebra.
-/
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Integral fractions

A smooth algebra over a field is normal, also when it is not a domain: it contains the fractions
that are integral over it.

## Main results

* `StatementNotions.GenusOne.dvd_of_eval_scaleRoots`
-/

open Polynomial

namespace StatementNotions.GenusOne

/-- An integrally closed domain contains the fractions that are integral over it. -/
theorem dvd_of_eval_scaleRoots_of_isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {f g : R} {p : R[X]} (hp : p.Monic) (h : (p.scaleRoots f).eval g = 0) :
    f ∣ g := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X] at h
    rw [eq_zero_of_pow_eq_zero h]
  let K := FractionRing R
  have hf' : algebraMap R K f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hf
  have h1 : IsIntegral R (algebraMap R K g / algebraMap R K f) := ⟨p, hp, by
    have h2 := scaleRoots_eval₂_mul (p := p) (algebraMap R K)
      (algebraMap R K g / algebraMap R K f) f
    rw [mul_div_cancel₀ _ hf', eval₂_at_apply, h, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hf')⟩
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  exact ⟨c, IsFractionRing.injective R K (by rw [map_mul, hc, mul_div_cancel₀ _ hf'])⟩

/-- **A smooth algebra over a field contains the fractions that are integral over it.** -/
theorem dvd_of_eval_scaleRoots (k : Type*) {A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {f g : A} {p : A[X]} (hp : p.Monic) (h : (p.scaleRoots f).eval g = 0) :
    f ∣ g := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine Ideal.mem_span_singleton.1 (Ideal.mem_of_localization_maximal fun P _ => ?_)
  have := isRegularRing_iff.1 (Algebra.Smooth.isRegularRing k A) P
  have := IsRegularLocalRing.isDomain (Localization.AtPrime P)
  have := Algebra.Smooth.uniqueFactorizationMonoid_atPrime k A P
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  refine dvd_of_eval_scaleRoots_of_isIntegrallyClosed (hp.map (algebraMap A _)) ?_
  rw [← map_scaleRoots _ _ _ (by simp [hp.leadingCoeff]), eval_map, eval₂_at_apply, h, map_zero]

end StatementNotions.GenusOne
