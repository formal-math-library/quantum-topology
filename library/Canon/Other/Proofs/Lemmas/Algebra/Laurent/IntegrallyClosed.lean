import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# The Laurent polynomials with integer coefficients are integrally closed

A rational function over `ℚ` that is integral over `ℤ[q, q⁻¹]` lies in that ring: times a power of
`q` it is a polynomial over `ℚ` that is integral over `ℤ[q]`, so its coefficients are integers.
-/

noncomputable section

open Polynomial

namespace Canon

/-- A rational function integral over `ℤ[q, q⁻¹]` is an integral Laurent polynomial. -/
lemma mem_range_integralLaurentHom_of_isIntegral {x : RatFunc ℚ}
    (h : IsIntegral integralLaurentHom.range x) : x ∈ integralLaurentHom.range := by
  let := integralLaurentHom.toAlgebra
  let g : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))
  let := g.toAlgebra
  have hg : g = integralLaurentHom.comp Polynomial.toLaurent :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp [g, RatFunc.algebraMap_X])
  have := IsScalarTower.of_algebraMap_eq (R := ℤ[X]) (S := LaurentPolynomial ℤ) (A := RatFunc ℚ)
    fun p => RingHom.congr_fun hg p
  have hx : IsIntegral (LaurentPolynomial ℤ) x := by
    obtain ⟨p, hp, hpx⟩ := h
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic
      (f := integralLaurentHom.rangeRestrict)
      ((lifts_iff_coeff_lifts _).2 fun n => integralLaurentHom.rangeRestrict_surjective _) hp
    refine ⟨q, hqm, ?_⟩
    rw [← hq, eval₂_map] at hpx
    exact hpx
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Submonoid.powers (X : ℤ[X])) x hx
  have hn' : IsIntegral ℤ[X] (g (X ^ n) * x) := by
    rw [← RingHom.algebraMap_toAlgebra g, ← Algebra.smul_def]; exact hn
  let := (mapRingHom (Int.castRingHom ℚ)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ℤ[X]) (S := ℚ[X]) (A := RatFunc ℚ)
    fun p => rfl
  replace hn := hn'
  obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hn.tower_top (A := ℚ[X]))
  rw [← hP, isIntegral_algebraMap_iff (IsFractionRing.injective ℚ[X] (RatFunc ℚ))] at hn
  have hPZ : P ∈ (mapRingHom (Int.castRingHom ℚ)).range := by
    rw [Polynomial.mem_map_range]
    intro i
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hn.coeff i)
    exact ⟨z, hz⟩
  obtain ⟨Q, rfl⟩ := hPZ
  refine ⟨Q.toLaurent * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
  have hgQ : g Q = g (X ^ n) * x := hP
  rw [map_mul, ← RingHom.comp_apply, ← hg, hgQ, hg, RingHom.comp_apply, map_pow,
    Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_right_comm, ← map_mul,
    ← LaurentPolynomial.T_add]
  simp

end Canon

end
