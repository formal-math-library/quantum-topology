import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Laurent polynomial ring over a field and its cyclotomic elements

Over a field `K` the ring `K[T;T⁻¹]` is the localisation of the principal ideal domain `K[X]`
at the powers of `X`, hence a principal ideal domain.  The cyclotomic polynomials `φ_n ∈ ℚ[X]`
map to pairwise coprime elements of `ℚ[T;T⁻¹]` that are not units for `n > 0`.  A ring
homomorphism to a field which sends `T` to a primitive `n`-th root of unity kills `φ_n` and no
irreducible element prime to it.
-/

namespace Skein

open Polynomial LaurentPolynomial

/-- A localisation of a principal ideal ring is a principal ideal ring. -/
theorem isPrincipalIdealRing_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] [IsPrincipalIdealRing R] :
    IsPrincipalIdealRing S := by
  refine ⟨fun J => ?_⟩
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (Ideal.under R J)).principal
  refine ⟨⟨algebraMap R S a, ?_⟩⟩
  have h := IsLocalization.map_under M S J
  rw [ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton] at h
  rw [Ideal.submodule_span_eq, h]

/-- Laurent polynomials over a field form a principal ideal ring. -/
theorem isPrincipalIdealRing_laurentPolynomial (K : Type*) [Field K] :
    IsPrincipalIdealRing K[T;T⁻¹] :=
  isPrincipalIdealRing_of_isLocalization (Submonoid.powers (X : K[X])) K[T;T⁻¹]

/-- Cyclotomic polynomials of different orders stay coprime in the Laurent polynomial ring. -/
theorem isCoprime_toLaurent_cyclotomic {m n : ℕ} (h : m ≠ n) :
    IsCoprime (toLaurent (cyclotomic m ℚ)) (toLaurent (cyclotomic n ℚ)) :=
  (cyclotomic.isCoprime_rat h).map toLaurent

/-- No cyclotomic polynomial vanishes in the Laurent polynomial ring. -/
theorem toLaurent_cyclotomic_ne_zero (n : ℕ) : toLaurent (cyclotomic n ℚ) ≠ 0 := fun h0 =>
  cyclotomic_ne_zero n ℚ (toLaurent_injective (by rw [h0, map_zero]))

/-- A cyclotomic polynomial of positive order is not a unit of the Laurent polynomial ring:
it vanishes at a primitive root of unity, where `T` is invertible. -/
theorem not_isUnit_toLaurent_cyclotomic {n : ℕ} (hn : 0 < n) :
    ¬IsUnit (toLaurent (cyclotomic n ℚ)) := by
  intro hu
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζdef
  have hX : IsUnit ((aeval ζ : ℚ[X] →ₐ[ℚ] ℂ).toRingHom X) := by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    exact (hζ.isUnit hn.ne')
  let f : ℚ[T;T⁻¹] →+* ℂ := IsLocalization.Away.lift (X : ℚ[X]) hX
  have hf : f (toLaurent (cyclotomic n ℚ)) = 0 := by
    have h1 : f (toLaurent (cyclotomic n ℚ)) = aeval ζ (cyclotomic n ℚ) := by
      have := IsLocalization.Away.lift_eq (S := ℚ[T;T⁻¹]) (X : ℚ[X]) hX (cyclotomic n ℚ)
      simpa [f, algebraMap_eq_toLaurent] using this
    rw [h1, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic hn
  exact (hu.map f).ne_zero hf

/-- A cyclotomic polynomial of positive order stays irreducible in the Laurent polynomial
ring: it generates a prime ideal of `ℚ[X]` that contains no power of `X`. -/
theorem irreducible_toLaurent_cyclotomic {n : ℕ} (hn : 0 < n) :
    Irreducible (toLaurent (cyclotomic n ℚ)) := by
  have hirr := cyclotomic.irreducible_rat hn
  have hprime : (Ideal.span {cyclotomic n ℚ}).IsPrime :=
    (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hdisj : Disjoint (Submonoid.powers (X : ℚ[X]) : Set ℚ[X])
      (Ideal.span {cyclotomic n ℚ} : Set ℚ[X]) := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hk
    obtain ⟨c, hc⟩ := hk
    have h1 := congrArg (aeval (Complex.exp (2 * Real.pi * Complex.I / n))) hc
    have h2 : aeval (Complex.exp (2 * Real.pi * Complex.I / n)) (cyclotomic n ℚ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hζ.isRoot_cyclotomic hn
    rw [map_pow, aeval_X, map_mul, h2, zero_mul] at h1
    exact (pow_ne_zero k (hζ.ne_zero hn.ne')) h1
  have h3 := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X : ℚ[X]))
    ℚ[T;T⁻¹] _ hprime hdisj
  rw [Ideal.map_span, Set.image_singleton, algebraMap_eq_toLaurent] at h3
  exact ((Ideal.span_singleton_prime (toLaurent_cyclotomic_ne_zero n)).1 h3).irreducible

/-- For `d` dividing `n > 0`, the cyclotomic polynomial `φ_d` divides `1 - T^n` in the Laurent
polynomial ring. -/
theorem toLaurent_cyclotomic_dvd_one_sub_T {d n : ℕ} (hn : 0 < n) (h : d ∣ n) :
    toLaurent (cyclotomic d ℚ) ∣ (1 - T (n : ℤ) : ℚ[T;T⁻¹]) := by
  have h1 : cyclotomic d ℚ ∣ X ^ n - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨h, hn.ne'⟩)
  have h2 := map_dvd (toLaurent : ℚ[X] →+* ℚ[T;T⁻¹]) h1
  have h3 : (toLaurent : ℚ[X] →+* ℚ[T;T⁻¹]) (X ^ n - 1 : ℚ[X]) = T (n : ℤ) - 1 := by
    rw [map_sub, map_one, map_pow, toLaurent_X, T_pow, mul_one]
  rw [h3] at h2
  have h4 : (1 - T (n : ℤ) : ℚ[T;T⁻¹]) = -(T (n : ℤ) - 1) := by ring
  rw [h4]
  exact dvd_neg.2 h2

/-- For `n > 0` the Laurent polynomial `1 - T^n` is not zero. -/
theorem one_sub_T_ne_zero {n : ℕ} (hn : 0 < n) : (1 - T (n : ℤ) : ℚ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 : (T (n : ℤ) : ℚ[T;T⁻¹]) = T 0 := by
    rw [T_zero]
    exact (sub_eq_zero.1 h).symm
  have h2 := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff (n : ℤ)) h1
  simp only [T_apply] at h2
  have hn' : (0 : ℤ) ≠ (n : ℤ) := by
    exact_mod_cast hn.ne
  rw [if_pos trivial, if_neg hn'] at h2
  exact one_ne_zero h2

section Specialisation

variable {K : Type*} [Field K] [Algebra ℚ[T;T⁻¹] K]

/-- If `T` is sent to a primitive `n`-th root of unity of a field, the cyclotomic polynomial of
order `n` is sent to zero. -/
theorem algebraMap_toLaurent_cyclotomic_eq_zero {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot (algebraMap ℚ[T;T⁻¹] K (T 1)) n) :
    algebraMap ℚ[T;T⁻¹] K (toLaurent (cyclotomic n ℚ)) = 0 := by
  have h := hom_eval₂ (cyclotomic n ℚ) (C : ℚ →+* ℚ[X])
    ((algebraMap ℚ[T;T⁻¹] K).comp (toLaurent : ℚ[X] →+* ℚ[T;T⁻¹])) X
  rw [eval₂_C_X, RingHom.comp_apply] at h
  rw [h, ← eval_map, map_cyclotomic, RingHom.comp_apply, toLaurent_X]
  exact hζ.isRoot_cyclotomic hn

/-- If `T` is sent to a primitive `n`-th root of unity of a field, an irreducible Laurent
polynomial which does not divide the cyclotomic polynomial of order `n` is not sent to zero. -/
theorem algebraMap_ne_zero_of_irreducible_of_not_dvd {n : ℕ} (hn : 0 < n)
    (hζ : IsPrimitiveRoot (algebraMap ℚ[T;T⁻¹] K (T 1)) n) {q : ℚ[T;T⁻¹]} (hq : Irreducible q)
    (hnd : ¬q ∣ toLaurent (cyclotomic n ℚ)) : algebraMap ℚ[T;T⁻¹] K q ≠ 0 := by
  have := isPrincipalIdealRing_laurentPolynomial ℚ
  obtain ⟨a, b, hab⟩ := hq.coprime_iff_not_dvd.2 hnd
  intro h0
  have h1 := congrArg (algebraMap ℚ[T;T⁻¹] K) hab
  rw [map_add, map_mul, map_mul, h0, algebraMap_toLaurent_cyclotomic_eq_zero hn hζ, mul_zero,
    mul_zero, add_zero, map_one] at h1
  exact zero_ne_one h1

end Specialisation

end Skein
