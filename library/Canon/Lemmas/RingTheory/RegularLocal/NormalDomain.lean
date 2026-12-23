/-
Fractions that are regular in codimension one.
-/
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Functions on the regular locus of a normal variety

## Main results

* `IsIntegrallyClosed.exists_algebraMap_eq_of_isRegularLocalRing`: a fraction of a normal noetherian
  domain that is regular at the primes with regular local ring lies in the domain.
-/

/-- **Extension from the regular locus.** A fraction of a normal noetherian domain that is regular
at the primes with regular local ring is an element of the domain. -/
theorem IsIntegrallyClosed.exists_algebraMap_eq_of_isRegularLocalRing {A K : Type*} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
    [IsFractionRing A K] {x : K}
    (h : ∀ (p : Ideal A) [p.IsPrime], IsRegularLocalRing (Localization.AtPrime p) →
      ∃ s ∉ p, ∃ a, algebraMap A K a = algebraMap A K s * x) :
    ∃ a, algebraMap A K a = x := by
  by_contra hx
  have hmk (y : K) : (LinearMap.range (Algebra.linearMap A K)).mkQ y = 0 ↔
      ∃ a, algebraMap A K a = y := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A
    ((LinearMap.range (Algebra.linearMap A K)).mkQ x) ((hmk x).not.2 hx)
  obtain ⟨hp, y, hy⟩ := isAssociatedPrime_iff.1 hp
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  have hmem (r : A) : r ∈ p ↔ ∃ a, algebraMap A K a = algebraMap A K r * y := by
    rw [hy, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, hmk, Algebra.smul_def]
  -- the fraction `y` does not take `p` to itself
  obtain ⟨t, ht, u, hu, htu⟩ : ∃ t ∈ p, ∃ u ∉ p, algebraMap A K u = algebraMap A K t * y := by
    by_contra! h0
    obtain ⟨c, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) y
    have hb0 : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hbp : b ∈ p := (hmem b).2 ⟨c, (mul_div_cancel₀ _ hb0).symm⟩
    have hint := isIntegral_of_smul_mem_submodule (Submodule.map (Algebra.linearMap A K) p)
      (fun h1 => hb0 ((Submodule.mem_bot A).1 (h1 ▸ Submodule.mem_map_of_mem hbp)))
      ((IsNoetherian.noetherian p).map _) (algebraMap A K c / algebraMap A K b) (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨a, ha⟩ := (hmem t).1 ht
        refine ⟨a, by_contra fun hap => h0 t ht a hap ha, ?_⟩
        rw [smul_eq_mul, mul_comm]
        exact ha)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact hp.ne_top ((Ideal.eq_top_iff_one p).2 ((hmem 1).2 ⟨a, by rw [ha, map_one, one_mul]⟩))
  have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime p)).IsPrincipal := by
    refine ⟨algebraMap A _ t, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)⟩
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro r hr
      obtain ⟨a, ha⟩ := (hmem r).1 hr
      refine Ideal.mem_span_singleton'.2 ⟨IsLocalization.mk' _ a (⟨u, hu⟩ : p.primeCompl), ?_⟩
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul,
        ← map_mul]
      refine congrArg _ (IsFractionRing.injective A K ?_)
      rw [map_mul, map_mul, ha, htu]
      ring
    · rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ht
  have : IsPrincipalIdealRing (Localization.AtPrime p) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 4 0).1 hmax
  obtain ⟨s, hs, a, ha⟩ := h p inferInstance
  refine hs (hle ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul, hmk, Algebra.smul_def]
  exact ⟨a, ha⟩
