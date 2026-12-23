import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCriterion
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPullback

/-!
# The characteristic variety is a cone, closed under specialisation

## Main results

* `DifferentialFrame.IsCharacteristic.smul`: multiples of covectors.
* `DifferentialFrame.IsCharacteristic.comp_ringHom`: images of covectors under homomorphisms.
-/

open MvPolynomial

namespace DifferentialFrame

variable {R D M K L : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [AddCommGroup M] [Module D M] [CommRing K] [CommRing L] {q : R →+* K} {η : Fin n → K}

/-- Values of homogeneous polynomials at multiples. -/
theorem _root_.MvPolynomial.IsHomogeneous.eval₂_smul {σ : Type*} {s : MvPolynomial σ R} {d : ℕ}
    (hs : s.IsHomogeneous d) (q : R →+* K) (a : K) (η : σ → K) :
    s.eval₂ q (a • η) = a ^ d * s.eval₂ q η := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : ∏ j ∈ i.support, a ^ i j = a ^ d := by
    rw [Finset.prod_pow_eq_pow_sum, hs.degree_eq_sum_deg_support hi]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, h]
  ring

/-- **Multiples** of covectors in the characteristic variety belong to it. -/
theorem IsCharacteristic.smul [IsDomain K] (h : Φ.IsCharacteristic M q η) (a : K) :
    Φ.IsCharacteristic M q (a • η) := by
  by_contra h1
  refine notMem_characteristicPrimes_iff.2 (fun x => ?_) h
  obtain ⟨d, P, hP, h2, hx⟩ := notMem_characteristicPrimes_iff.1 h1 x
  refine ⟨d, P, hP, fun h3 => h2 ?_, hx⟩
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot,
    coe_eval₂Hom] at h3 ⊢
  rw [(Φ.symbol_isHomogeneous d P).eval₂_smul, h3, mul_zero]

/-- **Images** of covectors in the characteristic variety under homomorphisms belong to it: it is
closed under specialisation. -/
theorem IsCharacteristic.comp_ringHom [IsDomain K] [IsDomain L]
    (h : Φ.IsCharacteristic M q η) (f : K →+* L) :
    Φ.IsCharacteristic M (f.comp q) fun l => f (η l) := by
  obtain ⟨N, G, hG, h1⟩ := h
  refine ⟨N, G, hG, h1.trans fun s hs => ?_⟩
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot,
    coe_eval₂Hom] at hs ⊢
  exact (hom_eval₂ s q f η).symm.trans (by rw [hs, map_zero])

end DifferentialFrame
