import Canon.Lemmas.MainEquivalence.Connected.SmoothComponent
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Smooth.Pi

/-!
# Smooth algebras are products of domains

The components of a smooth scheme over a field do not meet.  So a smooth algebra over a field is a
finite product of smooth domains.

## Main result

* `Algebra.Smooth.exists_algEquiv_pi`
-/

/-- **A smooth algebra over a field** is a finite product of smooth domains. -/
theorem Algebra.Smooth.exists_algEquiv_pi (k : Type*) {B : Type*} [Field k] [CommRing B]
    [Algebra k B] [Algebra.Smooth k B] : ∃ s : Set (Ideal B), s.Finite ∧
      (∀ p : s, IsDomain (B ⧸ p.1) ∧ Algebra.Smooth k (B ⧸ p.1)) ∧
        Nonempty (B ≃ₐ[k] ∀ p : s, B ⧸ p.1) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hdom (p : Ideal B) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
    have := Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨p, ‹_›⟩
      (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
    exact IsRegularLocalRing.isDomain _
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  have := hfin.to_subtype
  have hker {p m : Ideal B} (hp : p ∈ minimalPrimes B) (hpm : p ≤ m) [m.IsPrime] :
      RingHom.ker (algebraMap B (Localization.AtPrime m)) = p := by
    have := hp.1.1
    have := hdom m
    have := hdom p
    have h : RingHom.ker (algebraMap B (Localization.AtPrime p)) ≤ p := fun b hb => by
      obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ b).1 hb
      exact (hp.1.1.mem_or_mem (hs ▸ p.zero_mem : (s : B) * b ∈ p)).resolve_left s.2
    rw [Localization.AtPrime.ker_algebraMap_eq_of_le hpm]
    exact le_antisymm h (hp.2 ⟨RingHom.ker_isPrime _, bot_le⟩ h)
  have hcop : Pairwise (Function.onFun IsCoprime fun p : minimalPrimes B => p.1) := by
    intro p q hpq
    refine Ideal.isCoprime_iff_sup_eq.2 (by_contra fun h => ?_)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hpq (Subtype.ext ((hker p.2 (le_sup_left.trans hle)).symm.trans
      (hker q.2 (le_sup_right.trans hle))))
  let φ : B →ₐ[k] ∀ p : minimalPrimes B, B ⧸ p.1 := AlgHom.pi fun p => Ideal.Quotient.mkₐ k p.1
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun b hb =>
    eq_zero_of_localization b fun m _ => by
      obtain ⟨p, hp, hpm⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := m))
      exact RingHom.mem_ker.1 ((hker hp hpm).ge
        (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hb (⟨p, hp⟩ : minimalPrimes B))))
  let e := AlgEquiv.ofBijective φ ⟨hinj, fun x =>
    let ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop x
    ⟨r, funext hr⟩⟩
  have : Algebra.FormallySmooth k (∀ p : minimalPrimes B, B ⧸ p.1) := .of_equiv e
  refine ⟨minimalPrimes B, hfin, fun p => ⟨?_, ?_⟩, ⟨e⟩⟩
  · have := p.2.1.1
    infer_instance
  · have := Algebra.FormallySmooth.of_pi (R := k) (fun p : minimalPrimes B => B ⧸ p.1) p
    exact ⟨this, .quotient (IsNoetherian.noetherian _)⟩
