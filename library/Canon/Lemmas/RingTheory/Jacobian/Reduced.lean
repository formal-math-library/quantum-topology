/-
The Jacobian criterion for reducedness of a complete intersection.
-/
import Mathlib.RingTheory.Nullstellensatz
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Canon.Lemmas.RingTheory.CohenMacaulay.Unmixed
import Canon.Lemmas.RingTheory.Jacobian.SmoothPoint
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularSequenceHeight

/-!
# The Jacobian criterion for reducedness

Let `F` be a finite family of polynomials over an algebraically closed field whose Jacobian is
surjective at every zero of `F` outside a closed set of codimension larger than the number of
equations.  Then the ideal of `F` is radical.

## Main statements

* `Ideal.isRadical_of_associatedPrimes_subset_minimalPrimes`: an ideal of a Noetherian ring
  without embedded primes which agrees with each of its minimal primes locally is radical.
* `IsLocalization.map_mem_associatedPrimes_quotient`: associated primes of a quotient of a
  Noetherian ring that miss the submonoid stay associated in the localization.
* `MvPolynomial.isReduced_quotient_span_of_jacobian`: the Jacobian criterion.
-/

open RingTheory.Sequence

section Generic

variable {R : Type*} [CommRing R]

/-- The annihilator of the class of `f` in `R ⧸ J` consists of the `a` with `a * f ∈ J`. -/
theorem Ideal.mem_colon_bot_singleton_mk (J : Ideal R) (f a : R) :
    a ∈ (⊥ : Submodule R (R ⧸ J)).colon {Ideal.Quotient.mk J f} ↔ a * f ∈ J := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
  rfl

/-- An ideal `J` of a Noetherian ring is radical if the associated primes of `R ⧸ J` are minimal
over `J` and `J` agrees with each of its minimal primes `Q` locally at `Q`. -/
theorem Ideal.isRadical_of_associatedPrimes_subset_minimalPrimes [IsNoetherianRing R]
    {J : Ideal R} (hass : associatedPrimes R (R ⧸ J) ⊆ J.minimalPrimes)
    (hloc : ∀ Q ∈ J.minimalPrimes, ∀ a ∈ Q, ∃ s ∉ Q, s * a ∈ J) : J.IsRadical := by
  intro f hf
  by_contra hfJ
  set I : Ideal R := (⊥ : Submodule R (R ⧸ J)).colon {Ideal.Quotient.mk J f} with hI
  have hIne : I ≠ ⊤ := fun h => hfJ <| by
    simpa using (J.mem_colon_bot_singleton_mk f 1).mp (by rw [← hI, h]; exact Submodule.mem_top)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (R ⧸ I)
  obtain ⟨hpp, y, hy⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmemp : ∀ a, a ∈ p ↔ a * (c * f) ∈ J := fun a => by
    rw [hy, I.mem_colon_bot_singleton_mk, hI, J.mem_colon_bot_singleton_mk, mul_assoc]
  have hpass : p ∈ associatedPrimes R (R ⧸ J) := by
    refine isAssociatedPrime_iff.mpr ⟨hpp, Ideal.Quotient.mk J (c * f), ?_⟩
    ext a
    rw [hmemp, J.mem_colon_bot_singleton_mk]
  have hpmin := hass hpass
  obtain ⟨n, hn⟩ := hf
  have hfp : f ∈ p := hpp.mem_of_pow_mem n (hpmin.1.2 hn)
  obtain ⟨s, hs, hsJ⟩ := hloc p hpmin (c * f) (p.mul_mem_left c hfp)
  exact hs ((hmemp s).mpr hsJ)

/-- An associated prime of `R ⧸ J` which is disjoint from `M` extends to an associated prime of
the quotient of the localization at `M` by the extension of `J`. -/
theorem IsLocalization.map_mem_associatedPrimes_quotient [IsNoetherianRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] {J p : Ideal R}
    (hp : p ∈ associatedPrimes R (R ⧸ J)) (hd : Disjoint (M : Set R) (p : Set R)) :
    p.map (algebraMap R S) ∈ associatedPrimes S (S ⧸ J.map (algebraMap R S)) := by
  obtain ⟨hpp, y, hy⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmemp : ∀ a, a ∈ p ↔ a * g ∈ J := fun a => by rw [hy, J.mem_colon_bot_singleton_mk]
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  refine isAssociatedPrime_iff.mpr ⟨IsLocalization.isPrime_of_isPrime_disjoint M S p hpp hd,
    Ideal.Quotient.mk _ (algebraMap R S g), ?_⟩
  ext t
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M t
  rw [Ideal.mem_colon_bot_singleton_mk, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_mem_map_algebraMap_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
  constructor
  · rintro ⟨u, hu, hua⟩
    exact ⟨u, hu, by rw [mul_comm g a, ← mul_assoc]; exact (hmemp _).mp hua⟩
  · rintro ⟨u, hu, hua⟩
    exact ⟨u, hu, (hmemp _).mpr (by rw [mul_assoc, mul_comm a g]; exact hua)⟩

end Generic

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- Over an algebraically closed field, a polynomial outside a prime ideal is non-zero at some
zero of the ideal. -/
theorem exists_mem_zeroLocus_eval_ne_zero [IsAlgClosed k] [Finite σ]
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] {h : MvPolynomial σ k} (hh : h ∉ Q) :
    ∃ y ∈ zeroLocus k Q, eval y h ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hh ?_
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) Q]
  exact fun y hy => hcon y hy

/-- **Jacobian criterion for complete intersections.**  If the Jacobian of `F` is surjective at
every zero of `F` outside the zero set of a weakly regular sequence longer than `F`, the quotient
by `F` is reduced. -/
theorem isReduced_quotient_span_of_jacobian [IsAlgClosed k] [Fintype σ] {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (hs : List (MvPolynomial σ k))
    (hreg : IsWeaklyRegular (MvPolynomial σ k) hs) (hlen : Fintype.card ι < hs.length)
    (hJ : ∀ x : σ → k, (∀ i, eval x (F i) = 0) → (∃ h ∈ hs, eval x h ≠ 0) →
      Function.Surjective fun (v : σ → k) (i : ι) => ∑ j, v j * eval x (pderiv j (F i))) :
    IsReduced (MvPolynomial σ k ⧸ Ideal.span (Set.range F)) := by
  classical
  set J : Ideal (MvPolynomial σ k) := Ideal.span (Set.range F)
  -- every minimal prime of `J` has height `card ι`, and `J` agrees with it locally
  have key : ∀ Q ∈ J.minimalPrimes,
      Q.height = (Fintype.card ι : ℕ) ∧ ∀ a ∈ Q, ∃ s ∉ Q, s * a ∈ J := by
    intro Q hQ
    have : Q.IsPrime := hQ.isPrime
    obtain ⟨h, hh, hhQ⟩ : ∃ h ∈ hs, h ∉ Q := by
      by_contra hcon
      push Not at hcon
      have h1 : Ideal.ofList hs ≤ Q := Ideal.span_le.mpr fun h hh => hcon h hh
      have h2 := Ideal.length_le_height_of_isWeaklyRegular hreg h1
      have h3 : Q.height ≤ (Set.range F).ncard :=
        Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range F) hQ
      have h4 : (Set.range F).ncard ≤ Fintype.card ι := by
        rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_image_le
      have h5 : (hs.length : ℕ∞) ≤ (Fintype.card ι : ℕ) :=
        h2.trans (h3.trans (by exact_mod_cast h4))
      exact absurd (by exact_mod_cast h5) (not_le.mpr hlen)
    obtain ⟨y, hy, hyh⟩ := exists_mem_zeroLocus_eval_ne_zero Q hhQ
    have hFy : ∀ i, eval y (F i) = 0 := fun i =>
      hy (F i) (hQ.1.2 (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨hprime, hheight⟩ :=
      isPrime_map_span_of_surjective_jacobian F y hFy (hJ y hFy ⟨h, hh, hyh⟩)
    set m : Ideal (MvPolynomial σ k) := vanishingIdeal k ({y} : Set (σ → k)) with hm
    have hQm : Q ≤ m := fun q hq => (mem_vanishingIdeal_singleton_iff y q).mpr (hy q hq)
    have hd : Disjoint (m.primeCompl : Set (MvPolynomial σ k)) (Q : Set (MvPolynomial σ k)) :=
      Set.disjoint_left.mpr fun a ha haQ => ha (hQm haQ)
    have hQmap : Q.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) =
        J.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) := by
      have hmin : Q.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) ∈
          (J.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m))).minimalPrimes := by
        rw [IsLocalization.minimalPrimes_map m.primeCompl, Set.mem_preimage,
          IsLocalization.under_map_of_isPrime_disjoint m.primeCompl _ inferInstance hd]
        exact hQ
      rw [Ideal.minimalPrimes_eq_subsingleton_self] at hmin
      exact hmin
    refine ⟨?_, fun a ha => ?_⟩
    · rw [← IsLocalization.height_map_of_disjoint (S := Localization.AtPrime m) m.primeCompl Q hd,
        hQmap, hheight]
    · have hmem : algebraMap (MvPolynomial σ k) (Localization.AtPrime m) a ∈
          J.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) :=
        hQmap ▸ Ideal.mem_map_of_mem _ ha
      rw [← IsLocalization.mk'_one (M := m.primeCompl),
        IsLocalization.mk'_mem_map_algebraMap_iff] at hmem
      obtain ⟨s, hs, hsa⟩ := hmem
      exact ⟨s, fun hsQ => hs (hQm hsQ), hsa⟩
  -- the quotient has no embedded primes
  have hass : associatedPrimes (MvPolynomial σ k) (MvPolynomial σ k ⧸ J) ⊆ J.minimalPrimes := by
    intro p hp
    have : p.IsPrime := hp.isPrime
    have hd : Disjoint (p.primeCompl : Set (MvPolynomial σ k)) (p : Set (MvPolynomial σ k)) :=
      Set.disjoint_left.mpr fun a ha hap => ha hap
    have hfs : Ideal.ofList ((Finset.univ.toList.map F).map
        (algebraMap (MvPolynomial σ k) (Localization.AtPrime p))) =
        J.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime p)) := by
      rw [← Ideal.map_ofList]
      congr 1
      refine congrArg Ideal.span (Set.ext fun a => ?_)
      simp
    have hmem := (IsRegularLocalRing.isCohenMacaulayLocalRing
      (Localization.AtPrime p)).mem_minimalPrimes_of_mem_associatedPrimes
      ((Finset.univ.toList.map F).map (algebraMap (MvPolynomial σ k) (Localization.AtPrime p)))
      (fun q hq => ?_) (hfs ▸ IsLocalization.map_mem_associatedPrimes_quotient p.primeCompl
        (Localization.AtPrime p) hp hd)
    · rw [hfs, IsLocalization.minimalPrimes_map p.primeCompl, Set.mem_preimage,
        IsLocalization.under_map_of_isPrime_disjoint p.primeCompl _ inferInstance hd] at hmem
      exact hmem
    · rw [hfs, IsLocalization.minimalPrimes_map p.primeCompl, Set.mem_preimage] at hq
      have hht := (key _ hq).1
      rw [IsLocalization.height_under p.primeCompl] at hht
      rw [hht]
      simp
  exact (Ideal.isRadical_iff_quotient_reduced J).mp
    (Ideal.isRadical_of_associatedPrimes_subset_minimalPrimes hass fun Q hQ => (key Q hQ).2)

end MvPolynomial
