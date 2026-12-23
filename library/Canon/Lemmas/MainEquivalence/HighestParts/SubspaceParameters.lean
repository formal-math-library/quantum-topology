import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Parameters in a subspace

Let a vector space of elements of a noetherian algebra over an infinite field lie in a prime ideal.
If a quotient of the algebra has dimension at most `a`, there are `a` elements of the subspace such
that near the prime every element of the subspace is nilpotent modulo them in the quotient.

## Main results

* `MainEquivalence.exists_parameters_of_ringKrullDim_le`
-/

namespace MainEquivalence

variable {k R : Type*} [Field k] [Infinite k] [CommRing R] [IsNoetherianRing R] [Algebra k R]

/-- **Parameters in a subspace.** If the chains of primes between two ideals that do not contain a
subspace are short, then few elements of the subspace cut out the primes that contain it. -/
theorem exists_parameters (V : Submodule k R) (m : Ideal R) (a : ℕ) (Q : Ideal R)
    (h : ∀ l : LTSeries (PrimeSpectrum R), Q ≤ l.head.asIdeal → l.last.asIdeal ≤ m →
      ¬ (V : Set R) ⊆ l.last.asIdeal → l.length < a) :
    ∃ f : Fin a → R, (∀ j, f j ∈ V) ∧ ∀ P : Ideal R, P.IsPrime →
      Q ⊔ Ideal.span (Set.range f) ≤ P → P ≤ m → (V : Set R) ⊆ P := by
  induction a generalizing Q with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, fun P hP hQ hm => by_contra fun hV => ?_⟩
    exact Nat.not_lt_zero _ (h (RelSeries.singleton _ ⟨P, hP⟩) (le_sup_left.trans hQ) hm hV)
  | succ a ih =>
    have hfin := Q.finite_minimalPrimes_of_isNoetherianRing
    obtain ⟨f, hf, hf'⟩ : ∃ f ∈ V, ∀ p ∈ Q.minimalPrimes, ¬ (V : Set R) ⊆ p → f ∉ p := by
      classical
      by_contra! hc
      let s : Finset (Submodule k V) := (hfin.toFinset.filter fun p : Ideal R =>
        ¬ (V : Set R) ⊆ p).image fun p => (p.restrictScalars k).comap V.subtype
      refine Subspace.biUnion_ne_univ_of_top_notMem (s := s) (fun ht => ?_)
        (Set.eq_univ_of_forall fun v => ?_)
      · obtain ⟨p, hp, hp'⟩ := Finset.mem_image.1 ht
        exact (Finset.mem_filter.1 hp).2 fun v hv =>
          (hp' ▸ Submodule.mem_top : (⟨v, hv⟩ : V) ∈ (p.restrictScalars k).comap V.subtype)
      · obtain ⟨p, hp, hV, hv⟩ := hc v v.2
        exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hp, hV⟩))) hv
    obtain ⟨g, hg, hg'⟩ := ih (Q ⊔ Ideal.span {f}) fun l h₀ h₁ h₂ => by
      obtain ⟨p, hp, hpl⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans h₀)
      have hpV : ¬ (V : Set R) ⊆ p := fun hV => h₂ (hV.trans (hpl.trans l.head_le_last))
      have hfl : f ∈ l.head.asIdeal := h₀ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
      have hlt : (⟨p, hp.1.1⟩ : PrimeSpectrum R) < l.head :=
        lt_of_le_of_ne hpl fun e => hf' p hp hpV
          ((Ideal.ext_iff.1 (congrArg PrimeSpectrum.asIdeal e) f).2 hfl)
      have := h (l.cons _ hlt) hp.1.2 ((l.last_cons _ hlt).symm ▸ h₁)
        ((l.last_cons _ hlt).symm ▸ h₂)
      rw [RelSeries.cons_length] at this
      omega
    refine ⟨Fin.cons f g, Fin.cases hf hg, fun P hP hQ hm => hg' P hP ?_ hm⟩
    rw [Fin.range_cons, Set.insert_eq, Ideal.span_union, ← sup_assoc] at hQ
    exact hQ

/-- **Parameters in a subspace of a prime ideal**, for a quotient of bounded dimension: near the
prime the subspace is nilpotent modulo as many of its elements as the dimension says. -/
theorem exists_parameters_of_ringKrullDim_le {V : Submodule k R} {m : Ideal R} [hm : m.IsPrime]
    (hV : (V : Set R) ⊆ m) {a : ℕ} {Q : Ideal R} (ha : ringKrullDim (R ⧸ Q) ≤ a) :
    ∃ f : Fin a → R, (∀ j, f j ∈ V) ∧ ∀ v ∈ V, ∃ g ∉ m, ∃ n : ℕ,
      g * v ^ n ∈ Q ⊔ Ideal.span (Set.range f) := by
  obtain ⟨f, hf, h⟩ := exists_parameters V m a Q fun l h₀ h₁ h₂ => by
    have hlt : l.last < ⟨m, hm⟩ := lt_of_le_of_ne h₁ fun e => h₂ (by rw [e]; exact hV)
    let l' := l.snoc _ hlt
    have hl' : Q ≤ l'.head.asIdeal := by rwa [RelSeries.head_snoc]
    let l'' : LTSeries (PrimeSpectrum.zeroLocus (R := R) Q) :=
      { length := l'.length
        toFun := fun i => ⟨l' i, hl'.trans (LTSeries.monotone l' (Fin.zero_le i))⟩
        step := fun i => l'.step i }
    have := (Order.LTSeries.length_le_krullDim l'').trans
      ((ringKrullDim_quotient Q).symm.le.trans ha)
    have e : l''.length = l.length + 1 := l.snoc_length _ hlt
    rw [e] at this
    exact_mod_cast this
  refine ⟨f, hf, fun v hv => ?_⟩
  by_contra! hc
  obtain ⟨P, hP, hQ, hd⟩ := Ideal.exists_le_prime_disjoint (I := Q ⊔ Ideal.span (Set.range f))
    (m.primeCompl ⊔ Submonoid.powers v) (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨g, hg, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hx'
      exact hc g hg n hx)
  refine Set.disjoint_left.1 hd (h P hP hQ (fun x hx => by_contra fun hx' => ?_) hv)
    (le_sup_right (a := m.primeCompl) (Submonoid.mem_powers v))
  exact Set.disjoint_left.1 hd hx (le_sup_left (b := Submonoid.powers v) hx')

end MainEquivalence
