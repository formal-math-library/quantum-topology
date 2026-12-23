import Canon.NumberTheory.NumberField.Ideal.Splitting
import Canon.NumberTheory.NumberField.SplitPrimes
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Basic

noncomputable section

open IsDedekindDomain

namespace NumberField

/-- A prime ideal of `ℤ` containing a prime number `p` is `(p)`. -/
theorem eq_span_natCast_of_natCast_mem (I : Ideal ℤ) [I.IsPrime] (p : ℕ) (hp : p.Prime)
    (h : (p : ℤ) ∈ I) : I = Ideal.span {(p : ℤ)} :=
  ((PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp hp).irreducible).eq_of_le
      (inferInstance : I.IsPrime).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))).symm

/-- Every prime `q` of `𝓞 ℚ` has `e(q/ℤ) = f(q/ℤ) = 1` (fundamental identity, rank `1`). -/
theorem ratRingOfIntegers_ramificationIdx_inertiaDeg_eq_one (q : Ideal (𝓞 ℚ)) [q.IsPrime] :
    q.ramificationIdx ℤ = 1 ∧ q.inertiaDeg ℤ = 1 := by
  classical
  let p : Ideal ℤ := q.under ℤ
  have : Fintype (p.primesOver (𝓞 ℚ)) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 ℚ)
  rw [RingOfIntegers.rank, Module.finrank_self] at hsum
  have hq : q ∈ p.primesOver (𝓞 ℚ) := ⟨inferInstance, ⟨rfl⟩⟩
  have hle : q.ramificationIdx ℤ * q.inertiaDeg ℤ ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun r : p.primesOver (𝓞 ℚ) => r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hq⟩)
  have h1 : q.ramificationIdx ℤ * q.inertiaDeg ℤ = 1 :=
    le_antisymm hle (Nat.mul_pos (Ideal.ramificationIdx_pos q ℤ) (Ideal.inertiaDeg_pos q ℤ))
  exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩

/-- For a prime `P` of `𝓞 L`, `e` and `f` over `𝓞 ℚ` equal `e` and `f` over `ℤ`. -/
theorem ramificationIdx_inertiaDeg_ratRingOfIntegers_eq (L : Type*) [Field L] [NumberField L]
    (P : Ideal (𝓞 L)) [P.IsPrime] :
    P.ramificationIdx (𝓞 ℚ) = P.ramificationIdx ℤ ∧ P.inertiaDeg (𝓞 ℚ) = P.inertiaDeg ℤ := by
  have h := ratRingOfIntegers_ramificationIdx_inertiaDeg_eq_one (P.under (𝓞 ℚ))
  refine ⟨?_, ?_⟩
  · rw [Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 ℚ)) P, h.1, one_mul]
  · rw [Ideal.inertiaDeg_tower (R := ℤ) (P.under (𝓞 ℚ)) P, h.2, one_mul]

/-- A prime `P` of `𝓞 L` whose contraction to `𝓞 ℚ` contains a prime number `p` lies over `(p)`. -/
theorem liesOver_span_natCast_of_mem {L : Type*} [Field L] [NumberField L] (P : Ideal (𝓞 L))
    [P.IsPrime] (p : ℕ) (hp : p.Prime) (h : (p : 𝓞 ℚ) ∈ P.under (𝓞 ℚ)) :
    P.LiesOver (Ideal.span {(p : ℤ)}) := by
  refine ⟨(eq_span_natCast_of_natCast_mem (P.under ℤ) p hp ?_).symm⟩
  have hPu : P.under ℤ = (P.under (𝓞 ℚ)).under ℤ := by rw [Ideal.under_under]
  rw [hPu, Ideal.under_def, Ideal.mem_comap]
  simpa using h

/-- In a finite flat extension of rank `1`, every prime above a prime `p` has `e = f = 1`
(fundamental identity). -/
theorem ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_finrank_eq_one {R S : Type*} [CommRing R]
    [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (h : Module.finrank R S = 1) (q : Ideal S)
    (hq : q ∈ p.primesOver S) :
    q.ramificationIdx R = 1 ∧ q.inertiaDeg R = 1 := by
  classical
  have : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver p).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank p S
  rw [h] at hsum
  have := hq.1
  have hle : q.ramificationIdx R * q.inertiaDeg R ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun r : p.primesOver S => r.1.ramificationIdx R * r.1.inertiaDeg R)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, hq⟩)
  have h1 : q.ramificationIdx R * q.inertiaDeg R = 1 :=
    le_antisymm hle (Nat.mul_pos (Ideal.ramificationIdx_pos q R) (Ideal.inertiaDeg_pos q R))
  exact ⟨Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1⟩

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
/-- `Spl(L/K) ⊆ Spl°(L/K)`: a prime that splits completely has a split factor (there is a prime
of `𝒪_L` above every prime of `𝒪_K`). -/
theorem completelySplitPrimes_subset_primesWithSplitFactor :
    completelySplitPrimes K L ⊆ primesWithSplitFactor K L := by
  intro v hv
  have := v.isPrime
  obtain ⟨⟨P, hP⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  exact ⟨P, hP, hv P hP⟩

/-- For `L/K` Galois, `Spl°(L/K) = Spl(L/K)` (the Galois group permutes the primes
above `𝔭` transitively, so all of them have the same `e` and `f`). -/
theorem primesWithSplitFactor_eq_completelySplitPrimes_of_isGalois [IsGalois K L] :
    primesWithSplitFactor K L = completelySplitPrimes K L := by
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing Gal(L/K) (𝓞 K) (𝓞 L) K L
  refine Set.Subset.antisymm ?_ (completelySplitPrimes_subset_primesWithSplitFactor K L)
  rintro v ⟨P, hP, he, hf⟩ Q hQ
  have := v.isPrime
  have := hP.1
  have := hP.2
  have := hQ.1
  have := hQ.2
  rw [Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal Q P Gal(L/K),
    Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal Q P Gal(L/K)]
  exact ⟨he, hf⟩

/-- In `ℚ(i) = ℚ(ζ₄)`, a prime of `ℚ` above `5` splits completely (`5 ≡ 1 mod 4`). -/
theorem mem_completelySplitPrimes_cyclotomicFour_of_five_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (5 : 𝓞 ℚ) ∈ v.asIdeal) : v ∈ completelySplitPrimes ℚ (CyclotomicField 4 ℚ) := by
  intro P hP
  have := hP.1
  have := hP.2
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have := liesOver_span_natCast_of_mem P 5 Nat.prime_five
    (by rw [← Ideal.over_def P v.asIdeal, Nat.cast_ofNat]; exact hv)
  obtain ⟨he, hf⟩ := ramificationIdx_inertiaDeg_ratRingOfIntegers_eq (CyclotomicField 4 ℚ) P
  rw [he, hf, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 5 _ P (m := 4) (by decide),
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 5 _ P (m := 4) (by decide)]
  have h5 : ((5 : ℕ) : ZMod 4) = 1 := by decide
  exact ⟨rfl, by rw [h5, orderOf_one]⟩

/-- In `ℚ(i) = ℚ(ζ₄)`, a prime of `ℚ` above `3` does not split completely: it is unramified but
its residue degree is `2` (`3 ≢ 1 mod 4`). -/
theorem notMem_completelySplitPrimes_cyclotomicFour_of_three_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) : v ∉ completelySplitPrimes ℚ (CyclotomicField 4 ℚ) := by
  intro hspl
  have := v.isPrime
  obtain ⟨⟨P, hP⟩⟩ :=
    (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 (CyclotomicField 4 ℚ))))
  have := hP.1
  have := hP.2
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have := liesOver_span_natCast_of_mem P 3 Nat.prime_three
    (by rw [← Ideal.over_def P v.asIdeal, Nat.cast_ofNat]; exact hv)
  have hf := (hspl P hP).2
  rw [(ramificationIdx_inertiaDeg_ratRingOfIntegers_eq (CyclotomicField 4 ℚ) P).2,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 _ P (m := 4) (by decide),
    orderOf_eq_one_iff] at hf
  exact absurd hf (by decide)

/-- In `ℚ(i) = ℚ(ζ₄)`, a prime of `ℚ` above `3` has no split factor (since it does
not split completely). -/
theorem notMem_primesWithSplitFactor_cyclotomicFour_of_three_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (3 : 𝓞 ℚ) ∈ v.asIdeal) : v ∉ primesWithSplitFactor ℚ (CyclotomicField 4 ℚ) := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsGalois ℚ (CyclotomicField 4 ℚ) := 
    IsCyclotomicExtension.isGalois (S := {4}) (K := ℚ) (L := CyclotomicField 4 ℚ)
  rw [primesWithSplitFactor_eq_completelySplitPrimes_of_isGalois]
  exact notMem_completelySplitPrimes_cyclotomicFour_of_three_mem v hv

omit [NumberField K] [NumberField L] in
/-- Agreement with the library's predicate: `v ∈ Spl(L/K)` iff `v` splits completely in `𝒪_L` in
the sense of `Ideal.SplitsCompletelyIn` (`Canon.NumberTheory.NumberField.Ideal.Splitting`). -/
theorem mem_completelySplitPrimes_iff_splitsCompletelyIn (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ completelySplitPrimes K L ↔ v.asIdeal.SplitsCompletelyIn (𝓞 L) :=
  Iff.rfl

omit [NumberField L] in
/-- Degenerate case `L = K`: every prime of `K` splits completely in `K`. -/
theorem completelySplitPrimes_self : completelySplitPrimes K K = Set.univ :=
  Set.eq_univ_of_forall fun v P hP =>
    have := v.isPrime
    ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_finrank_eq_one v.asIdeal
      (Module.finrank_self (𝓞 K)) P hP

omit [NumberField L] in
/-- Degenerate case `L = K`: every prime of `K` has a split factor in `K`. -/
theorem primesWithSplitFactor_self : primesWithSplitFactor K K = Set.univ :=
  Set.eq_univ_of_subset (completelySplitPrimes_subset_primesWithSplitFactor K K)
    (completelySplitPrimes_self K)

/-- Degenerate case (ramified prime): in `ℚ(i) = ℚ(ζ₄)`, a prime of `ℚ` above `2` has no split
factor, since the prime above it has `e = 2` (`2 = -i(1 + i)²`), though its residue degree is `1`.
No Galois argument is used. -/
theorem notMem_primesWithSplitFactor_cyclotomicFour_of_two_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) : v ∉ primesWithSplitFactor ℚ (CyclotomicField 4 ℚ) := by
  rintro ⟨P, hP, he, -⟩
  have := hP.1
  have := hP.2
  have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := liesOver_span_natCast_of_mem P 2 Nat.prime_two
    (by rw [← Ideal.over_def P v.asIdeal, Nat.cast_ofNat]; exact hv)
  rw [(ramificationIdx_inertiaDeg_ratRingOfIntegers_eq (CyclotomicField 4 ℚ) P).1,
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow 2 1 _ P] at he
  exact absurd he (by decide)

/-- Degenerate case (ramified prime): in `ℚ(i) = ℚ(ζ₄)`, a prime of `ℚ` above `2` does not split
completely. -/
theorem notMem_completelySplitPrimes_cyclotomicFour_of_two_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : (2 : 𝓞 ℚ) ∈ v.asIdeal) : v ∉ completelySplitPrimes ℚ (CyclotomicField 4 ℚ) :=
  fun h => notMem_primesWithSplitFactor_cyclotomicFour_of_two_mem v hv
    (completelySplitPrimes_subset_primesWithSplitFactor ℚ _ h)

end NumberField
