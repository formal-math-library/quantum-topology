import Canon.NumberTheory.PrimeTuples.Admissible
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum.Prime

namespace Int

/-- A prime does not divide `±1`, read in `ℤ`. -/
theorem prime_natCast_not_dvd_natAbs_one {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z.natAbs = 1) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have h := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast, hz, Nat.dvd_one] at h
  exact hp.one_lt.ne' h

/-- `{0, 2}` is admissible: the residue `1` is avoided modulo every prime (Maynard §1). -/
theorem isAdmissibleTuple_zero_two : IsAdmissibleTuple {0, 2} := by
  intro p hp
  refine ⟨1, fun h hh => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rw [Int.modEq_iff_dvd]
  rcases hh with rfl | rfl
  · exact prime_natCast_not_dvd_natAbs_one hp (by norm_num)
  · exact prime_natCast_not_dvd_natAbs_one hp (by norm_num)

/-- `{0, 2, 6}` is admissible. No single residue works for every prime: `1` is avoided modulo
every prime except `5`, where `3` is avoided. -/
theorem isAdmissibleTuple_zero_two_six : IsAdmissibleTuple {0, 2, 6} := by
  intro p hp
  by_cases h5 : p = 5
  · subst h5
    refine ⟨3, fun h hh => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> simp only [Int.ModEq, Nat.cast_ofNat] <;> omega
  · refine ⟨1, fun h hh => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rw [Int.modEq_iff_dvd]
    rcases hh with rfl | rfl | rfl
    · exact prime_natCast_not_dvd_natAbs_one hp (by norm_num)
    · exact prime_natCast_not_dvd_natAbs_one hp (by norm_num)
    · intro hd
      have h := Int.natAbs_dvd_natAbs.mpr hd
      rw [Int.natAbs_natCast] at h
      norm_num at h
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h with h1 | h1
      · exact hp.one_lt.ne' h1
      · exact h5 h1

/-- `{0, 1, 2}` is not admissible: it occupies every residue class modulo `3`.
See Maynard §1. -/
theorem not_isAdmissibleTuple_zero_one_two : ¬ IsAdmissibleTuple {0, 1, 2} := by
  intro hH
  obtain ⟨a, ha⟩ := hH 3 Nat.prime_three
  have h0 := ha 0 (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or])
  have h1 := ha 1 (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
  have h2 := ha 2 (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])
  simp only [Int.ModEq, Nat.cast_ofNat] at h0 h1 h2
  omega

/-- Degenerate case: the empty set is admissible (any residue avoids every element of `∅`).
This fails if the inner `∀ h ∈ H` is weakened to `∃ h ∈ H`. -/
theorem isAdmissibleTuple_empty : IsAdmissibleTuple ∅ :=
  fun _ _ => ⟨0, fun h hh => absurd hh (Finset.notMem_empty h)⟩

/-- Degenerate case: every singleton `{h}` is admissible, with `a = h + 1` for every prime `p`.
This fails if the primality of the modulus is dropped (modulo `1` everything is congruent). -/
theorem isAdmissibleTuple_singleton (h : ℤ) : IsAdmissibleTuple {h} := by
  intro p hp
  refine ⟨h + 1, fun k hk => ?_⟩
  rw [Finset.mem_singleton] at hk
  subst hk
  rw [Int.modEq_iff_dvd]
  exact prime_natCast_not_dvd_natAbs_one hp (by omega)

/-- `{0}` has the prime tuples property exactly when there are infinitely many primes: the
definition's `Set.Infinite` is Mathlib's, read on the primes. -/
theorem hasPrimeTuplesProperty_singleton_zero_iff :
    HasPrimeTuplesProperty {0} ↔ Set.Infinite {p : ℕ | p.Prime} := by
  have hset : {n : ℤ | ∀ h ∈ ({0} : Finset ℤ), ∃ p : ℕ, p.Prime ∧ n + h = p} =
      (Nat.cast : ℕ → ℤ) '' {p : ℕ | p.Prime} := by
    ext n
    simp only [Finset.mem_singleton, forall_eq, add_zero, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  rw [HasPrimeTuplesProperty, hset, Set.infinite_image_iff Nat.cast_injective.injOn]

/-- Every singleton `{h}` has the prime tuples property: the `n = p - h`, `p` prime, are
infinitely many (Euclid). -/
theorem hasPrimeTuplesProperty_singleton (h : ℤ) : HasPrimeTuplesProperty {h} := by
  have hset : (fun p : ℕ => (p : ℤ) - h) '' {p : ℕ | p.Prime} ⊆
      {n : ℤ | ∀ k ∈ ({h} : Finset ℤ), ∃ p : ℕ, p.Prime ∧ n + k = p} := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [Finset.mem_singleton, forall_eq, Set.mem_ofPred_eq]
    exact ⟨p, hp, by omega⟩
  refine Set.Infinite.mono hset ((Set.infinite_image_iff ?_).mpr Nat.infinite_setOfPred_prime)
  intro a _ b _ hab
  simpa only [sub_left_inj, Nat.cast_inj] using hab

/-- `{0, 1}` does not have the prime tuples property: `n` and `n + 1` are both prime only for
`n = 2`. -/
theorem not_hasPrimeTuplesProperty_zero_one : ¬ HasPrimeTuplesProperty {0, 1} := by
  intro hH
  apply hH
  apply (Set.finite_singleton (2 : ℤ)).subset
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, add_zero,
    Set.mem_ofPred_eq] at hn
  obtain ⟨⟨p, hp, hpn⟩, ⟨q, hq, hqn⟩⟩ := hn
  rw [Set.mem_singleton_iff]
  have hqp : q = p + 1 := by omega
  subst hqp
  rcases hp.eq_two_or_odd with h2 | hodd
  · omega
  · rcases hq.eq_two_or_odd with h2' | hodd'
    · have hp1 : p = 1 := by omega
      exact absurd (hp1 ▸ hp) Nat.not_prime_one
    · omega

/-- The empty set has the prime tuples property: every integer `n` qualifies vacuously. -/
theorem hasPrimeTuplesProperty_empty : HasPrimeTuplesProperty ∅ := by
  have hset : {n : ℤ | ∀ h ∈ (∅ : Finset ℤ), ∃ p : ℕ, p.Prime ∧ n + h = p} = Set.univ := by
    ext n
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.mem_ofPred_eq,
      Set.mem_univ]
  rw [HasPrimeTuplesProperty, hset]
  exact Set.infinite_univ

open scoped Classical in
/-- The denominator of the proportion is the number of `m`-subsets of `A`, `(#A).choose m`. It is
Mathlib's `Finset.powersetCard`, counted. -/
theorem primeTuplesProportion_eq_div_choose (A : Finset ℤ) (m : ℕ) :
    primeTuplesProportion A m =
      ((Finset.powersetCard m A).filter HasPrimeTuplesProperty).card / (A.card.choose m) := by
  rw [primeTuplesProportion, Finset.card_powersetCard]

/-- Every one-element subset of `{0, 1, 2}` has the prime tuples property, so the proportion at
`m = 1` is `1` (not the fallback `0`, and not `3 / 8`, which counting all subsets would give). -/
theorem primeTuplesProportion_zero_one_two_one : primeTuplesProportion {0, 1, 2} 1 = 1 := by
  classical
  unfold primeTuplesProportion
  rw [Finset.filter_true_of_mem, Finset.card_powersetCard]
  · norm_num
  · intro B hB
    rw [Finset.mem_powersetCard, Finset.card_eq_one] at hB
    obtain ⟨_, a, rfl⟩ := hB
    exact hasPrimeTuplesProperty_singleton a

/-- At `m = 0` the only subset is `∅`, which has the property, so the proportion is `1` for
every `A`. -/
theorem primeTuplesProportion_zero (A : Finset ℤ) : primeTuplesProportion A 0 = 1 := by
  classical
  unfold primeTuplesProportion
  rw [Finset.powersetCard_zero, Finset.filter_true_of_mem]
  · simp only [Finset.card_singleton, Nat.cast_one, div_one]
  · intro B hB
    rw [Finset.mem_singleton] at hB
    subst hB
    exact hasPrimeTuplesProperty_empty

/-- The only `2`-subset of `{0, 1}` is `{0, 1}` itself, which lacks the property, so the
proportion is `0`. -/
theorem primeTuplesProportion_zero_one_two : primeTuplesProportion {0, 1} 2 = 0 := by
  classical
  unfold primeTuplesProportion
  rw [Finset.filter_false_of_mem]
  · simp only [Finset.card_empty, Nat.cast_zero, zero_div]
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hB' : B = {0, 1} := Finset.eq_of_subset_of_card_le hB.1 (by rw [hB.2]; rfl)
    subst hB'
    exact not_hasPrimeTuplesProperty_zero_one

end Int

