/-
Regular sequences in ideals of large height.
-/
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Canon.Lemmas.RingTheory.CohenMacaulay.Unmixed
import Canon.Lemmas.RingTheory.Jacobian.Reduced
import Canon.Lemmas.RingTheory.RegularSequenceHeight
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Regular sequences in ideals of large height

Lemmas only: in a Noetherian ring with regular local rings, an ideal such that all primes over it
have height at least `n` contains a weakly regular sequence of length `n`.

## Main results

* `IsRegularLocalRing.height_le_length_of_mem_associatedPrimes`: the associated primes of a weakly
  regular sequence have height at most its length.
* `IsRegularLocalRing.exists_isWeaklyRegular_of_le_height`: the sequence.
-/

open RingTheory.Sequence

namespace IsRegularLocalRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- The associated primes of a weakly regular sequence have height at most its length. -/
theorem height_le_length_of_mem_associatedPrimes {rs : List R} (hrs : IsWeaklyRegular R rs)
    {q : Ideal R} (hq : q ∈ associatedPrimes R (R ⧸ Ideal.ofList rs)) [q.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime q)] : q.height ≤ rs.length := by
  classical
  let B := Localization.AtPrime q
  have hdis : Disjoint (q.primeCompl : Set R) (q : Set R) :=
    Set.disjoint_left.2 fun b hb hbq => hb hbq
  have hmap := Ideal.map_ofList (algebraMap R B) rs
  have hreg : IsWeaklyRegular B (rs.map (algebraMap R B)) := hrs.of_isLocalization B q.primeCompl
  have hmin := (isCohenMacaulayLocalRing B).mem_minimalPrimes_of_mem_associatedPrimes
    (rs.map (algebraMap R B)) (fun Q hQ => by
      have := hQ.1.1
      exact Ideal.length_le_height_of_isWeaklyRegular hreg hQ.1.2)
    (hmap ▸ IsLocalization.map_mem_associatedPrimes_quotient q.primeCompl B hq hdis)
  rw [← IsLocalization.height_map_of_disjoint (S := B) q.primeCompl q hdis]
  refine (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hmin).trans ?_
  rw [Submodule.spanRank_toENat_eq_iInf_finset_card]
  have hs : Ideal.span ((rs.map (algebraMap R B)).toFinset : Set B) =
      Ideal.ofList (rs.map (algebraMap R B)) :=
    congrArg Ideal.span (Set.ext fun _ => List.mem_toFinset)
  exact (iInf_le _ ⟨_, hs⟩).trans
    (by exact_mod_cast (List.toFinset_card_le _).trans_eq (List.length_map _))

/-- **Regular sequences in an ideal of large height.** -/
theorem exists_isWeaklyRegular_of_le_height
    (hR : ∀ q : Ideal R, ∀ [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q)) {J : Ideal R}
    {n : ℕ} (hJ : ∀ q : Ideal R, q.IsPrime → J ≤ q → n ≤ q.height) :
    ∃ rs : List R, (∀ r ∈ rs, r ∈ J) ∧ rs.length = n ∧ IsWeaklyRegular R rs := by
  induction n with
  | zero => exact ⟨[], by simp, rfl, IsWeaklyRegular.nil R R⟩
  | succ n ih =>
    obtain ⟨rs, hrs, hn, hreg⟩ := ih fun q hq hJq => (by exact_mod_cast n.le_succ :
      (n : ℕ∞) ≤ (n + 1 : ℕ)).trans (hJ q hq hJq)
    have hfin := associatedPrimes.finite R (R ⧸ Ideal.ofList rs)
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ J, IsSMulRegular (R ⧸ Ideal.ofList rs) r := by
      by_contra! h
      have hsub : (J : Set R) ⊆ ⋃ p ∈ (hfin.toFinset : Set (Ideal R)), (p : Set R) := by
        rw [hfin.coe_toFinset, biUnion_associatedPrimes_eq_compl_regular]
        exact fun r hr => h r hr
      obtain ⟨q, hq, hJq⟩ := (Ideal.subset_union_prime (f := id) ⊤ ⊤ fun q hq _ _ =>
        ((hfin.mem_toFinset.1 hq).isPrime)).1 hsub
      have hq := hfin.mem_toFinset.1 hq
      have hp := hq.isPrime
      have h1 := (hJ q hp hJq).trans (height_le_length_of_mem_associatedPrimes hreg hq)
      rw [hn] at h1
      exact absurd h1 (by exact_mod_cast n.lt_succ_self.not_ge)
    refine ⟨rs ++ [r], fun s hs => ?_, by simp [hn], ?_⟩
    · obtain hs | hs := List.mem_append.1 hs
      · exact hrs s hs
      · rwa [List.mem_singleton.1 hs]
    · rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff]
      refine ⟨hreg, ?_⟩
      rwa [smul_eq_mul, Ideal.mul_top]

end IsRegularLocalRing
