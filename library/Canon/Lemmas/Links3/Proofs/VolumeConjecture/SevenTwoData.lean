/-
The data of the triple sum for the knot `7₂`.
-/
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Published3.VolumeConjecture.SevenTwoData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Data

/-!
# The data of the triple sum for the knot `7₂`

The proof of the expansion of the Kashaev invariant has its own data for the triple sum of the twist
knot `7₂`. They have the linear forms and the exponents of the official data, and they describe the
same sum at `exp (2πi / N)`, over the same indices and with the same terms. Their phase contains
multiples of `N` besides, which do not change the terms.

## Main results

* `Published3.Links.SevenTwoData.mem_indices_iff`: the indices.
* `Published3.Links.SevenTwoData.summand_eq`: the terms.
* `Published3.Links.SevenTwoData.sum_eq`: the sums.
-/

open VolumeConjecture.Expansion
open scoped Matrix

namespace Published3.Links.SevenTwoData

/-- The two data have the same linear forms and exponents. -/
theorem term_eq (j : Fin 4) : (SevenTwo.sumData.term j).coeff = RootSum.sevenTwo.form j ∧
    (SevenTwo.sumData.term j).sign = RootSum.sevenTwo.exponent j := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The two sums are over the same indices. -/
theorem mem_indices_iff {N : ℕ} {r : Fin 3 → ℤ} : r ∈ SevenTwo.sumData.indices N ↔
    (∀ i, r i ∈ Finset.Ico 0 (N : ℤ)) ∧
      ∀ j, RootSum.sevenTwo.form j ⬝ᵥ r ∈ Finset.Ico 0 (N : ℤ) := by
  have h : ∀ j : Fin 4, (SevenTwo.sumData.term j).index N r = RootSum.sevenTwo.form j ⬝ᵥ r :=
    fun j => by
      fin_cases j <;>
        simp [SevenTwo.sumData, RootSum.sevenTwo, DilogTerm.index, dotProduct, Fin.sum_univ_three]
  rw [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset]
  exact and_congr_right fun _ => forall_congr' fun j =>
    Finset.mem_Ico.symm.trans (iff_of_eq (congrArg (· ∈ Finset.Ico 0 (N : ℤ)) (h j)))

/-- **The two sums have the same terms.** -/
theorem summand_eq {N : ℕ} {r : Fin 3 → ℤ} (hr : r ∈ SevenTwo.sumData.indices N) :
    SevenTwo.sumData.summand N r = RootSum.sevenTwo.term (Canon.QuantumDilog.root N) r := by
  obtain ⟨h0, h1, h2, h3⟩ := SevenTwo.mem_indices.1 hr
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (h0.trans h1)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((h0.trans h1).trans h2)
  obtain rfl : r = ![(n : ℤ), s, t] := by
    funext i
    fin_cases i
    exacts [hn, hs, ht]
  replace h1 : t ≤ s := by simpa using h1
  replace h2 : s ≤ n := by simpa using h2
  replace h3 : n < N := by simpa using h3
  have e1 : ((s : ℤ) + -t).toNat = s - t := by omega
  have e2 : ((n : ℤ) + -s).toNat = n - s := by omega
  have e3 : Canon.QuantumDilog.root N ^ ((s : ℤ) * s + t * t + (n + s + t)) =
      Canon.QuantumDilog.root N ^ (n + s ^ 2 + s + t ^ 2 + t) := by
    rw [← zpow_natCast]
    congr 1
    push_cast
    ring
  rw [SevenTwo.summand_eq (by omega) _ _ _ h2 h1, RootSum.term]
  simp [RootSum.sevenTwo, Fin.prod_univ_succ, dotProduct, Matrix.mulVec, div_eq_mul_inv,
    mul_comm, qPochhammer_eq_qPochhammerSelf, Fin.sum_univ_three, e1, e2, e3]

/-- **The two sums agree.** -/
theorem sum_eq (N : ℕ) : ∑ r ∈ SevenTwo.sumData.indices N, SevenTwo.sumData.summand N r =
    RootSum.sevenTwo.value N (Canon.QuantumDilog.root N) := by
  rw [RootSum.value, show RootSum.sevenTwo.level = 0 from rfl, zpow_zero, one_mul]
  refine (Finset.sum_congr rfl fun r hr => summand_eq hr).trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext r
  refine mem_indices_iff.trans (Iff.trans ?_ (@Finset.mem_filter _ _ (_) _ _).symm)
  rw [Fintype.mem_piFinset]

end Published3.Links.SevenTwoData
