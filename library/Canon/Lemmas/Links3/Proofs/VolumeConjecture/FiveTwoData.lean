/-
The data of Kashaev's sum for the knot `5₂`.
-/
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Published3.VolumeConjecture.FiveTwoData
import Canon.VolumeConjecture.Modularity.Proofs.FiveTwoData

/-!
# The data of Kashaev's sum for the knot `5₂`

The proofs on the modularity of the Kashaev invariant write the sum for `5₂` with the factorials of
the root of unity alone, so that the conjugate factorial of Kashaev's formula becomes a sign and a
power of the root of unity. The data have the linear forms and the exponents of the official data,
and they describe the same sum, over the same indices and with the same terms.

## Main results

* `Published3.Links.FiveTwoData.mem_indices_iff`: the indices.
* `Published3.Links.FiveTwoData.summand_eq`: the terms.
* `Published3.Links.FiveTwoData.sum_eq`: the sums.
-/

open VolumeConjecture.ModularityAux VolumeConjecture.Expansion
open scoped Matrix

namespace Published3.Links.FiveTwoData

/-- The two data have the same linear forms and exponents. -/
theorem term_eq (j : Fin 3) : (fiveTwoData.term j).coeff = RootSum.fiveTwo.form j ∧
    (fiveTwoData.term j).sign = RootSum.fiveTwo.exponent j := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The two sums are over the same indices. -/
theorem mem_indices_iff {N : ℕ} {r : Fin 2 → ℤ} : r ∈ fiveTwoData.indices N ↔
    (∀ i, r i ∈ Finset.Ico 0 (N : ℤ)) ∧
      ∀ j, RootSum.fiveTwo.form j ⬝ᵥ r ∈ Finset.Ico 0 (N : ℤ) := by
  have h : ∀ j : Fin 3, (fiveTwoData.term j).index N r = RootSum.fiveTwo.form j ⬝ᵥ r := fun j => by
    fin_cases j <;> simp [fiveTwoData, RootSum.fiveTwo, DilogTerm.index, dotProduct]
  rw [DilogData.indices, Finset.mem_filter, Fintype.mem_piFinset]
  exact and_congr_right fun _ => forall_congr' fun j =>
    Finset.mem_Ico.symm.trans (iff_of_eq (congrArg (· ∈ Finset.Ico 0 (N : ℤ)) (h j)))

/-- **The two sums have the same terms.** -/
theorem summand_eq {N : ℕ} {r : Fin 2 → ℤ} (hr : r ∈ fiveTwoData.indices N) :
    fiveTwoData.summand N r = RootSum.fiveTwo.term (Canon.QuantumDilog.root N) r := by
  obtain ⟨h0, h1, h2⟩ := mem_indices_fiveTwoData.1 hr
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (h0.trans h1)
  obtain rfl : r = ![(k : ℤ), l] := by
    funext i
    fin_cases i
    exacts [hk, hl]
  rw [summand_fiveTwoData (by omega), Canon.FiveTwo.summand, qPochhammer_eq_qPochhammerSelf,
    qPochhammer_eq_qPochhammerSelf, RootSum.term]
  have h3 : -((k : ℤ) * l) - k = -((k * (l + 1) : ℕ) : ℤ) := by push_cast; ring
  have h4 : Canon.QuantumDilog.root N ^ (-((k : ℤ) * l) + -(k : ℤ)) =
      (Canon.QuantumDilog.root N ^ (k * (l + 1)))⁻¹ := by
    rw [← sub_eq_add_neg, h3, zpow_neg, zpow_natCast]
  simp [RootSum.fiveTwo, Fin.prod_univ_three, dotProduct, Matrix.mulVec, h4, div_eq_mul_inv,
    mul_comm]

/-- **The two sums agree.** -/
theorem sum_eq (N : ℕ) : ∑ r ∈ fiveTwoData.indices N, fiveTwoData.summand N r =
    RootSum.fiveTwo.value N (Canon.QuantumDilog.root N) := by
  rw [RootSum.value, show RootSum.fiveTwo.level = 0 from rfl, zpow_zero, one_mul]
  refine (Finset.sum_congr rfl fun r hr => summand_eq hr).trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext r
  refine mem_indices_iff.trans (Iff.trans ?_ (@Finset.mem_filter _ _ (_) _ _).symm)
  rw [Fintype.mem_piFinset]

end Published3.Links.FiveTwoData
