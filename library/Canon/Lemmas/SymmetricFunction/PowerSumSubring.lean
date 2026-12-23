/-
Power sums in a subring.
-/
import Canon.Lemmas.SymmetricFunction.CompleteSeries

/-!
# Power sums in a subring

The power sums are polynomials with integral coefficients in the complete functions.  So they lie in
every subring that contains the complete functions.

## Main results

* `SymmetricFunction.powerSum_mem`: power sums in a subring.
-/

namespace SymmetricFunction

/-- **Power sums in a subring**: a subring that contains the complete functions contains the power
sums. -/
theorem powerSum_mem {K : Type*} [CommRing K] [Algebra ℚ K] {S : Subring K} {p : ℕ → K}
    (h : ∀ n, completeOfPowerSum p n ∈ S) {k : ℕ} (hk : 0 < k) : p k ∈ S := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hk
    have hj : ((j + 1 : ℕ) : ℚ) • completeOfPowerSum p (j + 1) =
        ∑ i : Fin (j + 1), p (i + 1) * completeOfPowerSum p (j - i) := by
      rw [completeOfPowerSum, smul_smul, Nat.cast_add_one, mul_inv_cancel₀
        (Nat.cast_add_one_ne_zero j), one_smul]
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, completeOfPowerSum.eq_1, mul_one,
      Nat.cast_smul_eq_nsmul] at hj
    rw [← sub_eq_iff_eq_add'.2 hj]
    exact S.sub_mem (S.nsmul_mem (h _) _) (S.sum_mem fun i _ =>
      S.mul_mem (ih _ (Nat.succ_lt_succ i.isLt) (Nat.succ_pos _)) (h _))

end SymmetricFunction
