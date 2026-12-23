/-
The data of Kashaev's sum for the knot `6₂`.
-/
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Published3.VolumeConjecture.SixTwoData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Data

/-!
# The data of Kashaev's sum for the knot `6₂`

The proof of the expansion of the Kashaev invariant writes the sum for `6₂` with the factorials of
the root of unity alone and with a power of the root of unity; the official data have conjugate
factorials instead and no power.  The two sums have the same terms, at inverse roots of unity, when
the index `x` is replaced by `N - 1 - x`.

## Main results

* `Published3.Links.SixTwoData.summand_eq`: the terms.
* `Published3.Links.SixTwoData.sum_eq`: the sums.
-/

open VolumeConjecture.Expansion
open Canon (qPochhammer)
open Canon.QuantumDilog (root)
open scoped Matrix

namespace Published3.Links.SixTwoData

/-- A term of the sum, with and without conjugate factorials. -/
theorem quotient_eq {K : Type*} [Field K] {q : K} {N x z t : ℕ} (hq : IsPrimitiveRoot q N)
    (hx : x + z < N) (ht : z + t < N) :
    qPochhammer q (N - 1 - x) * qPochhammer q (N - 1 - z) ^ 2 /
        (qPochhammer q x * qPochhammer q t * qPochhammer q (N - 1 - x - z)) /
          q ^ ((z + t + 1) * z) =
      N * (qPochhammer q⁻¹ (N - 1 - x) * qPochhammer q⁻¹ (z + t) * qPochhammer q (N - 1 - x) /
        (qPochhammer q⁻¹ z * qPochhammer q⁻¹ t * qPochhammer q z * qPochhammer q (N - 1 - x - z) *
          qPochhammer q (z + t))) := by
  have : NeZero N := ⟨by omega⟩
  have h1 := Canon.Kashaev.qPochhammer_mul_inv hq (show z < N by omega)
  have h2 := Canon.Kashaev.qPochhammer_mul_inv hq.inv (show x < N by omega)
  rw [inv_inv] at h2
  have hne := fun n (hn : n < N) => Canon.Kashaev.qPochhammer_ne_zero hq hn
  have hne' := fun n (hn : n < N) => Canon.Kashaev.qPochhammer_ne_zero hq.inv hn
  have hq0 := Canon.Kashaev.root_ne_zero hq
  have e1 : qPochhammer q (N - 1 - z) = N / qPochhammer q⁻¹ z := by
    rw [eq_div_iff (hne' z (by omega)), h1]
  have e2 : qPochhammer q⁻¹ (N - 1 - x) = N / qPochhammer q x := by
    rw [eq_div_iff (hne x (by omega)), h2]
  have hc : (z + t + 1).choose 2 + (z + 1).choose 2 = (t + 1).choose 2 + (z + t + 1) * z := by
    have e : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := fun n => by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    clear * - e
    induction z with
    | zero => simp
    | succ z ih =>
      rw [show z + 1 + t + 1 = z + t + 1 + 1 by omega, e (z + t + 1), e (z + 1)]
      linarith
  have key : qPochhammer q⁻¹ (z + t) * qPochhammer q⁻¹ z * qPochhammer q t *
      q ^ ((z + t + 1) * z) = qPochhammer q⁻¹ t * qPochhammer q z * qPochhammer q (z + t) := by
    have hs : (-1 : K) ^ (z + t) * (-1) ^ z = (-1) ^ t := by
      rw [pow_add, mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    have hp := congrArg (q ^ ·) hc
    simp only [pow_add q] at hp
    rw [Canon.Kashaev.qPochhammer_inv hq0, Canon.Kashaev.qPochhammer_inv hq0,
      Canon.Kashaev.qPochhammer_inv hq0, ← hs]
    field_simp
    linear_combination -(qPochhammer q (z + t) * qPochhammer q z * qPochhammer q t) * hp
  have := hne x (by omega)
  have := hne t (by omega)
  have := hne z (by omega)
  have := hne (N - 1 - x - z) (by omega)
  have := hne (z + t) ht
  have := hne' z (by omega)
  have := hne' t (by omega)
  rw [e1, e2]
  generalize qPochhammer q⁻¹ z = bz at *
  generalize qPochhammer q⁻¹ t = bt at *
  generalize qPochhammer q⁻¹ (z + t) = by' at *
  field_simp
  linear_combination -(qPochhammer q (N - 1 - x) * N ^ 2) * key

/-- **The terms of the two sums** agree, at inverse roots of unity. -/
theorem summand_eq {N : ℕ} {r : Fin 3 → ℤ} (hr : r ∈ SixTwo.sumData.indices N) :
    SixTwo.sumData.summand N r =
      N * RootSum.sixTwo.term (root N)⁻¹ ![N - 1 - r 0, r 2, r 1 - r 2] := by
  obtain ⟨hx, hz, hzy, hy, hxz⟩ := SixTwo.mem_indices.1 hr
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hz
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hzy)
  have hy' : r 1 = ((z + t : ℕ) : ℤ) := by push_cast; omega
  have hr' : r = ![(x : ℤ), ((z + t : ℕ) : ℤ), z] := by
    funext i
    fin_cases i
    exacts [hx, hy', hz]
  have hN : N ≠ 0 := by omega
  rw [ht, hx, hz]
  rw [hr', SixTwo.summand_eq hN _ _ _ (by omega), Nat.add_sub_cancel_left,
    quotient_eq (Canon.QuantumDilog.isPrimitiveRoot_root hN) (by omega) (by omega)]
  have h1 : ((N : ℤ) - 1 - x).toNat = N - 1 - x := by omega
  have h2 : ((N : ℤ) - 1 - x + -z).toNat = N - 1 - x - z := by omega
  have h3 : ((z : ℤ) + t).toNat = z + t := by omega
  refine congrArg ((N : ℂ) * ·) ?_
  simp [RootSum.term, RootSum.sixTwo, Fin.prod_univ_succ, qPochhammer_eq_qPochhammerSelf, h1, h2,
    h3]
  ring

/-- **The two sums agree**, at inverse roots of unity. -/
theorem sum_eq (N : ℕ) : ∑ r ∈ SixTwo.sumData.indices N, SixTwo.sumData.summand N r =
    RootSum.sixTwo.value N (root N)⁻¹ := by
  have hmem : ∀ r : Fin 3 → ℤ, (r ∈ Fintype.piFinset fun _ => Finset.Ico 0 (N : ℤ)) ∧
      (∀ j, RootSum.sixTwo.form j ⬝ᵥ r ∈ Finset.Ico 0 (N : ℤ)) ↔
        0 ≤ r 1 ∧ 0 ≤ r 2 ∧ r 1 ≤ r 0 ∧ r 0 < N ∧ r 1 + r 2 < N := fun r => by
    simp [RootSum.sixTwo, Fin.forall_fin_succ, dotProduct, Fin.sum_univ_succ]
    omega
  rw [RootSum.value, show RootSum.sixTwo.level = 1 from rfl, zpow_one, Finset.mul_sum]
  refine Finset.sum_nbij' (fun r => ![N - 1 - r 0, r 2, r 1 - r 2])
    (fun r => ![N - 1 - r 0, r 1 + r 2, r 1]) ?_ ?_ ?_ ?_ fun r hr => summand_eq hr
  · intro r hr
    rw [SixTwo.mem_indices] at hr
    refine (@Finset.mem_filter _ _ (_) _ _).2 ((hmem _).2 ?_)
    simp
    omega
  · intro r hr
    have := (hmem r).1 ((@Finset.mem_filter _ _ (_) _ _).1 hr)
    rw [SixTwo.mem_indices]
    simp
    omega
  · intro r _
    ext i
    fin_cases i <;> simp
  · intro r _
    ext i
    fin_cases i <;> simp

end Published3.Links.SixTwoData
