/-
The sums at a root of unity of the proof of the modularity conjecture.
-/
import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Published3.VolumeConjecture.SixOneData
import Canon.Published3.VolumeConjecture.StationaryPoint
import Canon.VolumeConjecture.Modularity.Proofs.SixOneData
import Canon.VolumeConjecture.Modularity.Proofs.Twist.Shift

/-!
# Sums at a root of unity

The proof of the modularity conjecture works with the data `VolumeConjecture.Expansion.DilogData`
of sums at a root of unity `q`, in which all factorials are those of `q`.  The official data
`Published3.RootSum` also have factorials of `q⁻¹`; they are turned into data of the proof with the
same sum.

## Main definitions

* `Published3.Links.RootSumData.toDilogData`: the data of the proof for an official sum.

## Main results

* `Published3.Links.RootSumData.sumAt_toDilogData`: the sums agree.
* `Published3.Links.RootSumData.sumAt_sixOneData`: the sum of the knot `6₁`.
* `Published3.Links.RootSumData.isCriticalPower_toDilogData_iff_isStationary`: the equations of the
  critical points agree.
-/

open Finset VolumeConjecture.Expansion VolumeConjecture.ModularityAux
open scoped Matrix

noncomputable section

namespace Published3.Links.RootSumData

variable {n m : ℕ} (D : RootSum (Fin n) (Fin m))

/-- The exponent of a factor with the conjugate factorial, and zero for the other factors. -/
def conjExponent (j : Fin m) : ℤ := if D.sign j = 1 then 0 else D.exponent j

/-- The data of the proof for an official sum: the factorials in `q⁻¹` are written as those in `q`,
which changes the power of `q` in front. -/
def toDilogData : DilogData n where
  numTerms := m
  term j := ⟨D.exponent j, D.form j, 0, 0⟩
  quad i l := D.quadratic i l - ∑ j, (conjExponent D j : ℚ) / 2 * D.form j i * D.form j l
  linN i := ∑ j, (conjExponent D j : ℚ) / 2 * D.form j i
  lin i := D.linear i - ∑ j, (conjExponent D j : ℚ) / 2 * D.form j i

/-- The exponent of `-1` in a summand, from the data of the proof. -/
theorem two_mul_linN (r : Fin n → ℤ) : 2 * ∑ i, (toDilogData D).linN i * r i =
    ((∑ j, conjExponent D j * (D.form j ⬝ᵥ r) : ℤ) : ℚ) := by
  simp only [toDilogData, dotProduct]
  push_cast
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-- The exponent of `q` in a summand, from the data of the proof. -/
theorem quad_add_lin (r : Fin n → ℤ) {t : Fin m → ℤ}
    (ht : ∀ j, (D.form j ⬝ᵥ r) * (D.form j ⬝ᵥ r + 1) = t j + t j) :
    ∑ i, ∑ l, (toDilogData D).quad i l * r i * r l + ∑ i, (toDilogData D).lin i * r i =
      ((r ⬝ᵥ D.quadratic *ᵥ r + D.linear ⬝ᵥ r - ∑ j, conjExponent D j * t j : ℤ) : ℚ) := by
  have h1 : ∀ j, (conjExponent D j : ℚ) * t j = conjExponent D j / 2 *
      ((∑ i, (D.form j i : ℚ) * r i) * (∑ i, (D.form j i : ℚ) * r i) +
        ∑ i, (D.form j i : ℚ) * r i) := fun j => by
    have := congrArg (Int.cast : ℤ → ℚ) (ht j)
    simp only [dotProduct] at this
    push_cast at this
    linear_combination (-(conjExponent D j : ℚ) / 2) * this
  have h2 : ∑ i, ∑ l, (∑ j, (conjExponent D j : ℚ) / 2 * D.form j i * D.form j l) * r i * r l =
      ∑ j, (conjExponent D j : ℚ) / 2 *
        ((∑ i, (D.form j i : ℚ) * r i) * ∑ i, (D.form j i : ℚ) * r i) := by
    calc
      _ = ∑ i, ∑ j, ∑ l, (conjExponent D j : ℚ) / 2 * D.form j i * D.form j l * r i * r l :=
        sum_congr rfl fun i _ => by simp only [sum_mul]; exact sum_comm
      _ = ∑ j, ∑ i, ∑ l, (conjExponent D j : ℚ) / 2 * D.form j i * D.form j l * r i * r l :=
        sum_comm
      _ = _ := sum_congr rfl fun j _ => by
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
  have h3 : ∑ i, (∑ j, (conjExponent D j : ℚ) / 2 * D.form j i) * r i =
      ∑ j, (conjExponent D j : ℚ) / 2 * ∑ i, (D.form j i : ℚ) * r i := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_assoc _ _ _
  have h4 : ∑ i, ∑ l, (D.quadratic i l : ℚ) * r i * r l =
      ((r ⬝ᵥ D.quadratic *ᵥ r : ℤ) : ℚ) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  push_cast
  simp only [h1, mul_add, sum_add_distrib, toDilogData, sub_mul, sum_sub_distrib, h2, h3, h4]
  simp only [dotProduct]
  push_cast
  ring

/-- The exponent of `-1` in a summand. -/
theorem signExponent_toDilogData (r : Fin n → ℤ) :
    signExponent (toDilogData D) r = ∑ j, conjExponent D j * (D.form j ⬝ᵥ r) := by
  rw [signExponent, two_mul_linN, Int.floor_intCast]

/-- The exponent of `q` in a summand. -/
theorem powerExponent_toDilogData (r : Fin n → ℤ) {t : Fin m → ℤ}
    (ht : ∀ j, (D.form j ⬝ᵥ r) * (D.form j ⬝ᵥ r + 1) = t j + t j) :
    powerExponent (toDilogData D) r =
      r ⬝ᵥ D.quadratic *ᵥ r + D.linear ⬝ᵥ r - ∑ j, conjExponent D j * t j := by
  rw [powerExponent, quad_add_lin D r ht, Int.floor_intCast]

/-- The phase is integral. -/
theorem hasRootPhase_toDilogData : HasRootPhase (toDilogData D) := fun r => by
  choose t ht using fun j => Int.even_mul_succ_self (D.form j ⬝ᵥ r)
  exact ⟨by rw [powerExponent_toDilogData D r ht, quad_add_lin D r ht],
    by rw [signExponent_toDilogData, two_mul_linN]⟩

variable {D}

/-- The summands agree. -/
theorem summandAt_toDilogData {z : ℂ} (hz : z ≠ 0) (N : ℕ) {r : Fin n → ℤ}
    (hr : ∀ j, 0 ≤ D.form j ⬝ᵥ r) : summandAt (toDilogData D) N r z = D.term z r := by
  choose t ht using fun j => Int.even_mul_succ_self (D.form j ⬝ᵥ r)
  have hj : ∀ j, qPochhammerSelf (z ^ (D.sign j : ℤ)) (D.form j ⬝ᵥ r).toNat ^ D.exponent j =
      (-1) ^ (conjExponent D j * (D.form j ⬝ᵥ r)) * z ^ (-(conjExponent D j * t j)) *
        Canon.qPochhammer z (D.form j ⬝ᵥ r).toNat ^ D.exponent j := fun j => by
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hr j)
    have htj := ht j
    rw [hk] at htj ⊢
    rcases Int.units_eq_one_or (D.sign j) with h | h
    · simp [conjExponent, h, qPochhammer_eq_qPochhammerSelf]
    · have htk : t j = ((k + 1).choose 2 : ℕ) := by
        have h1 := congrArg (Int.cast : ℤ → ℚ) htj
        have h2 := Nat.cast_choose_two ℚ (k + 1)
        push_cast at h1 h2
        have h3 : (t j : ℚ) = (((k + 1).choose 2 : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast h3
      rw [conjExponent, if_neg (by rw [h]; decide), h, htk, Units.val_neg, Units.val_one,
        zpow_neg_one,
        Int.toNat_natCast, ← qPochhammer_eq_qPochhammerSelf, Canon.Kashaev.qPochhammer_inv hz,
        mul_zpow, mul_zpow, ← zpow_natCast, ← zpow_natCast z, ← zpow_neg, ← zpow_mul, ← zpow_mul,
        mul_comm (k : ℤ), neg_mul, mul_comm (D.exponent j) ((k + 1).choose 2 : ℤ)]
  change (∏ j : Fin m, Canon.qPochhammer z (∑ i, D.form j i * r i + 0 * (N : ℤ) + 0).toNat ^
    D.exponent j) * _ = _
  rw [RootSum.term, signExponent_toDilogData, powerExponent_toDilogData D r ht]
  simp only [hj, prod_mul_distrib, zpow_finsetSum (neg_ne_zero.2 (one_ne_zero (α := ℂ))),
    zpow_sub₀ hz, zpow_finsetSum hz, zpow_neg, prod_inv_distrib]
  simp only [dotProduct, zero_mul, add_zero]
  ring

/-- **The official sums are sums of the proof**, with the same values at every root of unity. -/
theorem sumAt_toDilogData {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    (N : ℂ) ^ D.level * sumAt (toDilogData D) N z = D.value N z := by
  refine congrArg _ (sum_congr (Finset.ext fun r => ?_) fun r hr =>
    summandAt_toDilogData hz N fun j => ?_)
  · simp [DilogData.indices, toDilogData, DilogTerm.index, dotProduct]
  · simp only [mem_filter, mem_Ico] at hr
    exact (hr.2 j).1

/-- **The critical points.**  The equations of the proof for the exponentials of the critical points
are the official ones, with no factor zero. -/
theorem isCriticalPower_toDilogData_iff {F : Type*} [Field F] {W : Fin n → F} :
    IsCriticalPower (toDilogData D) W ↔
      D.IsStationary W ∧ ∀ j, ∏ l, W l ^ D.form j l ≠ 1 := by
  have key : (∀ i, W i ≠ 0) → ∀ i,
      ((∏ j, (1 - ∏ l, W l ^ D.form j l) ^ (D.exponent j * D.form j i)) *
        ∏ l, W l ^ slopeExponent (toDilogData D) (Pi.single i 1) l =
          (-1) ^ signExponent (toDilogData D) (Pi.single i 1) ↔
      (∏ k, W k ^ (D.quadratic i k + D.quadratic k i)) *
        ∏ j, (1 - ∏ k, W k ^ (D.sign j * D.form j k)) ^ (D.exponent j * D.form j i) = 1) := by
    intro hW i
    have h1 : ∀ l, slopeExponent (toDilogData D) (Pi.single i 1) l =
        D.quadratic i l + D.quadratic l i - ∑ j, conjExponent D j * D.form j i * D.form j l :=
      fun l => by
        apply Int.cast_injective (α := ℚ)
        rw [slopeExponent_cast (hasRootPhase_toDilogData D)]
        have h3 : ∑ j, (conjExponent D j : ℚ) * D.form j i * D.form j l =
            ∑ j, (conjExponent D j : ℚ) / 2 * D.form j l * D.form j i +
              ∑ j, (conjExponent D j : ℚ) / 2 * D.form j i * D.form j l := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => by ring
        simp only [toDilogData, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
          mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
        push_cast
        rw [h3]
        ring
    have h2 : signExponent (toDilogData D) (Pi.single i 1) =
        ∑ j, conjExponent D j * D.form j i := by
      rw [signExponent_toDilogData]
      simp
    set M : Fin m → F := fun j => ∏ l, W l ^ D.form j l with hM
    have hM0 : ∀ j, M j ≠ 0 := fun j => prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hW l)
    have h3 : ∀ j, (1 - ∏ k, W k ^ (D.sign j * D.form j k)) ^ (D.exponent j * D.form j i) =
        (1 - M j) ^ (D.exponent j * D.form j i) * (-1) ^ (conjExponent D j * D.form j i) /
          M j ^ (conjExponent D j * D.form j i) := fun j => by
      rcases Int.units_eq_one_or (D.sign j) with h | h
      · simp [conjExponent, h, hM]
      · have h4 : ∏ k, W k ^ (D.sign j * D.form j k) = (M j)⁻¹ := by
          simp [h, hM]
        have h5 : 1 - (M j)⁻¹ = (1 - M j) * -1 / M j := by
          field_simp [hM0 j]
          ring
        rw [h4, h5, conjExponent, if_neg (by rw [h]; decide), div_zpow, mul_zpow]
    have h4 : ∏ l, W l ^ slopeExponent (toDilogData D) (Pi.single i 1) l =
        (∏ k, W k ^ (D.quadratic i k + D.quadratic k i)) /
          ∏ j, M j ^ (conjExponent D j * D.form j i) := by
      simp only [h1, zpow_sub₀ (hW _), prod_div_distrib, zpow_finsetSum (hW _)]
      rw [prod_comm]
      simp only [hM, ← prod_zpow, ← zpow_mul, mul_comm]
    rw [h4, h2, zpow_finsetSum (neg_ne_zero.2 one_ne_zero)]
    simp only [h3, prod_div_distrib, prod_mul_distrib]
    set C := ∏ j, (-1 : F) ^ (conjExponent D j * D.form j i)
    have hC : C * C = 1 := by
      simp only [C, ← prod_mul_distrib, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, prod_const_one]
    refine (mul_left_inj' (left_ne_zero_of_mul_eq_one hC)).symm.trans ?_
    rw [hC]
    exact iff_of_eq (congrArg (· = 1) (by ring))
  exact ⟨fun h => ⟨⟨h.ne_zero, fun i => (key h.ne_zero i).1 (h.equation i)⟩, h.monomial_ne_one⟩,
    fun h => ⟨h.1.1, h.2, fun i => (key h.1.1 i).2 (h.1.2 i)⟩⟩

/-- **The critical points of a sum without superfluous factors**: the equations of the proof are the
official ones when every factor has an exponent and a linear form different from zero. -/
theorem isCriticalPower_toDilogData_iff_isStationary {F : Type*} [Field F] {W : Fin n → F}
    (h : ∀ j, ∃ i, D.exponent j * D.form j i ≠ 0) :
    IsCriticalPower (toDilogData D) W ↔ D.IsStationary W := by
  rw [isCriticalPower_toDilogData_iff, and_iff_left_iff_imp]
  intro hW j hj
  obtain ⟨i, hi⟩ := h j
  have h1 : ∏ k, W k ^ (D.sign j * D.form j k) = 1 := by
    simp only [mul_comm (D.sign j : ℤ), zpow_mul, prod_zpow, hj, one_zpow]
  have h2 := hW.2 i
  rw [prod_eq_zero (mem_univ j) (by rw [h1, sub_self, zero_zpow _ hi]), mul_zero] at h2
  exact zero_ne_one h2

/-- **The double sum of the knot `6₁`**: the data of the proof and the official ones give the same
sum at every root of unity. -/
theorem sumAt_sixOneData {z : ℂ} (hz : z ≠ 0) (N : ℕ) :
    sumAt sixOneData N z = RootSum.sixOne.value N z := by
  have h1 : ∀ r : Fin 2 → ℤ, powerExponent sixOneData r =
      powerExponent (toDilogData RootSum.sixOne) r := fun r => by
    rw [powerExponent, powerExponent]
    refine congrArg Int.floor ?_
    simp [sixOneData, toDilogData, RootSum.sixOne, conjExponent, Fin.sum_univ_succ]
    ring
  have h2 : ∀ r : Fin 2 → ℤ, (-1 : ℂ) ^ signExponent sixOneData r =
      (-1) ^ signExponent (toDilogData RootSum.sixOne) r := fun r => by
    have h3 : signExponent sixOneData r = r 0 + 2 * r 1 := by
      apply Int.cast_injective (α := ℚ)
      rw [(hasRootPhase_sixOne r).2]
      simp [sixOneData]
      ring
    rw [signExponent_toDilogData, h3, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
      (even_two_mul _).neg_one_zpow, mul_one]
    simp [RootSum.sixOne, conjExponent, Fin.sum_univ_succ]
  rw [← sumAt_toDilogData hz, show RootSum.sixOne.level = 0 from rfl, zpow_zero, one_mul]
  refine sum_congr (Finset.ext fun r => ?_) fun r hr => ?_
  · rw [mem_indices_sixOneData]
    simp [DilogData.indices, toDilogData, DilogTerm.index, RootSum.sixOne, Fin.forall_fin_succ]
    omega
  · rw [summandAt, summandAt, h1, h2]
    refine congrArg (· * _) ?_
    change ∏ j : Fin 3, _ = ∏ j : Fin 4, _
    rw [Fin.prod_univ_three, Fin.prod_univ_four]
    simp [sixOneData, toDilogData, RootSum.sixOne, DilogTerm.index]
    exact Or.inl (Or.inl (pow_succ _ 2))

end Published3.Links.RootSumData
