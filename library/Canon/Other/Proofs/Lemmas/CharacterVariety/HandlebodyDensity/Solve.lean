import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Twist
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Pair

/-!
# Handlebody tuples with prescribed traces

Given traces for the pants decomposition of the doubled disc with holes (the holes, the curves
around the first holes on the upper sheet, those around the last holes on the lower sheet) some
tuple of a representation of the handlebody has them. Each product of first factors runs on a
conic with one free parameter and the next trace is a quadratic equation for the ratio of two
consecutive parameters.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety.HandlebodyDensity

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- A quadratic with nonzero first and last coefficient has a nonzero root. -/
private lemma exists_root_ne_zero {r β s : K} (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ r * z ^ 2 + β * z + s = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 - 4 * r * s) two_pos
  have key : r * ((-β + d) / (2 * r)) ^ 2 + β * ((-β + d) / (2 * r)) + s = 0 := by
    field_simp
    linear_combination hd
  refine ⟨_, fun e => hs ?_, key⟩
  simpa [e] using key

/-- Any generic values of the traces of a pants decomposition are taken by a representation that
extends over the handlebody. -/
theorem exists_handlebody_traces {g : ℕ} (x y : ℕ → SL(2, K))
    (hg : 0 < g) (hxy : ∀ i < g, sTr (y i) = sTr (x i)) (hW : prefixProd y g = prefixProd x g)
    (hw : sTr (prefixProd x g) ^ 2 ≠ 4)
    (hr : ∀ j, 0 < j → j < g →
      fricke (sTr (prefixProd x j)) (sTr (suffixProd g y j)) (sTr (prefixProd x g)) ≠ 2) :
    ∃ X : ℕ → SL(2, K), (∀ j < g, sTr (X j) = sTr (x j)) ∧
      (∀ j ≤ g, sTr (prefixProd X j) = sTr (prefixProd x j)) ∧
      ∀ j ≤ g, sTr (suffixProd g X j) = sTr (suffixProd g y j) := by
  obtain ⟨k, m, hm⟩ := exists_eq_conj_diag hw
  have hm2 : sTr (prefixProd x g) = (m : K) + (m : K)⁻¹ := by
    rw [hm, sTr_conj, sTr_diag, Units.val_inv_eq_inv_val]
  have hne : (m : K)⁻¹ - m ≠ 0 := sub_ne_zero.2 fun e => hw (by
    have := mul_inv_cancel₀ m.ne_zero
    rw [hm2]
    linear_combination ((m : K)⁻¹ - m) * e + 4 * this)
  let b := fun j => sTr (prefixProd x j)
  let e := fun j => sTr (suffixProd g y j)
  let p := fun j => (e j - m * b j) / ((m : K)⁻¹ - m)
  let q := fun j => b j - p j
  let r := fun j => p j * q j - 1
  have hpe : ∀ j, (m : K) * q j + (m : K)⁻¹ * p j = e j := fun j => by
    show (m : K) * (b j - p j) + _ = _
    have : p j * ((m : K)⁻¹ - m) = e j - m * b j := div_mul_cancel₀ _ hne
    linear_combination this
  have hr0 : ∀ j, 0 < j → j < g → r j ≠ 0 := fun j h0 hj h => hr j h0 hj (by
    rw [hm2, fricke]
    change b j ^ 2 + e j ^ 2 + _ - b j * e j * _ - 2 = 2
    rw [← hpe j, show b j = p j + q j by simp [q]]
    have := mul_inv_cancel₀ m.ne_zero
    linear_combination (-((m : K) - (m : K)⁻¹) ^ 2) * h +
      (4 - 2 * p j * q j - p j ^ 2 - q j ^ 2) * this)
  have hz : ∀ j, ∃ z : K, z ≠ 0 ∧ (0 < j → j + 1 < g →
      r j * z ^ 2 + (sTr (x j) - (q j * p (j + 1) + p j * q (j + 1))) * z + r (j + 1) = 0) := by
    intro j
    by_cases h : 0 < j ∧ j + 1 < g
    · obtain ⟨z, h1, h2⟩ := exists_root_ne_zero
        (β := sTr (x j) - (q j * p (j + 1) + p j * q (j + 1)))
        (hr0 j h.1 (by omega)) (hr0 (j + 1) (by omega) h.2)
      exact ⟨z, h1, fun _ _ => h2⟩
    · exact ⟨1, one_ne_zero, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  choose z hz0 hz using hz
  let u := fun j => (Finset.range j).prod z
  have hu : ∀ j, u j ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun i _ => hz0 i
  let P : ℕ → SL(2, K) := fun j =>
    if j = 0 then 1 else if g ≤ j then diag m else
      ⟨!![p j, u j; r j / u j, q j], by
        rw [Matrix.det_fin_two_of]; field_simp [hu j]; simp [r]⟩
  have hPj : ∀ j, 0 < j → j < g → (P j).1 = !![p j, u j; r j / u j, q j] := fun j h0 hj => by
    simp [P, h0.ne', Nat.not_le.2 hj]
  have hP0 : P 0 = 1 := if_pos rfl
  have hPg : P g = diag m := by simp [P, hg.ne']
  have hpre : ∀ j, prefixProd (fun i => (P i)⁻¹ * P (i + 1)) j = P j := fun j => by
    induction j with
    | zero => simp [hP0]
    | succ j ih => rw [prefixProd_succ, ih, mul_inv_cancel_left]
  have hb : ∀ j ≤ g, sTr (P j) = b j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [hP0, b, sTr_eq]
    rcases hj.lt_or_eq with hj | rfl
    · rw [sTr_eq, hPj j h0 hj]; simp [q]
    · rw [hPg, sTr_diag, Units.val_inv_eq_inv_val]; exact hm2.symm
  have he : ∀ j ≤ g, sTr ((P j)⁻¹ * P g) = e j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [e, hP0, suffixProd_zero, hW, hPg, sTr_diag, hm2]
    rcases hj.lt_or_eq with hj | rfl
    · rw [← hpe j, hPg, sTr_eq, mul_entry, mul_entry, Matrix.SpecialLinearGroup.coe_inv,
        hPj j h0 hj, coe_diag]
      simp [Matrix.adjugate_fin_two, mul_comm]
    · simp [e, suffixProd_self, sTr_eq]
  refine ⟨fun i => (P i)⁻¹ * P (i + 1), fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp only [hP0, inv_one, one_mul]
      rw [hb 1 hg]
      simp [b, prefixProd_succ]
    rcases (Nat.succ_le_of_lt hj).lt_or_eq with hj' | hj'
    · rw [sTr_eq, mul_entry, mul_entry, Matrix.SpecialLinearGroup.coe_inv, hPj j h0 hj,
        hPj (j + 1) (by omega) hj']
      have hzj := hz j h0 hj'
      have huz : u (j + 1) = u j * z j := Finset.prod_range_succ z j
      have := hu j
      have := hz0 j
      simp [Matrix.adjugate_fin_two, huz]
      field_simp
      linear_combination -hzj
    · subst hj'
      rw [he j (by omega)]
      have hsuf := suffixProd_eq_mul (j + 1) y j
      rw [suffixProd_self, mul_one] at hsuf
      simp [e, hsuf, hxy j (by omega)]
  · rw [hpre, hb j hj]
  · rw [suffixProd, hpre, hpre, he j hj]

end Canon.CharacterVariety.HandlebodyDensity
