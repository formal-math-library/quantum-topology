/-
Printed values that the modified 6j-symbols of quantum `sl(2)` cannot take.
-/
import Canon.Models.FurtherTheory.ModifiedSixJ.SlTwo

/-!
# Two entries that fail in Lean, as we read them, in the table of modified 6j-symbols at the sixth root of unity

The published table gives the modified 6j-symbols of quantum `sl(2)` at `q = exp (π i / 3)` for
three kinds of tuples of indices. Two of its rows contradict the published symmetries and the
orthonormality relation.

## Main results

* `FurtherTheory.PublishedSixJ.not_isTetrahedral_mid`: the value printed for `k = i + j`,
  `l = n - j`, `m = n + i` lacks the symmetries of the tetrahedron.
* `FurtherTheory.PublishedSixJ.not_isOrthonormal_top_mid`: the value printed for `k = i + j`,
  `l = n - j`, `m = n + i + 2` contradicts them and the orthonormality relation.
-/

open CGP QuantumGroup.SemiRestricted QuantumGroup.SemiRestricted.WeightRep

namespace FurtherTheory.PublishedSixJ

/-- A fraction whose denominator does not divide the numerator is an index. -/
theorem exists_index (p q : ℤ) (hq : q ≠ 0) (h : ¬q ∣ p) : ∃ a : NonInteger, (a : ℂ) = p / q := by
  refine ⟨⟨p / q, fun z e => h ⟨z, ?_⟩⟩, rfl⟩
  rw [div_eq_iff (Int.cast_ne_zero.2 hq)] at e
  exact_mod_cast e.trans (mul_comm _ _)

/-- No function of six indices with the symmetries of the tetrahedron is minus the sum of the powers
of `q` with the exponents `i+j-n`, `i-j+n`, `-i+j+n` and their negatives for all indices with
`k = i + j`, `l = n - j` and `m = n + i`. -/
theorem not_isTetrahedral_mid {S : SixIndexFunction}
    (H : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i →
      S i j k l m n = -(qPow 3 (i + j - n) + qPow 3 (i - j + n) + qPow 3 (-i + j + n) +
        qPow 3 (i - j - n) + qPow 3 (-i + j - n) + qPow 3 (-i - j + n))) : ¬IsTetrahedral S := by
  intro hS
  obtain ⟨i, hi⟩ := exists_index 3 4 (by decide) (by decide)
  obtain ⟨j, hj⟩ := exists_index 3 2 (by decide) (by decide)
  obtain ⟨k, hk⟩ := exists_index 9 4 (by decide) (by decide)
  have dual : ∀ a : NonInteger, ((dualIndex a : NonInteger) : ℂ) = -a := fun _ => rfl
  have e := (hS i j k (dualIndex i) j i).1
  rw [H _ _ _ _ _ _ (by simp only [hi, hj, hk]; norm_num)
    (by simp only [dual, hi, hj]; norm_num) (by simp only [hi, hj]; norm_num),
    H _ _ _ _ _ _ (by simp only [dual, hi, hj, hk]; norm_num)
    (by simp only [dual, hi, hj, hk]; norm_num) (by simp only [dual, hi, hj]; norm_num)] at e
  simp only [dual, hi, hj, hk] at e
  norm_num at e
  have h3 : qPow 3 3 = -1 := by exact_mod_cast qPow_cast_self (r := 3) three_ne_zero
  have h3' : qPow 3 (-3) = -1 := by rw [qPow_neg_eq_inv, h3]; norm_num
  have h32 : qPow 3 (3 / 2) = -qPow 3 (-(3 / 2)) := by
    rw [← neg_one_mul, ← h3, qPow_mul_qPow]
    norm_num
  have h92 : qPow 3 (9 / 2) = -qPow 3 (3 / 2) := by
    rw [← neg_one_mul, ← h3, qPow_mul_qPow]
    norm_num
  have h92' : qPow 3 (-(9 / 2)) = -qPow 3 (-(3 / 2)) := by
    rw [qPow_neg_eq_inv, h92, qPow_neg_eq_inv, inv_neg]
  rw [qPow_zero_eq_one, h92, h92', h3, h3', h32] at e
  exact two_ne_zero (α := ℂ) (by linear_combination -e)

/-- No function of six indices with the symmetries of the tetrahedron and the orthonormality
relation is `{j+2} {n+1}` for all indices with `k = i + j`, `l = n - j` and `m = n + i + 2`. -/
theorem not_isOrthonormal_top_mid {S : SixIndexFunction}
    (H : ∀ i j k l m n : NonInteger, (k : ℂ) = i + j → (l : ℂ) = n - j → (m : ℂ) = n + i + 2 →
      S i j k l m n = qBrace 3 (j + 2) * qBrace 3 (n + 1)) (hS : IsTetrahedral S) :
    ¬IsOrthonormal (fun c => (qBrace 3 (c - 1) * qBrace 3 (c - 2))⁻¹) S := by
  intro ho
  have inv := slTwoData.involutive
  obtain ⟨i, hi⟩ := exists_index 3 4 (by decide) (by decide)
  obtain ⟨j, hj⟩ := exists_index (-1) 4 (by decide) (by decide)
  obtain ⟨k, hk⟩ := exists_index 1 2 (by decide) (by decide)
  obtain ⟨l, hl⟩ := exists_index (-5) 4 (by decide) (by decide)
  obtain ⟨m, hm⟩ := exists_index 5 4 (by decide) (by decide)
  obtain ⟨n, hn⟩ := exists_index (-3) 2 (by decide) (by decide)
  have dual : ∀ a : NonInteger, ((dualIndex a : NonInteger) : ℂ) = -a := fun _ => rfl
  have e := ho i j k l m n k (by rw [hi, hj, hk]; norm_num) (by rw [hi, hj, hl, hm]; norm_num)
    (by rw [hj, hl, hn]; norm_num) (by rw [hj, hl, hk]; norm_num)
  have e₁ : S i j k l m k = S (dualIndex k) (dualIndex i) (dualIndex m) k (dualIndex l) j := by
    rw [(hS i j k l m k).2, (hS k l m _ _ _).2, inv j, (hS m (dualIndex k) _ _ _ _).1]
  have e₂ : S k (dualIndex j) i k m l = S (dualIndex m) i (dualIndex k) j (dualIndex l) k := by
    rw [(hS k (dualIndex j) i k m l).2, inv j, (hS i k m _ _ _).1, (hS k _ _ _ _ _).1, inv i]
  rw [e₁, e₂, H, H, H, H] at e
  · simp only [dual, hi, hj, hk, hl, hn] at e
    norm_num at e
    have neg : ∀ x : ℂ, qBrace 3 (-x) = -qBrace 3 x := fun x => by
      rw [qBrace, qBrace, neg_neg, neg_sub]
    have h3 : ∀ x : ℂ, qBrace 3 (3 - x) = qBrace 3 x := fun x => by
      have := qBrace_add_cast_self (-x) (r := 3) three_ne_zero
      rw [neg, neg_neg] at this
      rw [← this]
      congr 1
      push_cast
      ring
    have a₁ : qBrace 3 (7 / 4) = qBrace 3 (5 / 4) := by rw [← h3]; norm_num
    have a₂ : qBrace 3 (9 / 4) = qBrace 3 (3 / 4) := by rw [← h3]; norm_num
    have a₃ : qBrace 3 (11 / 4) = qBrace 3 (1 / 4) := by rw [← h3]; norm_num
    have a₄ : qBrace 3 (5 / 2) = qBrace 3 (1 / 2) := by rw [← h3]; norm_num
    have a₅ : qBrace 3 (7 / 2) = -qBrace 3 (1 / 2) := by rw [← neg, ← h3]; norm_num
    have b₁ := qBrace_add_ne_zero k.2 0
    have b₂ := qBrace_add_ne_zero k.2 1
    rw [hk] at b₁ b₂
    norm_num at b₁ b₂
    simp only [neg, a₁, a₂, a₃, a₄, a₅] at e
    field_simp at e
    exact mul_ne_zero b₂ (pow_ne_zero 2 b₁) (by rw [← e]; ring)
  all_goals
    simp only [dual, hi, hj, hk, hl, hm, hn]
    norm_num

end FurtherTheory.PublishedSixJ
