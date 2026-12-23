import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.TraceMoves
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The part of highest degree of the trace at a slope

The trace at the slope `(a, b)` of a four-punctured sphere has, as part of highest degree in
`(c, y)`, a product of powers of `y` and `c - y`: the exponent of the second is the distance of
`b` from the multiples of `2 a`. The distance is additive on neighbouring slopes.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.slopeTop_add`
-/

noncomputable section

open Polynomial

namespace Canon.UnorientedVirtualTangleDiagram

/-- The distance of the second entry of a slope from the multiples of twice the first. -/
def slopeDistance (v : ℤ × ℤ) : ℕ :=
  min (v.2 % (2 * |v.1|)).natAbs (2 * |v.1| - v.2 % (2 * |v.1|)).natAbs

/-- The part of highest degree at `c = 1` of the trace at a slope that is not vertical. -/
def slopeTop (v : ℤ × ℤ) : ℤ[X] :=
  -((-X) ^ (v.1.natAbs - slopeDistance v) * (X - 1) ^ slopeDistance v)

theorem slopeDistance_neg (v : ℤ × ℤ) : slopeDistance (-v) = slopeDistance v := by
  simp only [slopeDistance, Prod.fst_neg, Prod.snd_neg, abs_neg]
  rcases eq_or_ne v.1 0 with h | h
  · simp [h]
  have hpos : 0 < |v.1| := abs_pos.2 h
  rcases eq_or_ne (v.2 % (2 * |v.1|)) 0 with h0 | h0
  · rw [Int.emod_eq_zero_of_dvd (dvd_neg.2 (Int.dvd_of_emod_eq_zero h0)), h0]
  · have h1 := Int.emod_nonneg v.2 (b := 2 * |v.1|) (by omega)
    have h2 := Int.emod_lt_of_pos v.2 (b := 2 * |v.1|) (by omega)
    have h3 : -v.2 % (2 * |v.1|) = 2 * |v.1| - v.2 % (2 * |v.1|) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv v.2 (2 * |v.1|)]
      rw [show -(v.2 % (2 * |v.1|) + 2 * |v.1| * (v.2 / (2 * |v.1|))) =
          (2 * |v.1| - v.2 % (2 * |v.1|)) + 2 * |v.1| * (-1 - v.2 / (2 * |v.1|)) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h3]
    omega

theorem slopeTop_neg (v : ℤ × ℤ) : slopeTop (-v) = slopeTop v := by
  simp [slopeTop, slopeDistance_neg]

/-- The distance from the position between two consecutive multiples of the first entry. -/
theorem slopeDistance_eq {a b n r : ℤ} (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ a)
    (hb : b = n * a + r) :
    (slopeDistance (a, b) : ℤ) = if Even n then r else a - r := by
  simp only [slopeDistance, abs_of_pos ha]
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h : b % (2 * a) = r := by
      rw [hb, show n * a + r = r + 2 * a * k by rw [hk]; ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt hr (by omega)]
    rw [if_pos ⟨k, hk⟩, h]
    omega
  · rw [if_neg (Int.not_even_iff_odd.2 ⟨k, hk⟩)]
    rcases eq_or_lt_of_le hr' with h' | h'
    · have h : b % (2 * a) = 0 := by
        rw [hb, h', show n * a + a = 2 * a * (k + 1) by rw [hk]; ring, Int.mul_emod_right]
      rw [h]
      omega
    · have h : b % (2 * a) = a + r := by
        rw [hb, show n * a + r = a + r + 2 * a * k by rw [hk]; ring, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
      rw [h]
      omega

theorem exists_position {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ n r : ℤ, 0 ≤ r ∧ r < a ∧ b = n * a + r :=
  ⟨b / a, b % a, Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b ha, by
    rw [mul_comm]; exact (Int.mul_ediv_add_emod b a).symm⟩

theorem slopeDistance_le {v : ℤ × ℤ} (h : v.1 ≠ 0) : slopeDistance v ≤ v.1.natAbs := by
  have key : ∀ a b : ℤ, 0 < a → (slopeDistance (a, b) : ℤ) ≤ a := by
    intro a b ha
    obtain ⟨n, r, hr, hr', hb⟩ := exists_position ha b
    rw [slopeDistance_eq ha hr hr'.le hb]
    split_ifs <;> omega
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have : (slopeDistance (-v) : ℤ) ≤ -v.1 := key _ _ (Int.neg_pos.2 hneg)
    rw [slopeDistance_neg] at this
    omega
  · have : (slopeDistance v : ℤ) ≤ v.1 := key _ _ hpos
    omega

/-- The distance has the parity of the second entry. -/
theorem even_slopeDistance_iff {v : ℤ × ℤ} (h : v.1 ≠ 0) : Even (slopeDistance v) ↔ Even v.2 := by
  have key : ∀ a b : ℤ, 0 < a → (Even (slopeDistance (a, b)) ↔ Even b) := by
    intro a b ha
    obtain ⟨n, r, hr, hr', hb⟩ := exists_position ha b
    have h' := slopeDistance_eq ha hr hr'.le hb
    rw [← Int.even_coe_nat, h', hb]
    split_ifs with hn <;> simp [Int.even_add, Int.even_sub, Int.even_mul, hn]
  rcases lt_or_gt_of_ne h with hneg | hpos
  · rw [← slopeDistance_neg, ← even_neg (a := v.2)]
    exact key _ _ (Int.neg_pos.2 hneg)
  · exact key _ _ hpos

theorem slopeDistance_add_of_pos {v w : ℤ × ℤ} (hv : 0 < v.1) (hw : 0 < w.1)
    (hdet : slopeDet v w = 1) : slopeDistance (v + w) = slopeDistance v + slopeDistance w := by
  obtain ⟨n, r, hr, hr', hb⟩ := exists_position hv v.2
  obtain ⟨s, hs⟩ : ∃ s, w.2 = n * w.1 + s := ⟨_, (add_sub_cancel _ _).symm⟩
  -- no multiple lies strictly between neighbours
  have hkey : s * v.1 = r * w.1 + 1 := by
    rw [slopeDet, hb, hs] at hdet
    linear_combination hdet
  have hs0 : 0 ≤ s := by
    have : 0 < s * v.1 := by rw [hkey]; nlinarith
    exact (pos_of_mul_pos_left this hv.le).le
  have hs1 : s ≤ w.1 := by
    refine le_of_mul_le_mul_right ?_ hv
    rw [hkey]
    nlinarith [mul_le_mul_of_nonneg_right (show r + 1 ≤ v.1 by omega) hw.le]
  have h₁ : (slopeDistance v : ℤ) = _ := slopeDistance_eq hv hr hr'.le hb
  have h₂ : (slopeDistance w : ℤ) = _ := slopeDistance_eq hw hs0 hs1 hs
  have h₃ : (slopeDistance (v + w) : ℤ) = if Even n then r + s else v.1 + w.1 - (r + s) :=
    slopeDistance_eq (b := v.2 + w.2) (add_pos hv hw) (by omega) (by omega) (by rw [hb, hs]; ring)
  split_ifs at h₁ h₂ h₃ <;> omega

/-- The distance is additive on neighbouring slopes on one side. -/
theorem slopeDistance_add {v w : ℤ × ℤ} (hvw : 0 < v.1 * w.1)
    (hdet : (slopeDet v w).natAbs = 1) :
    slopeDistance (v + w) = slopeDistance v + slopeDistance w := by
  have key : ∀ v w : ℤ × ℤ, 0 < v.1 → 0 < w.1 → (slopeDet v w).natAbs = 1 →
      slopeDistance (v + w) = slopeDistance v + slopeDistance w := by
    intro v w hv hw h
    rcases Int.natAbs_eq_iff.1 h with h | h
    · exact slopeDistance_add_of_pos hv hw h
    · rw [add_comm v, slopeDistance_add_of_pos hw hv (by
        simp only [slopeDet] at h ⊢; push_cast at h; linarith), add_comm]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · exact key v w hv hw hdet
  · have := key (-v) (-w) (Int.neg_pos.2 hv) (Int.neg_pos.2 hw) (by
      rw [← hdet]; congr 1; simp only [slopeDet, Prod.fst_neg, Prod.snd_neg]; ring)
    rwa [← neg_add, slopeDistance_neg, slopeDistance_neg, slopeDistance_neg] at this

theorem slopeTop_add {v w : ℤ × ℤ} (hvw : 0 < v.1 * w.1) (hdet : (slopeDet v w).natAbs = 1) :
    slopeTop (v + w) = -(slopeTop v * slopeTop w) := by
  have hd := slopeDistance_add hvw hdet
  have habs : (v + w).1.natAbs = v.1.natAbs + w.1.natAbs := by
    rw [Prod.fst_add]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hvw with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> omega
  have h1 := slopeDistance_le (left_ne_zero_of_mul hvw.ne')
  have h2 := slopeDistance_le (right_ne_zero_of_mul hvw.ne')
  rw [slopeTop, slopeTop, slopeTop, habs, hd, show v.1.natAbs + w.1.natAbs -
      (slopeDistance v + slopeDistance w) = (v.1.natAbs - slopeDistance v) +
        (w.1.natAbs - slopeDistance w) by omega, pow_add, pow_add]
  ring

/-- The two linear forms. -/
theorem slopeTop_of_natAbs_eq_one {v : ℤ × ℤ} (h : v.1.natAbs = 1) :
    slopeTop v = if Even v.2 then X else 1 - X := by
  have hle := slopeDistance_le (v := v) (by omega)
  have he := even_slopeDistance_iff (v := v) (by omega)
  rw [slopeTop, h]
  split_ifs with hb
  · have : slopeDistance v = 0 := by
      rcases he.2 hb with ⟨k, hk⟩; omega
    simp [this]
  · have : slopeDistance v = 1 := by
      rcases Nat.not_even_iff_odd.1 (mt he.1 hb) with ⟨k, hk⟩; omega
    simp [this]

theorem slopeTop_ne_zero (v : ℤ × ℤ) : slopeTop v ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 X_ne_zero))
    (pow_ne_zero _ (X_sub_C_ne_zero 1)))

end Canon.UnorientedVirtualTangleDiagram

end
