/-
The sign of a crossing of a tangle diagram as the sign of a determinant.
-/
import Canon.Lemmas.Tangle.MorseWord
import Mathlib.Data.Real.Sign

/-!
# The sign of a crossing

* `TangleB.IsCross.exists_front_back`: at a crossing of kind `(p, s, t)` the determinant of the
  projected velocities of the two branches, the branch in front first, is positive when
  `p ↔ s = t` and negative otherwise.
-/

namespace TangleB

variable {a c : ℕ}

namespace CrossingSign

/-- The determinant of two plane vectors with nonzero second coordinates has the sign of the
product of these coordinates when the first vector has the larger slope. -/
theorem sign_det2 {u v : ℝ × ℝ} (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) (h : v.1 / v.2 < u.1 / u.2) :
    (0 < u.2 * v.2 → 0 < det2 u v) ∧ (u.2 * v.2 < 0 → det2 u v < 0) := by
  have key : det2 u v = u.2 * v.2 * (u.1 / u.2 - v.1 / v.2) := by
    simp only [det2]
    field_simp
  rw [key]
  exact ⟨fun hpos => mul_pos hpos (sub_pos.2 h),
    fun hneg => mul_neg_of_neg_of_pos hneg (sub_pos.2 h)⟩

end CrossingSign

/-- SIGN. The two branches of a crossing, the one in front first: the sign of the determinant
of their projected velocities is the sign of the crossing. -/
theorem IsCross.exists_front_back {T : TangleB a c} {q : ℝ × ℝ} {p s t : Bool}
    (h : T.IsCross q p s t) :
    ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = q ∧ proj j'.1 = q ∧ j.1.2.1 < j'.1.2.1 ∧
      (∀ j'' ∈ T.jets, proj j''.1 = q → j''.1 = j.1 ∨ j''.1 = j'.1) ∧
      det2 (proj j.2) (proj j'.2) ≠ 0 ∧
      Real.sign (det2 (proj j.2) (proj j'.2)) = if (p = true ↔ s = t) then 1 else -1 := by
  obtain ⟨j, hj, j', hj', hq, hq', hne, honly, hz, hz', hslope, hp, hs, ht⟩ := h
  have hsg := CrossingSign.sign_det2 (u := proj j.2) (v := proj j'.2) hz hz' hslope
  have hst : s = t ↔ 0 < (proj j.2).2 * (proj j'.2).2 := by
    change s = t ↔ 0 < j.2.2.2 * j'.2.2.2
    rcases lt_or_gt_of_ne hz with h1 | h1 <;> rcases lt_or_gt_of_ne hz' with h2 | h2
    · have := mul_pos_of_neg_of_neg h1 h2
      simp [this, hs.2 h1, ht.2 h2]
    · have := mul_neg_of_neg_of_pos h1 h2
      have ht' : t = false := Bool.eq_false_iff.2 fun h => absurd (ht.1 h) (not_lt.2 h2.le)
      simp [this.not_gt, hs.2 h1, ht']
    · have := mul_neg_of_pos_of_neg h1 h2
      have hs' : s = false := Bool.eq_false_iff.2 fun h => absurd (hs.1 h) (not_lt.2 h1.le)
      simp [this.not_gt, hs', ht.2 h2]
    · have := mul_pos h1 h2
      have hs' : s = false := Bool.eq_false_iff.2 fun h => absurd (hs.1 h) (not_lt.2 h1.le)
      have ht' : t = false := Bool.eq_false_iff.2 fun h => absurd (ht.1 h) (not_lt.2 h2.le)
      simp [this, hs', ht']
  have hprod : (proj j.2).2 * (proj j'.2).2 ≠ 0 := mul_ne_zero hz hz'
  have hswap : det2 (proj j'.2) (proj j.2) = -det2 (proj j.2) (proj j'.2) := by
    simp only [det2]
    ring
  by_cases hpt : p = true
  · refine ⟨j, hj, j', hj', hq, hq', hp.1 hpt, honly, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hprod with h1 | h1
      · exact (hsg.2 h1).ne
      · exact (hsg.1 h1).ne'
    · by_cases hst' : s = t
      · rw [if_pos (by simp [hpt, hst']), Real.sign_of_pos (hsg.1 (hst.1 hst'))]
      · have hneg : (proj j.2).2 * (proj j'.2).2 < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h => hst' (hst.2 h)) hprod
        rw [if_neg (by simp [hpt, hst']), Real.sign_of_neg (hsg.2 hneg)]
  · have hlt : j'.1.2.1 < j.1.2.1 :=
      lt_of_le_of_ne (not_lt.1 fun h => hpt (hp.2 h)) (Ne.symm hne)
    refine ⟨j', hj', j, hj, hq', hq, hlt, fun j'' hj'' hq'' => (honly j'' hj'' hq'').symm,
      ?_, ?_⟩
    · rw [hswap, neg_ne_zero]
      rcases lt_or_gt_of_ne hprod with h1 | h1
      · exact (hsg.2 h1).ne
      · exact (hsg.1 h1).ne'
    · have hpf : p = false := by simpa using hpt
      by_cases hst' : s = t
      · rw [if_neg (by simp [hpf, hst']), hswap,
          Real.sign_of_neg (neg_neg_of_pos (hsg.1 (hst.1 hst')))]
      · have hneg : (proj j.2).2 * (proj j'.2).2 < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h => hst' (hst.2 h)) hprod
        rw [if_pos (by simp [hpf, hst']), hswap,
          Real.sign_of_pos (neg_pos.2 (hsg.2 hneg))]

end TangleB
