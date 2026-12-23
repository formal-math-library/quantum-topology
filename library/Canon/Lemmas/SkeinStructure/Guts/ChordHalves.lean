/-
Closed half discs on the two sides of chords.
-/
import Canon.Lemmas.SkeinStructure.Guts.ChordCells
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half discs

Through every point of the disc a line parallel to a chord meets the circle twice, at the height
of the point.  So two closed half discs are disjoint once no point of the circle lies in both,
and a closed half disc meets the circle in an arc that the angles describe.

## Main results

* `SkeinStructure.Guts.disjoint_halves`: half discs without a common point on the circle.
* `SkeinStructure.Guts.disjoint_halves_of_angles`: the same read off the angles.
-/

open Set Metric

noncomputable section

namespace SkeinStructure.Guts

/-- Through a point of the disc passes a segment between two points of the circle on which the
function of a chord is constant. -/
theorem exists_level_segment {p q z : ℂ} (hpq : p ≠ q) (hz : ‖z‖ ≤ 1) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ z ∈ segment ℝ a b ∧ chordMap p q a = chordMap p q z ∧
      chordMap p q b = chordMap p q z := by
  set u := q - p with hu
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq.symm)
  let g : ℝ → ℝ := fun t => ‖z + t • u‖
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 ≤ 1 := by simpa [g] using hz
  have hfar : ∀ t : ℝ, |t| * ‖u‖ = 3 → 1 ≤ g t := fun t ht => by
    have h := norm_sub_norm_le (t • u) (-z)
    rw [norm_smul, Real.norm_eq_abs, ht, norm_neg, sub_neg_eq_add, add_comm] at h
    linarith
  have hlev : ∀ t : ℝ, chordMap p q (z + t • u) = chordMap p q z := fun t => by
    simp only [chordMap_apply, hu, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    ring
  set T := 3 / ‖u‖
  have hT : 0 < T := by positivity
  have hTu : |T| * ‖u‖ = 3 := by rw [abs_of_pos hT, div_mul_cancel₀ _ hu0.ne']
  obtain ⟨s, hs, hs1⟩ :=
    intermediate_value_Icc hT.le hg.continuousOn ⟨hg0, hfar T hTu⟩
  obtain ⟨r, hr, hr1⟩ :=
    intermediate_value_Icc' (neg_nonpos.2 hT.le) hg.continuousOn
      ⟨hg0, hfar (-T) (by rwa [abs_neg])⟩
  refine ⟨_, _, hr1, hs1, ?_, hlev r, hlev s⟩
  rcases (sub_nonneg.2 (hr.2.trans hs.1)).eq_or_lt with h | h
  · obtain rfl : r = 0 := by linarith [hr.2, hs.1]
    simpa using left_mem_segment ℝ z _
  · refine ⟨s / (s - r), -r / (s - r), div_nonneg hs.1 h.le,
      div_nonneg (neg_nonneg.2 hr.2) h.le, by field_simp; ring, ?_⟩
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    constructor <;> field_simp <;> ring

/-- **Half discs without a common point on the circle are disjoint.** -/
theorem disjoint_halves {p q p' q' : ℂ} (hpq : p ≠ q)
    (h : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ chordMap p q w → chordMap p' q' w < 0) :
    Disjoint (closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ chordMap p q z})
      (closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ chordMap p' q' z}) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨a, b, ha, hb, hab, hfa, hfb⟩ :=
    exists_level_segment hpq (mem_closedBall_zero_iff.1 hz.1)
  have h1 := h a ha (hfa ▸ hz.2)
  have h2 := h b hb (hfb ▸ hz.2)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hab
  have h3 : chordMap p' q' (s • a + t • b) = s * chordMap p' q' a + t * chordMap p' q' b := by
    rw [Convex.combo_affine_apply hst, smul_eq_mul, smul_eq_mul]
  have h4 : 0 ≤ chordMap p' q' (s • a + t • b) := hz'.2
  rw [h3] at h4
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_add] at h4
    nlinarith [show t = 1 by linarith]
  · nlinarith [mul_neg_of_pos_of_neg h0 h1, mul_nonpos_of_nonneg_of_nonpos ht h2.le]

/-- Every point of the circle has an angle in a given turn. -/
theorem exists_exp_eq {w : ℂ} (hw : ‖w‖ = 1) (a : ℝ) :
    ∃ c ∈ Ico a (a + 2 * Real.pi), (Circle.exp c : ℂ) = w := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
  refine ⟨toIcoMod Real.two_pi_pos a t, toIcoMod_mem_Ico Real.two_pi_pos a t, ?_⟩
  rw [show w = ((⟨w, by simpa [Submonoid.unitSphere] using hw⟩ : Circle) : ℂ) from rfl, ← ht]
  refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos a t, ?_⟩)
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  push_cast
  ring

/-- **Half discs are disjoint when the gaps of their chords cover the circle.** -/
theorem disjoint_halves_of_angles {a b a' b' : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi)
    (hab' : a' < b') (hb' : b' < a' + 2 * Real.pi) (h₁ : a < b') (h₂ : a' + 2 * Real.pi < b) :
    Disjoint (closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ chordMap (Circle.exp a) (Circle.exp b) z})
      (closedBall (0 : ℂ) 1 ∩ {z | 0 ≤ chordMap (Circle.exp a') (Circle.exp b') z}) := by
  refine disjoint_halves (fun e => ?_) fun w hw h0 => ?_
  · obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (Subtype.ext e)
    have hπ := Real.pi_pos
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl0
      nlinarith
    · simp at hl
      linarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast hl0
      nlinarith
  · obtain ⟨c, ⟨hc, hc'⟩, rfl⟩ := exists_exp_eq hw a
    have hout : ¬ (a < c ∧ c < b) := fun h => h0.not_gt ((chordMap_exp_neg_iff hab hb hc hc').2 h)
    rcases hc.eq_or_lt with rfl | hac
    · exact (chordMap_exp_neg_iff hab' hb' (by linarith) (by linarith)).2 ⟨by linarith, h₁⟩
    · have hbc : b ≤ c := not_lt.1 fun h => hout ⟨hac, h⟩
      have := (chordMap_exp_neg_iff (c := c - 2 * Real.pi) hab' hb' (by linarith) (by linarith)).2
        ⟨by linarith, by linarith⟩
      rwa [Circle.exp_sub_two_pi] at this

/-- The closed half disc is convex. -/
theorem convex_half (p q : ℂ) : Convex ℝ {z : ℂ | 0 ≤ chordMap p q z} := by
  intro y hy z hz a b ha hb hab
  show 0 ≤ chordMap p q (a • y + b • z)
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)

end SkeinStructure.Guts

end
