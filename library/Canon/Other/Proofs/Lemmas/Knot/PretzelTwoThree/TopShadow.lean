import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TopCurveLink
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Windings
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Monotone shadows of the graphs of the top level

In the coordinates of the thickened disc a graph over the angle round the top level has the radius
and the height of that angle, and its angle round the annulus less the shift of the chord. Shadows
with increasing angle exist in every class between one and the winding number, with crossings off
the two lines of the axis.

## Main definitions

* `Canon.PretzelTwoThree.shadowRadius`, `Canon.PretzelTwoThree.shadowHeight`
* `Canon.PretzelTwoThree.IsShadow`

## Main results

* `Canon.PretzelTwoThree.IsShadow.isGraph`
* `Canon.PretzelTwoThree.exists_isShadow`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

variable {s t : ℝ}

/-- The radius in the annulus coordinates of the points of the top level at an angle. -/
def shadowRadius (t : ℝ) : ℝ := annulusRadius (topAnnulusHeight t)

/-- The height in the thickened disc of the points of the top level at an angle. -/
def shadowHeight (t : ℝ) : ℝ := (1 + 5 / 3 * (topRadius * sin (2 * π * t))) / 2

lemma topRadicand_pos (t : ℝ) : 0 < 9 / 25 - (topRadius * sin (2 * π * t)) ^ 2 := by
  rw [mul_pow]
  nlinarith [topRadius_mem.1, topRadius_mem.2, sin_sq_le_one (2 * π * t), sq_nonneg topRadius,
    mul_le_mul_of_nonneg_left (sin_sq_le_one (2 * π * t)) (sq_nonneg topRadius)]

lemma topAnnulusHeight_sq_lt_one (t : ℝ) : topAnnulusHeight t ^ 2 < 1 := by
  rw [topAnnulusHeight, mul_pow, neg_sq, inv_pow, sq_sqrt (topRadicand_pos t).le,
    ← div_eq_mul_inv, div_lt_one (topRadicand_pos t), mul_pow, mul_pow]
  nlinarith [topRadius_mem.1, topRadius_mem.2, sin_sq_add_cos_sq (2 * π * t)]

lemma shadowRadius_mem (t : ℝ) : shadowRadius t ∈ Ioo (0 : ℝ) 1 :=
  annulusRadius_mem (topAnnulusHeight_sq_lt_one t)

lemma shadowHeight_mem (t : ℝ) : shadowHeight t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 5)).1 (by
    rw [sq_abs]; linarith [topRadicand_pos t]) : |topRadius * sin (2 * π * t)| < 3 / 5)
  rw [shadowHeight]
  constructor <;> linarith

lemma topAnnulusHeight_periodic : Periodic topAnnulusHeight 1 := fun t => by
  simp only [topAnnulusHeight, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi,
    cos_add_two_pi]

lemma shadowRadius_periodic : Periodic shadowRadius 1 := fun t => by
  rw [shadowRadius, shadowRadius, topAnnulusHeight_periodic]

lemma shadowHeight_periodic : Periodic shadowHeight 1 := fun t => by
  simp only [shadowHeight, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi]

lemma shadowRadius_neg (t : ℝ) : shadowRadius (-t) = shadowRadius t := by
  simp [shadowRadius, topAnnulusHeight, mul_neg]

lemma shadowHeight_eq_iff : shadowHeight s = shadowHeight t ↔
    sin (2 * π * s) = sin (2 * π * t) := by
  have hr : topRadius ≠ 0 := by linarith [topRadius_mem.1]
  constructor
  · intro e
    rw [shadowHeight, shadowHeight] at e
    exact mul_left_cancel₀ hr (by linarith)
  · intro e
    rw [shadowHeight, shadowHeight, e]

lemma shadowHeight_eq_half_iff : shadowHeight t = 1 / 2 ↔ sin (2 * π * t) = 0 := by
  rw [show (1 / 2 : ℝ) = shadowHeight 0 by simp [shadowHeight], shadowHeight_eq_iff, mul_zero,
    sin_zero]

lemma annulusRadius_lt_iff {y : ℝ} (h : -1 < y) : annulusRadius y < 4 / 5 ↔ y < 0 := by
  rw [annulusRadius, div_lt_div_iff₀ (by linarith) (by norm_num)]
  constructor <;> intro <;> linarith

/-- Inside the radius of the right puncture are the angles of the outer turns. -/
theorem shadowRadius_lt_iff : shadowRadius t < 4 / 5 ↔ 0 < cos (2 * π * t) := by
  have hy := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (topAnnulusHeight_sq_lt_one t))).1
  have hs : 0 < (√(9 / 25 - (topRadius * sin (2 * π * t)) ^ 2))⁻¹ :=
    inv_pos.2 (sqrt_pos.2 (topRadicand_pos t))
  rw [shadowRadius, annulusRadius_lt_iff hy, topAnnulusHeight, neg_mul,
    neg_lt_zero, mul_pos_iff_of_pos_right hs, mul_pos_iff_of_pos_left (by linarith [topRadius_mem.1] : (0 : ℝ) < topRadius)]

theorem shadowRadius_eq_iff : shadowRadius t = 4 / 5 ↔ cos (2 * π * t) = 0 := by
  have hy := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (topAnnulusHeight_sq_lt_one t))).1
  have hs := (inv_pos.2 (sqrt_pos.2 (topRadicand_pos t))).ne'
  rw [shadowRadius, annulusRadius, div_eq_div_iff (by linarith) (by norm_num)]
  constructor
  · intro e
    have h0 : topAnnulusHeight t = 0 := by linarith
    rw [topAnnulusHeight, mul_eq_zero, or_iff_left hs, neg_eq_zero, mul_eq_zero,
      or_iff_right (by linarith [topRadius_mem.1] : topRadius ≠ 0)] at h0
    exact h0
  · intro e
    rw [topAnnulusHeight, e]
    ring

lemma lt_shadowRadius_iff : 4 / 5 < shadowRadius t ↔ cos (2 * π * t) < 0 := by
  rw [lt_iff_le_and_ne, ← not_lt, ne_comm, ne_eq, shadowRadius_lt_iff, shadowRadius_eq_iff,
    not_lt, ← ne_eq, ← lt_iff_le_and_ne]

/-- Two angles have one radius when they differ by a sign and an integer. -/
theorem exists_int_of_shadowRadius_eq (h : shadowRadius s = shadowRadius t) :
    ∃ k : ℤ, t = s + k ∨ t = -s + k := by
  have hy : ∀ t, -1 < topAnnulusHeight t := fun t =>
    (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (topAnnulusHeight_sq_lt_one t))).1
  have e := congrArg annulusHeight h
  rw [shadowRadius, shadowRadius, annulusHeight_annulusRadius (hy s),
    annulusHeight_annulusRadius (hy t)] at e
  have hps := sqrt_pos.2 (topRadicand_pos s)
  have hpt := sqrt_pos.2 (topRadicand_pos t)
  rw [topAnnulusHeight, topAnnulusHeight, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff hps.ne' hpt.ne'] at e
  have hr := topRadius_mem
  have hc : cos (2 * π * s) = cos (2 * π * t) := by
    have e2 : (topRadius * cos (2 * π * s)) ^ 2 * (9 / 25 - (topRadius * sin (2 * π * t)) ^ 2) =
        (topRadius * cos (2 * π * t)) ^ 2 * (9 / 25 - (topRadius * sin (2 * π * s)) ^ 2) := by
      rw [← sq_sqrt (topRadicand_pos s).le, ← sq_sqrt (topRadicand_pos t).le, ← mul_pow,
        ← mul_pow]
      linear_combination (-(topRadius * cos (2 * π * s) *
        √(9 / 25 - (topRadius * sin (2 * π * t)) ^ 2)) - topRadius * cos (2 * π * t) *
        √(9 / 25 - (topRadius * sin (2 * π * s)) ^ 2)) * e
    have hq : topRadius ^ 2 * (9 / 25 - topRadius ^ 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (by linarith [hr.1])) fun e0 => by nlinarith [hr.1, hr.2]
    have h2 : cos (2 * π * s) ^ 2 = cos (2 * π * t) ^ 2 := mul_left_cancel₀ hq (by
      linear_combination e2 + topRadius ^ 4 * cos (2 * π * s) ^ 2 *
        sin_sq_add_cos_sq (2 * π * t) - topRadius ^ 4 * cos (2 * π * t) ^ 2 *
        sin_sq_add_cos_sq (2 * π * s))
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h' | h'
    · exact h'
    · rw [h'] at e
      have h0 : topRadius * cos (2 * π * t) *
          (√(9 / 25 - (topRadius * sin (2 * π * t)) ^ 2) +
            √(9 / 25 - (topRadius * sin (2 * π * s)) ^ 2)) = 0 := by linear_combination e
      have : cos (2 * π * t) = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (by linarith))).resolve_left
          (by linarith [hr.1])
      rw [h', this, neg_zero]
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 hc
  refine ⟨k, hk.imp (fun e' => ?_) fun e' => ?_⟩ <;>
    exact mul_left_cancel₀ two_pi_pos.ne' (by linarith)

/-- The radius moves except where the height is the middle one. -/
theorem exists_hasDerivAt_shadowRadius (t : ℝ) :
    ∃ ρ' : ℝ, HasDerivAt shadowRadius ρ' t ∧ (sin (2 * π * t) ≠ 0 → ρ' ≠ 0) := by
  set r := topRadius
  have hr : r ∈ Ioo (1 / 5 : ℝ) (3 / 5) := topRadius_mem
  set D := 9 / 25 - (r * sin (2 * π * t)) ^ 2 with hD
  have hD0 : 0 < D := topRadicand_pos t
  have hq : 0 < √D := sqrt_pos.2 hD0
  have hw : HasDerivAt (fun x => 2 * π * x) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hy : HasDerivAt topAnnulusHeight
      (2 * π * r * sin (2 * π * t) * (9 / 25 - r ^ 2) / (D * √D)) t := by
    refine (((hw.cos.const_mul r).neg.mul
      (((((hw.sin.const_mul r).pow 2).const_sub (9 / 25)).sqrt hD0.ne').inv hq.ne'))).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply, Pi.inv_apply]
    rw [← hD, sq_sqrt hD0.le]
    field_simp
    rw [hD]
    linear_combination (-(r ^ 3 * sin (2 * π * t) * 50)) * sin_sq_add_cos_sq (2 * π * t)
  have h5 : (0 : ℝ) < 5 + 3 * topAnnulusHeight t := by
    linarith [(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (topAnnulusHeight_sq_lt_one t))).1]
  refine ⟨_, ((hy.const_add 1).const_mul 4).div ((hy.const_mul 3).const_add 5) h5.ne', fun hs => ?_⟩
  set y' := 2 * π * r * sin (2 * π * t) * (9 / 25 - r ^ 2) / (D * √D)
  have hy' : y' ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_pi_pos.ne' ?_) hs) ?_)
      (mul_pos hD0 hq).ne'
    · linarith [hr.1]
    · nlinarith [hr.1, hr.2]
  refine div_ne_zero ?_ (pow_ne_zero _ h5.ne')
  rw [show 4 * y' * (5 + 3 * topAnnulusHeight t) - 4 * (1 + topAnnulusHeight t) * (3 * y') =
    8 * y' by ring]
  exact mul_ne_zero (by norm_num) hy'

lemma contDiff_shadowRadius : ContDiff ℝ ∞ shadowRadius := by
  have hy : ContDiff ℝ ∞ topAnnulusHeight :=
    (contDiff_const.mul (contDiff_const.mul contDiff_id).cos).neg.mul
      ((contDiff_const.sub ((contDiff_const.mul (contDiff_const.mul contDiff_id).sin).pow 2)).sqrt
        (fun t => (topRadicand_pos t).ne') |>.inv fun t => (sqrt_pos.2 (topRadicand_pos t)).ne')
  exact (contDiff_const.mul (contDiff_const.add hy)).div
    (contDiff_const.add (contDiff_const.mul hy)) fun t => by
      linarith [(abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (topAnnulusHeight_sq_lt_one t))).1]

lemma contDiff_shadowHeight : ContDiff ℝ ∞ shadowHeight :=
  (contDiff_const.add (contDiff_const.mul
    (contDiff_const.mul (contDiff_const.mul contDiff_id).sin))).div_const _

/-- At the middle height the radius is off the interval of the cores. -/
theorem shadowRadius_notMem (h : sin (2 * π * t) = 0) :
    shadowRadius t ∉ Ioo (2 / 3 : ℝ) (8 / 9) := by
  have hr := topRadius_mem
  have hy : topAnnulusHeight t = -(5 / 3 * topRadius) * cos (2 * π * t) := by
    rw [topAnnulusHeight, h, mul_zero, zero_pow two_ne_zero, sub_zero,
      show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    ring
  rintro ⟨h1, h2⟩
  rw [shadowRadius, annulusRadius, hy] at h1 h2
  rcases sin_eq_zero_iff_cos_eq.1 h with hc | hc <;> rw [hc] at h1 h2
  · rw [div_lt_div_iff₀ (by norm_num) (by linarith [hr.2])] at h1
    linarith [hr.1]
  · rw [div_lt_div_iff₀ (by linarith [hr.1]) (by norm_num)] at h2
    linarith [hr.1]

/-- An increasing angle of the class `d` round a shadow that winds `K` times, generic at its
crossings. -/
structure IsShadow (K d : ℕ) (a : ℤ) (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  turning : ∀ t, 0 < deriv h t
  add_one : ∀ t, h (t + 1) = h t + K
  quarter : h (1 / 4) ∈ Ioo (1 / 2 + (a : ℝ)) (3 / 2 + a)
  threeQuarters : h (3 / 4) ∈ Ioo (1 / 2 + (a : ℝ) + d) (3 / 2 + a + d)
  generic : ∀ t, (∃ k : ℤ, h t - h (-t) = k) → ∀ j : ℤ, 2 * h t ≠ j

variable {K d : ℕ} {a : ℤ} {h : ℝ → ℝ}

lemma IsShadow.strictMono (hh : IsShadow K d a h) : StrictMono h :=
  strictMono_of_deriv_pos hh.turning

/-- The graph with the shadow. -/
def shadowGraph (h : ℝ → ℝ) (t : ℝ) : ℝ := h t + chordShift (topRadius * sin (2 * π * t))

theorem IsShadow.isGraph (hh : IsShadow K d a h) : IsGraph K a (a + d) (shadowGraph h) := by
  have hr := topRadius_mem
  have hs : chordShift topRadius = 1 / 4 := by
    rw [chordShift, step_of_ge (by norm_num) hr.1.le,
      step_of_le (by norm_num) (by linarith [hr.1])]
    norm_num
  refine ⟨hh.smooth.add (contDiff_chordShift.comp
    (contDiff_const.mul (contDiff_const.mul contDiff_id).sin)), fun t => ?_, ?_, ?_⟩
  · simp only [shadowGraph, hh.add_one, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring,
      sin_add_two_pi]
    push_cast
    ring
  · obtain ⟨q1, q2⟩ := hh.quarter
    rw [shadowGraph, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two, mul_one, hs]
    constructor <;> linarith
  · obtain ⟨q1, q2⟩ := hh.threeQuarters
    rw [shadowGraph, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two,
      mul_neg_one, chordShift_neg, hs]
    push_cast
    constructor <;> linarith

/-- The coordinates of the graph with the shadow. -/
theorem topDiscPoint_graphLoop (h : ℝ → ℝ) (t : ℝ) :
    topDiscPoint (graphLoop (shadowGraph h) t) =
      (Complex.equivRealProdCLM (discCoordInv (-((shadowRadius t : ℂ) *
        Complex.exp ((2 * π * h t : ℝ) * Complex.I)))), shadowHeight t) := by
  rw [topDiscPoint_eq]
  simp only [graphLoop, shadowGraph, add_sub_cancel_right]
  rfl

/-- Shadows exist in the classes from one to the winding number. -/
theorem exists_isShadow (hd : 1 ≤ d) (hdK : d ≤ K) (a : ℤ) : ∃ h, IsShadow K d a h := by
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hd.trans hdK
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdK' : (d : ℝ) ≤ K := by exact_mod_cast hdK
  obtain ⟨g, hg, hga, -⟩ := exists_isWinding (K := (K : ℤ)) (a := a) (b := a + d)
    (x₀ := 4 / 5 + a) (y₀ := 3 / 4 + a + d) (ε := 1 / 10)
    ⟨by linarith, by linarith⟩ (by push_cast; constructor <;> linarith)
    (by push_cast; linarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
  have hmono : StrictMono g := fun x y hxy => by
    have := hg.strictMono hxy
    push_cast at this
    exact lt_of_mul_lt_mul_left this (Nat.cast_nonneg K)
  have hpos : ∀ t, 0 < deriv g t := fun t => by
    have := hg.turning t
    push_cast at this
    exact (mul_pos_iff_of_pos_left (by linarith)).1 this
  have hFm : StrictMono fun t => g t - g (-t) := fun x y hxy =>
    sub_lt_sub (hmono hxy) (hmono (neg_lt_neg hxy))
  set T := (fun t => g t - g (-t)) ⁻¹' range ((↑) : ℤ → ℝ)
  have hT : T.Countable := (countable_range _).preimage hFm.injective
  have hbad : ((fun p : ℝ × ℤ => (p.2 : ℝ) / 2 - g p.1) '' (T ×ˢ univ)).Countable :=
    (hT.prod countable_univ).image _
  obtain ⟨hq1, hq2⟩ := hg.threeQuarters
  push_cast at hq1 hq2
  set δ₁ := 5 / 4 + (a : ℝ) + d - g (3 / 4) with hδ₁
  obtain ⟨δ, hδ, hδb⟩ := (hbad.dense_compl ℝ).exists_mem_open (U := Ioo (1 / 4 : ℝ)
    (1 / 4 + min δ₁ (1 / 10))) isOpen_Ioo
      (nonempty_Ioo.2 (by linarith [lt_min (show 0 < δ₁ by linarith) (by norm_num : (0 : ℝ) < 1 / 10)]))
  obtain ⟨hδ1, hδ2⟩ := hδb
  have := min_le_left δ₁ (1 / 10)
  have := min_le_right δ₁ (1 / 10)
  refine ⟨fun t => g t + δ, hg.smooth.add contDiff_const,
    fun t => by rw [deriv_add_const]; exact hpos t, fun t => ?_, ?_, ?_, fun t ⟨k, hk⟩ j hj => ?_⟩
  · show g (t + 1) + δ = _
    rw [hg.add_one]
    push_cast
    ring
  · show g (1 / 4) + δ ∈ _
    rw [hga]
    constructor <;> linarith
  · show g (3 / 4) + δ ∈ _
    constructor <;> linarith
  · exact hδ ⟨(t, j), ⟨⟨k, by linarith⟩, mem_univ _⟩, by simp only; linarith⟩

end Canon.PretzelTwoThree

end
