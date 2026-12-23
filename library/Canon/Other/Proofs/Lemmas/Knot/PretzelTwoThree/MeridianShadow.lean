import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TopShadow
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TransportCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The shadow of the meridian loop of the top level

At the top the circle between the sides at the bottom is the loop of height
`w = -1/2 + sin 2πt / 3` at the angle `t - 5/12 + sin 2πt` round the annulus of the thickened disc.
Its shadow has transversal double points only, none of them on the radial lines through the arcs
of the disc, and meets the ray three times and the segment at most twice.

## Main definitions

* `Canon.PretzelTwoThree.meridianWave`, `Canon.PretzelTwoThree.meridianTurn`
* `Canon.PretzelTwoThree.meridianLoop`: the loop.

## Main results

* `Canon.PretzelTwoThree.levelMoves_meridianLoop`
* `Canon.PretzelTwoThree.meridian_double`
* `Canon.PretzelTwoThree.exists_meridian_cuts`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The angle round the inner circle of the meridian loop. -/
def meridianWave (t : ℝ) : ℝ := -1 / 2 + sin (2 * π * t) / 3

/-- The angle of the meridian loop round the annulus of the disc. -/
def meridianTurn (t : ℝ) : ℝ := t - 5 / 12 + sin (2 * π * t)

/-- The meridian loop of the top level. -/
def meridianLoop (t : ℝ) : ℝ × ℝ :=
  (meridianTurn t + chordShift (topRadius * sin (2 * π * meridianWave t)), meridianWave t)

lemma sin_turn_add_int (t : ℝ) (k : ℤ) : sin (2 * π * (t + k)) = sin (2 * π * t) := by
  rw [mul_add, mul_comm (2 * π) (k : ℝ), sin_add_int_mul_two_pi]

lemma cos_turn_add_int (t : ℝ) (k : ℤ) : cos (2 * π * (t + k)) = cos (2 * π * t) := by
  rw [mul_add, mul_comm (2 * π) (k : ℝ), cos_add_int_mul_two_pi]

lemma meridianWave_add_int (t : ℝ) (k : ℤ) : meridianWave (t + k) = meridianWave t := by
  rw [meridianWave, meridianWave, sin_turn_add_int]

lemma meridianTurn_add_int (t : ℝ) (k : ℤ) : meridianTurn (t + k) = meridianTurn t + k := by
  rw [meridianTurn, meridianTurn, sin_turn_add_int]; ring

lemma meridianWave_mem (t : ℝ) : meridianWave t ∈ Icc (-5 / 6 : ℝ) (-1 / 6) := by
  constructor <;> rw [meridianWave] <;>
    linarith [neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

lemma contDiff_sin_turn : ContDiff ℝ ∞ fun t : ℝ => sin (2 * π * t) :=
  contDiff_sin.comp (contDiff_const.mul contDiff_id)

lemma contDiff_meridianWave : ContDiff ℝ ∞ meridianWave :=
  contDiff_const.add (contDiff_sin_turn.div_const _)

lemma contDiff_meridianTurn : ContDiff ℝ ∞ meridianTurn :=
  (contDiff_id.sub contDiff_const).add contDiff_sin_turn

theorem isCrossGraph_meridianWave : IsCrossGraph (-2) (-1) meridianWave where
  smooth := contDiff_meridianWave
  periodic t := by simpa using meridianWave_add_int t 1
  threeQuarters := by
    rw [meridianWave, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    norm_num
  quarter := by
    rw [meridianWave, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
    norm_num

/-! ### The sine on a period -/

lemma fract_of_three_quarters_le_sin {t : ℝ} (h : 3 / 4 ≤ sin (2 * π * t)) :
    Int.fract t ∈ Ioo (1 / 12 : ℝ) (5 / 12) := by
  have e : sin (2 * π * Int.fract t) = sin (2 * π * t) := by
    rw [← sin_turn_add_int (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  rw [← e] at h
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  by_contra hne
  simp only [mem_Ioo, not_and_or, not_lt] at hne
  have key : ∀ x ∈ Icc (0 : ℝ) (1 / 12), sin (2 * π * x) ≤ 1 / 2 := fun x hx => by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos, hx.1])
      (by linarith [pi_pos]) (by nlinarith [pi_pos, hx.2])
  rcases hne with a | a
  · linarith [key _ ⟨h0, a⟩]
  rcases le_or_gt (Int.fract t) (1 / 2) with b | b
  · have := key (1 / 2 - Int.fract t) ⟨by linarith, by linarith⟩
    rw [show 2 * π * (1 / 2 - Int.fract t) = π - 2 * π * Int.fract t by ring, sin_pi_sub] at this
    linarith
  · have := sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * π * (Int.fract t - 1))
      (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [show Int.fract t - 1 = Int.fract t + ((-1 : ℤ) : ℝ) by push_cast; ring,
      sin_turn_add_int] at this
    linarith

lemma fract_of_sin_le_neg {t : ℝ} (h : sin (2 * π * t) ≤ -3 / 4) :
    Int.fract t ∈ Ioo (7 / 12 : ℝ) (11 / 12) := by
  have h' : 3 / 4 ≤ sin (2 * π * (t - 1 / 2)) := by
    rw [show 2 * π * (t - 1 / 2) = 2 * π * t - π by ring, sin_sub_pi]; linarith
  obtain ⟨a, b⟩ := fract_of_three_quarters_le_sin h'
  have hf : Int.fract t = Int.fract (t - 1 / 2) + 1 / 2 :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊t - 1 / 2⌋, by
      have := Int.fract_add_floor (t - 1 / 2); linarith⟩
  constructor <;> linarith

lemma fract_of_sin_eq_three_quarters {t : ℝ} (h : sin (2 * π * t) = 3 / 4) :
    Int.fract t < 1 / 6 ∨ 1 / 3 < Int.fract t := by
  by_contra hne
  simp only [not_or, not_lt] at hne
  have e : sin (2 * π * Int.fract t) = 3 / 4 := by
    rw [← h, ← sin_turn_add_int (Int.fract t) ⌊t⌋, Int.fract_add_floor]
  have key : ∀ x ∈ Icc (1 / 6 : ℝ) (1 / 4), √3 / 2 ≤ sin (2 * π * x) := fun x hx => by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by nlinarith [pi_pos, hx.2]) (by nlinarith [pi_pos, hx.1])
  have h3 : 3 / 2 < √3 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  rcases le_or_gt (Int.fract t) (1 / 4) with a | a
  · linarith [key _ ⟨hne.1, a⟩]
  · have := key (1 / 2 - Int.fract t) ⟨by linarith, by linarith⟩
    rw [show 2 * π * (1 / 2 - Int.fract t) = π - 2 * π * Int.fract t by ring, sin_pi_sub] at this
    linarith

/-! ### The loop -/

/-- The straight family from the sheared crossing loop to the meridian loop. -/
def meridianFamily (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2 + ((1 - x.1) * -shortBump (meridianWave x.2) +
    x.1 * (sin (2 * π * x.2) - 5 / 12 + chordShift (topRadius * sin (2 * π * meridianWave x.2)))),
    meridianWave x.2)

lemma chordShift_topRadius_mul {x : ℝ} :
    (x = 1 → chordShift (topRadius * x) = 1 / 4) ∧
      (x = -1 → chordShift (topRadius * x) = -(1 / 4)) := by
  have hr := topRadius_mem
  constructor <;> rintro rfl
  · rw [mul_one, chordShift_of_ge hr.1.le]
  · rw [mul_neg_one, chordShift_neg, chordShift_of_ge hr.1.le]

theorem isLevelLoop_meridianFamily {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsLevelLoop fun t => meridianFamily (s, t) where
  smooth := by
    show ContDiff ℝ ∞ fun t => (t + ((1 - s) * -shortBump (meridianWave t) + s *
      (sin (2 * π * t) - 5 / 12 + chordShift (topRadius * sin (2 * π * meridianWave t)))),
      meridianWave t)
    exact (contDiff_id.add ((contDiff_const.mul (contDiff_shortBump.comp
      contDiff_meridianWave).neg).add (contDiff_const.mul ((contDiff_sin_turn.sub
        contDiff_const).add (contDiff_chordShift.comp (contDiff_const.mul (contDiff_sin.comp
          (contDiff_const.mul contDiff_meridianWave)))))))).prodMk contDiff_meridianWave
  periodic := ⟨1, 0, fun t => by
    have e := sin_turn_add_int t 1
    have e' := meridianWave_add_int t 1
    rw [Int.cast_one] at e e'
    simp only [meridianFamily, e, e', Prod.mk_add_mk, Int.cast_one, Int.cast_zero, add_zero]
    exact Prod.ext (by ring) rfl⟩
  injective a b := fun ⟨k, l, e⟩ => by
    simp only [meridianFamily, Prod.mk_add_mk, Prod.mk.injEq] at e
    have ha := meridianWave_mem a
    have hb := meridianWave_mem b
    have hl : (l : ℝ) < 1 ∧ (-1 : ℝ) < l := ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    have : l = 0 := by
      have h1 : l < 1 := by exact_mod_cast hl.1
      have h2 : (-1 : ℤ) < l := by exact_mod_cast hl.2
      omega
    subst this
    rw [Int.cast_zero, add_zero] at e
    have hsin : sin (2 * π * a) = sin (2 * π * b) := by
      have := e.2; simp only [meridianWave] at this; linarith
    rw [hsin, e.2] at e
    exact ⟨-k, by push_cast; linarith [e.1]⟩
  moving t e := by
    set G : ℝ → ℝ := fun w => (1 - s) * -shortBump w +
      s * (3 * (w + 1 / 2) - 5 / 12 + chordShift (topRadius * sin (2 * π * w))) with hG'
    have hfun : (fun t => meridianFamily (s, t)) =
        fun t => (t + G (meridianWave t), meridianWave t) := funext fun t => by
      simp only [meridianFamily, hG', meridianWave]; ring_nf
    have hG : ContDiff ℝ ∞ G :=
      (contDiff_const.mul contDiff_shortBump.neg).add (contDiff_const.mul
        (((contDiff_const.mul (contDiff_id.add contDiff_const)).sub contDiff_const).add
          (contDiff_chordShift.comp
            (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul contDiff_id))))))
    have hW := ((contDiff_meridianWave.differentiable (by simp)) t).hasDerivAt
    have hd : HasDerivAt (fun t => (t + G (meridianWave t), meridianWave t))
        (1 + deriv G (meridianWave t) * deriv meridianWave t, deriv meridianWave t) t :=
      ((hasDerivAt_id' t).add (((hG.differentiable (by simp)) _).hasDerivAt.comp t hW)).prodMk hW
    rw [hfun, hd.deriv, Prod.mk_eq_zero] at e
    rw [e.2] at e
    simp at e
  free t k l := by
    have hW := meridianWave_mem t
    have hc := chordShift_topRadius_mul (x := sin (2 * π * meridianWave t))
    constructor <;> intro e <;> simp only [meridianFamily, Prod.mk.injEq] at e
    · have : l = -1 := by
        have h1 : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [e.2, hW.2])
        have h2 : -2 < l := by exact_mod_cast (show (-2 : ℝ) < l by linarith [e.2, hW.1])
        omega
      subst this
      have hw : meridianWave t = -3 / 4 := by rw [e.2]; norm_num
      have hσ : sin (2 * π * t) = -3 / 4 := by rw [meridianWave] at hw; linarith
      have hb : shortBump (meridianWave t) = 1 := by
        rw [hw, show (-3 : ℝ) / 4 = 1 / 4 + ((-1 : ℤ) : ℝ) by norm_num, shortBump_add_int,
          shortBump_quarter]
      have hcs : chordShift (topRadius * sin (2 * π * meridianWave t)) = 1 / 4 :=
        hc.1 (by rw [hw, show 2 * π * (-3 / 4) = π / 2 - 2 * π by ring, sin_sub_two_pi,
          sin_pi_div_two])
      rw [hσ, hb, hcs] at e
      have hf := fract_of_sin_le_neg (show sin (2 * π * t) ≤ -3 / 4 by linarith)
      have hf' : Int.fract t < 2 / 3 ∨ 5 / 6 < Int.fract t := by
        have h' : sin (2 * π * (t - 1 / 2)) = 3 / 4 := by
          rw [show 2 * π * (t - 1 / 2) = 2 * π * t - π by ring, sin_sub_pi, hσ]; norm_num
        have hh : Int.fract (t - 1 / 2) = Int.fract t - 1 / 2 :=
          Int.fract_eq_iff.2 ⟨by linarith [hf.1], by linarith [Int.fract_lt_one t], ⌊t⌋, by
            have := Int.fract_add_floor t; linarith⟩
        rcases fract_of_sin_eq_three_quarters h' with a | a
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      have hfl := Int.fract_add_floor t
      have key : ((k - ⌊t⌋ + 1 : ℤ) : ℝ) = Int.fract t + s / 12 - 3 / 4 := by
        push_cast; linarith [e.1]
      rcases lt_trichotomy (k - ⌊t⌋ + 1) 0 with a | a | a
      · have : ((k - ⌊t⌋ + 1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k - ⌊t⌋ + 1 ≤ -1 by omega)
        linarith [hf.1, hs.1]
      · rw [a, Int.cast_zero] at key
        rcases hf' with b | b <;> linarith [hs.1, hs.2]
      · have : (1 : ℝ) ≤ ((k - ⌊t⌋ + 1 : ℤ) : ℝ) := by
          exact_mod_cast (show 1 ≤ k - ⌊t⌋ + 1 by omega)
        linarith [hf.2, hs.2]
    · have : l = -1 := by
        have h1 : l < 0 := by exact_mod_cast (show (l : ℝ) < 0 by linarith [e.2, hW.2])
        have h2 : -2 < l := by exact_mod_cast (show (-2 : ℝ) < l by linarith [e.2, hW.1])
        omega
      subst this
      have hw : meridianWave t = -1 / 4 := by rw [e.2]; norm_num
      have hσ : sin (2 * π * t) = 3 / 4 := by rw [meridianWave] at hw; linarith
      have hb : shortBump (meridianWave t) = 0 := by
        rw [hw, show (-1 : ℝ) / 4 = 3 / 4 + ((-1 : ℤ) : ℝ) by norm_num, shortBump_add_int,
          shortBump_three_quarters]
      have hcs : chordShift (topRadius * sin (2 * π * meridianWave t)) = -(1 / 4) :=
        hc.2 (by rw [hw, show 2 * π * (-1 / 4) = -(π / 2) by ring, sin_neg, sin_pi_div_two])
      rw [hσ, hb, hcs] at e
      have hf := fract_of_three_quarters_le_sin hσ.ge
      have hfl := Int.fract_add_floor t
      have key : ((k - ⌊t⌋ : ℤ) : ℝ) = Int.fract t + s / 12 - 1 / 4 := by
        push_cast; linarith [e.1]
      rcases lt_trichotomy (k - ⌊t⌋) 0 with a | a | a
      · have : ((k - ⌊t⌋ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k - ⌊t⌋ ≤ -1 by omega)
        linarith [hf.1, hs.1]
      · rw [a, Int.cast_zero] at key
        rcases fract_of_sin_eq_three_quarters hσ with b | b <;> linarith [hs.1, hs.2]
      · have : (1 : ℝ) ≤ ((k - ⌊t⌋ : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k - ⌊t⌋ by omega)
        linarith [hf.2, hs.2]

lemma meridianFamily_one (t : ℝ) : meridianFamily (1, t) = meridianLoop t := by
  simp only [meridianFamily, meridianLoop, meridianTurn, Prod.mk.injEq, and_true]; ring

/-- The meridian loop misses the sides, and the sheared crossing loop moves to it. -/
theorem levelMoves_meridianLoop :
    LevelMoves ∅ (fun t => alongShear ((-1 : ℤ) : ℝ) (t, meridianWave t)) meridianLoop := by
  refine LevelMove.moves ⟨meridianFamily, ?_, fun s hs => isLevelLoop_meridianFamily hs,
    fun _ _ _ h => h.elim, fun t => ?_, meridianFamily_one⟩
  · have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ => meridianWave x.2 :=
      contDiff_meridianWave.comp contDiff_snd
    exact (contDiff_snd.add (((contDiff_const.sub contDiff_fst).mul
      (contDiff_shortBump.comp hw).neg).add (contDiff_fst.mul
        (((contDiff_sin_turn.comp contDiff_snd).sub contDiff_const).add (contDiff_chordShift.comp
          (contDiff_const.mul (contDiff_sin.comp (contDiff_const.mul hw)))))))).prodMk hw
  · simp [meridianFamily, alongShear]

theorem isLevelLoop_meridianLoop : IsLevelLoop meridianLoop := by
  have h := isLevelLoop_meridianFamily (right_mem_Icc.2 zero_le_one)
  simpa only [meridianFamily_one] using h

/-! ### The turns -/

/-- The time of the highest turn. -/
def meridianPeak : ℝ := arccos (-(1 / (2 * π))) / (2 * π)

lemma neg_inv_two_pi_mem : -(1 / (2 * π)) ∈ Ioo (-1 / 2 : ℝ) 0 := by
  constructor
  · have : 1 / (2 * π) < 1 / 2 := one_div_lt_one_div_of_lt two_pos
      (by linarith [pi_gt_d2])
    linarith
  · have : 0 < 1 / (2 * π) := by positivity
    linarith

lemma cos_meridianPeak : cos (2 * π * meridianPeak) = -(1 / (2 * π)) := by
  rw [meridianPeak, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  exact cos_arccos (by linarith [neg_inv_two_pi_mem.1]) (by linarith [neg_inv_two_pi_mem.2])

lemma meridianPeak_mem : meridianPeak ∈ Ioo (1 / 4 : ℝ) (1 / 3) := by
  have h0 : meridianPeak ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (arccos_nonneg _) (by positivity), by
      rw [meridianPeak, div_le_iff₀ (by positivity)]; linarith [arccos_le_pi (-(1 / (2 * π)))]⟩
  have hc := cos_meridianPeak
  have hm : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) (1 / 2) → (cos (2 * π * meridianPeak) < cos (2 * π * x) ↔
      x < meridianPeak) := fun {x} hx => by
    rw [strictAntiOn_cos.lt_iff_gt ⟨by nlinarith [pi_pos, h0.1], by nlinarith [pi_pos, h0.2]⟩
      ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩]
    exact mul_lt_mul_iff_right₀ (by positivity)
  constructor
  · refine (hm ⟨by norm_num, by norm_num⟩).1 ?_
    rw [hc, show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
    exact neg_inv_two_pi_mem.2
  · by_contra hne
    rcases (not_lt.1 hne).eq_or_lt with e | e
    · rw [← e, show 2 * π * (1 / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at hc
      linarith [neg_inv_two_pi_mem.1]
    · have := (hm (x := 1 / 3) ⟨by norm_num, by norm_num⟩).2 e
      rw [hc, show 2 * π * (1 / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
      linarith [neg_inv_two_pi_mem.1]

lemma hasDerivAt_meridianTurn (t : ℝ) :
    HasDerivAt meridianTurn (1 + 2 * π * cos (2 * π * t)) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact (((hasDerivAt_id t).sub_const (5 / 12)).add h.sin).congr_deriv (by ring)

lemma strictMonoOn_meridianTurn : StrictMonoOn meridianTurn (Icc 0 meridianPeak) := by
  have hp := meridianPeak_mem
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_meridianTurn.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_meridianTurn t).deriv]
  have : cos (2 * π * meridianPeak) < cos (2 * π * t) :=
    strictAntiOn_cos ⟨by nlinarith [pi_pos, ht.1], by nlinarith [pi_pos, ht.2, hp.2]⟩
      ⟨by nlinarith [pi_pos, hp.1], by nlinarith [pi_pos, hp.2]⟩
      (mul_lt_mul_of_pos_left ht.2 (by positivity))
  rw [cos_meridianPeak] at this
  have h2 := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 2 * π)
  rw [mul_neg, mul_one_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)] at h2
  linarith

lemma strictAntiOn_meridianTurn :
    StrictAntiOn meridianTurn (Icc meridianPeak (1 - meridianPeak)) := by
  have hp := meridianPeak_mem
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_meridianTurn.continuous.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_meridianTurn t).deriv]
  have key : ∀ x, meridianPeak < x → x ≤ 1 / 2 → cos (2 * π * x) < -(1 / (2 * π)) :=
    fun x h₁ h₂ => cos_meridianPeak ▸ strictAntiOn_cos
      ⟨by nlinarith [pi_pos, hp.1], by nlinarith [pi_pos, hp.2]⟩
      ⟨by nlinarith [pi_pos, hp.1], by nlinarith [pi_pos]⟩
      (mul_lt_mul_of_pos_left h₁ (by positivity))
  have : cos (2 * π * t) < -(1 / (2 * π)) := by
    rcases le_or_gt t (1 / 2) with a | a
    · exact key t ht.1 a
    · have := key (1 - t) (by linarith [ht.2]) (by linarith)
      rwa [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, cos_two_pi_sub] at this
  have h2 := mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < 2 * π)
  rw [mul_neg, mul_one_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)] at h2
  linarith

lemma meridianTurn_one_sub (t : ℝ) : meridianTurn (1 - t) = 1 / 6 - meridianTurn t := by
  rw [meridianTurn, meridianTurn, show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, sin_two_pi_sub]
  ring

lemma strictMonoOn_meridianTurn_end : StrictMonoOn meridianTurn (Icc (1 - meridianPeak) 1) := by
  intro x hx y hy hxy
  have := strictMonoOn_meridianTurn (a := 1 - y) (b := 1 - x)
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  rw [meridianTurn_one_sub, meridianTurn_one_sub] at this
  linarith

lemma meridianTurn_peak_mem : meridianTurn meridianPeak ∈ Ioo (4 / 5 : ℝ) (11 / 12) := by
  have hp := meridianPeak_mem
  refine ⟨?_, ?_⟩
  · have := strictMonoOn_meridianTurn.monotoneOn (a := 1 / 4) ⟨by norm_num, hp.1.le⟩
      (right_mem_Icc.2 (by linarith [hp.1])) hp.1.le
    rw [meridianTurn, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two] at this
    linarith
  · rw [meridianTurn]
    linarith [sin_le_one (2 * π * meridianPeak), hp.2]

lemma meridianTurn_trough_mem :
    meridianTurn (1 - meridianPeak) ∈ Ioo (-3 / 4 : ℝ) (-19 / 30) := by
  rw [meridianTurn_one_sub]
  constructor <;> linarith [meridianTurn_peak_mem.1, meridianTurn_peak_mem.2]

lemma meridianTurn_values : meridianTurn 0 = -5 / 12 ∧ meridianTurn 1 = 7 / 12 ∧
    1 / 2 < meridianTurn (1 / 6) ∧ -1 / 2 < meridianTurn (5 / 6) := by
  have h3 : 8 / 5 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h3' : √3 < 9 / 5 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [meridianTurn]
  · norm_num
  · rw [mul_one, sin_two_pi]; norm_num
  · rw [show 2 * π * (1 / 6) = π / 3 by ring, sin_pi_div_three]; linarith
  · rw [show 2 * π * (5 / 6) = 2 * π - π / 3 by ring, sin_two_pi_sub, sin_pi_div_three]; linarith

lemma mem_Ioo_of_three_quarters_le_sin {t : ℝ} (h : 3 / 4 ≤ sin (2 * π * t))
    (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (1 / 12 : ℝ) (5 / 12) := by
  have hf := fract_of_three_quarters_le_sin h
  rcases ht.2.eq_or_lt with a | a
  · subst a; norm_num at hf
  · rwa [Int.fract_eq_self.2 ⟨ht.1, a⟩] at hf

lemma mem_Ioo_of_sin_le {t : ℝ} (h : sin (2 * π * t) ≤ -3 / 4) (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (7 / 12 : ℝ) (11 / 12) := by
  have hf := fract_of_sin_le_neg h
  rcases ht.2.eq_or_lt with a | a
  · subst a; norm_num at hf
  · rwa [Int.fract_eq_self.2 ⟨ht.1, a⟩] at hf

/-- After the peak the line beyond the right puncture is crossed where the sine is small. -/
lemma abs_sin_lt_of_meridianTurn_eq_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (e : meridianTurn t = 1 / 2) (hge : meridianPeak ≤ t) : |sin (2 * π * t)| < 3 / 4 := by
  have hp := meridianPeak_mem
  rw [meridianTurn] at e
  refine abs_lt.2 ⟨?_, ?_⟩ <;> by_contra hne <;> simp only [not_lt] at hne
  · linarith [(mem_Ioo_of_sin_le (t := t) (by linarith) ht).2, hne]
  · linarith [(mem_Ioo_of_three_quarters_le_sin (t := t) hne ht).1,
      (mem_Ioo_of_three_quarters_le_sin (t := t) hne ht).2, hp.1, hne]

/-- Before the trough the line beyond the right puncture is crossed where the sine is small. -/
lemma abs_sin_lt_of_meridianTurn_eq_neg_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (e : meridianTurn t = -1 / 2) (hle : t ≤ 1 - meridianPeak) : |sin (2 * π * t)| < 3 / 4 := by
  have hp := meridianPeak_mem
  refine abs_lt.2 ⟨?_, ?_⟩ <;> by_contra hne <;> simp only [not_lt] at hne
  · have hh := mem_Ioo_of_sin_le (t := t) (by linarith) ht
    rcases lt_or_ge t (2 / 3) with a | a
    · rw [meridianTurn] at e
      linarith [hh.1]
    · have := strictAntiOn_meridianTurn.antitoneOn ⟨by linarith [hp.2], by linarith⟩
        ⟨by linarith [hh.1, hp.2], hle⟩ a
      rw [e, meridianTurn, show 2 * π * (2 / 3) = π / 3 + π by ring, sin_add_pi,
        sin_pi_div_three] at this
      have h3 : 8 / 5 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
      linarith
  · rw [meridianTurn] at e
    linarith [(mem_Ioo_of_three_quarters_le_sin (t := t) hne ht).1]

lemma abs_meridianTurn_lt_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |meridianTurn t| < 1 := by
  have hp := meridianPeak_mem
  have hP := meridianTurn_peak_mem
  have hQ := meridianTurn_trough_mem
  obtain ⟨v0, v1, -, -⟩ := meridianTurn_values
  have inc := strictMonoOn_meridianTurn
  have dec := strictAntiOn_meridianTurn
  have fin := strictMonoOn_meridianTurn_end
  rw [abs_lt]
  rcases le_total t meridianPeak with a | a
  · have := inc.monotoneOn (left_mem_Icc.2 (ht.1.trans a)) ⟨ht.1, a⟩ ht.1
    have := inc.monotoneOn ⟨ht.1, a⟩ (right_mem_Icc.2 (ht.1.trans a)) a
    constructor <;> linarith [hP.2]
  rcases le_total t (1 - meridianPeak) with b | b
  · have := dec.antitoneOn (left_mem_Icc.2 (a.trans b)) ⟨a, b⟩ a
    have := dec.antitoneOn ⟨a, b⟩ (right_mem_Icc.2 (a.trans b)) b
    constructor <;> linarith [hP.2, hQ.1]
  · have := fin.monotoneOn (left_mem_Icc.2 (b.trans ht.2)) ⟨b, ht.2⟩ b
    have := fin.monotoneOn ⟨b, ht.2⟩ (right_mem_Icc.2 (b.trans ht.2)) ht.2
    constructor <;> linarith [hQ.1]

/-- The segment is passed at the first rise to one half and the last rise to minus one half. -/
lemma meridianTurn_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (hk : meridianTurn t = k + 1 / 2) (hσ : 3 / 4 < |sin (2 * π * t)|) :
    (meridianTurn t = 1 / 2 ∧ t < meridianPeak) ∨
      (meridianTurn t = -1 / 2 ∧ 1 - meridianPeak < t) := by
  obtain ⟨hl, hu⟩ := abs_lt.1 (abs_meridianTurn_lt_one ht)
  have h1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have h2 : -2 < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith)
  obtain rfl | rfl : k = 0 ∨ k = -1 := by omega
  · refine .inl ⟨by simpa using hk, ?_⟩
    by_contra hge
    linarith [abs_sin_lt_of_meridianTurn_eq_half ht (by simpa using hk) (not_lt.1 hge)]
  · have e : meridianTurn t = -1 / 2 := by rw [hk]; norm_num
    refine .inr ⟨e, ?_⟩
    by_contra hge
    linarith [abs_sin_lt_of_meridianTurn_eq_neg_half ht e (not_lt.1 hge)]

/-- The times at which the shadow crosses the radial lines through the arcs of the disc: between
them the turn stays between neighbouring halves. It passes the ray at the first, the fourth and
the seventh of them, the segment at the second and the sixth and the line beyond the right
puncture at the third, the fifth and the eighth. -/
theorem exists_meridian_cuts : ∃ a : Fin 8 → ℝ, StrictMono a ∧ (∀ i, a i ∈ Ioo (0 : ℝ) 1) ∧
    (∀ i, meridianTurn (a i) = ![0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2, 0, 1 / 2] i) ∧
    (∀ t ∈ Icc 0 (a 0), meridianTurn t ∈ Icc (-1 / 2 : ℝ) 0) ∧
    (∀ i : Fin 7, ∀ t ∈ Icc (a i.castSucc) (a i.succ), meridianTurn t ∈
      Icc (![0, 1 / 2, 0, -1 / 2, -1, -1 / 2, 0] i : ℝ)
        (![1 / 2, 1, 1 / 2, 0, -1 / 2, 0, 1 / 2] i)) ∧
    (∀ t ∈ Icc (a 7) 1, meridianTurn t ∈ Icc (1 / 2 : ℝ) 1) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, (∃ k : ℤ, meridianTurn t = k) → t = a 0 ∨ t = a 3 ∨ t = a 6) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, (∃ k : ℤ, meridianTurn t = k + 1 / 2) →
      3 / 4 < |sin (2 * π * t)| → t = a 1 ∨ t = a 5) ∧
    3 / 4 < sin (2 * π * a 1) ∧ |sin (2 * π * a 2)| < 3 / 4 ∧ |sin (2 * π * a 4)| < 3 / 4 ∧
    sin (2 * π * a 5) < -3 / 4 ∧ |sin (2 * π * a 7)| < 3 / 4 := by
  have hp := meridianPeak_mem
  obtain ⟨hp1, hp2⟩ := id hp
  obtain ⟨v0, v1, v6, -⟩ := meridianTurn_values
  obtain ⟨hP1, hP2⟩ := meridianTurn_peak_mem
  obtain ⟨hQ1, hQ2⟩ := meridianTurn_trough_mem
  have hc : ContinuousOn meridianTurn univ := contDiff_meridianTurn.continuous.continuousOn
  have inc := strictMonoOn_meridianTurn
  have dec := strictAntiOn_meridianTurn
  have fin := strictMonoOn_meridianTurn_end
  have up : ∀ {x y v : ℝ}, x ≤ y → v ∈ Ioo (meridianTurn x) (meridianTurn y) →
      ∃ t, (x < t ∧ t < y) ∧ meridianTurn t = v := fun hxy hv =>
    intermediate_value_Ioo hxy (hc.mono (subset_univ _)) hv
  have down : ∀ {x y v : ℝ}, x ≤ y → v ∈ Ioo (meridianTurn y) (meridianTurn x) →
      ∃ t, (x < t ∧ t < y) ∧ meridianTurn t = v := fun hxy hv =>
    intermediate_value_Ioo' hxy (hc.mono (subset_univ _)) hv
  obtain ⟨a0, ⟨h0, h0'⟩, e0⟩ := up (x := 0) (y := meridianPeak) (v := 0) (by linarith)
    ⟨by linarith, by linarith⟩
  obtain ⟨a1, ⟨h1, h1'⟩, e1⟩ := up (x := a0) (y := meridianPeak) (v := 1 / 2) h0'.le
    ⟨by linarith, by linarith⟩
  obtain ⟨a3, ⟨h3, h3'⟩, e3⟩ := down (x := meridianPeak) (y := 1 - meridianPeak) (v := 0)
    (by linarith) ⟨by linarith, by linarith⟩
  obtain ⟨a2, ⟨h2, h2'⟩, e2⟩ := down (x := meridianPeak) (y := a3) (v := 1 / 2) h3.le
    ⟨by linarith, by linarith⟩
  obtain ⟨a4, ⟨h4, h4'⟩, e4⟩ := down (x := a3) (y := 1 - meridianPeak) (v := -1 / 2) h3'.le
    ⟨by linarith, by linarith⟩
  obtain ⟨a6, ⟨h6, h6'⟩, e6⟩ := up (x := 1 - meridianPeak) (y := 1) (v := 0) (by linarith)
    ⟨by linarith, by linarith⟩
  obtain ⟨a5, ⟨h5, h5'⟩, e5⟩ := up (x := 1 - meridianPeak) (y := a6) (v := -1 / 2) h6.le
    ⟨by linarith, by linarith⟩
  obtain ⟨a7, ⟨h7, h7'⟩, e7⟩ := up (x := a6) (y := 1) (v := 1 / 2) h6'.le
    ⟨by linarith, by linarith⟩
  have l0 : a0 ∈ Icc (0 : ℝ) meridianPeak := ⟨h0.le, h0'.le⟩
  have l1 : a1 ∈ Icc (0 : ℝ) meridianPeak := ⟨by linarith, h1'.le⟩
  have l2 : a2 ∈ Icc meridianPeak (1 - meridianPeak) := ⟨h2.le, by linarith⟩
  have l3 : a3 ∈ Icc meridianPeak (1 - meridianPeak) := ⟨h3.le, h3'.le⟩
  have l4 : a4 ∈ Icc meridianPeak (1 - meridianPeak) := ⟨by linarith, h4'.le⟩
  have l5 : a5 ∈ Icc (1 - meridianPeak) 1 := ⟨h5.le, by linarith⟩
  have l6 : a6 ∈ Icc (1 - meridianPeak) 1 := ⟨h6.le, h6'.le⟩
  have l7 : a7 ∈ Icc (1 - meridianPeak) 1 := ⟨by linarith, h7'.le⟩
  have u1 : 3 / 4 < sin (2 * π * a1) := by
    have hlt : a1 < 1 / 6 :=
      (inc.lt_iff_lt l1 ⟨by norm_num, by linarith⟩).1 (by rw [e1]; exact v6)
    have := e1
    rw [meridianTurn] at this
    linarith
  have u5 : sin (2 * π * a5) < -3 / 4 := by
    have := e5
    rw [meridianTurn] at this
    linarith
  have u2 := abs_sin_lt_of_meridianTurn_eq_half ⟨by linarith, by linarith⟩ e2 h2.le
  have u4 := abs_sin_lt_of_meridianTurn_eq_neg_half ⟨by linarith, by linarith⟩ e4 h4'.le
  have u7 := abs_sin_lt_of_meridianTurn_eq_half ⟨by linarith, h7'.le⟩ e7 (by linarith)
  refine ⟨![a0, a1, a2, a3, a4, a5, a6, a7], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, u1, u2, u4, u5,
    u7⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exacts [h1, h1'.trans h2, h2', h4, h4'.trans h5, h5', h7]
  · intro i
    fin_cases i <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith
  · intro i
    fin_cases i <;> simp [e0, e1, e2, e3, e4, e5, e6, e7]
  · rintro t ⟨g1, g2⟩
    simp at g2
    have := inc.monotoneOn (left_mem_Icc.2 (by linarith)) ⟨g1, g2.trans h0'.le⟩ g1
    have := inc.monotoneOn ⟨g1, g2.trans h0'.le⟩ l0 g2
    exact ⟨by linarith, by linarith⟩
  · rintro i t ⟨g1, g2⟩
    fin_cases i <;> simp at g1 g2 ⊢
    · have hm : t ∈ Icc (0 : ℝ) meridianPeak := ⟨by linarith, by linarith⟩
      have := inc.monotoneOn l0 hm g1
      have := inc.monotoneOn hm l1 g2
      constructor <;> linarith
    · rcases le_total t meridianPeak with a | a
      · have hm : t ∈ Icc (0 : ℝ) meridianPeak := ⟨by linarith, a⟩
        have := inc.monotoneOn l1 hm g1
        have := inc.monotoneOn hm (right_mem_Icc.2 (by linarith)) a
        constructor <;> linarith
      · have hm : t ∈ Icc meridianPeak (1 - meridianPeak) := ⟨a, by linarith⟩
        have := dec.antitoneOn (left_mem_Icc.2 (by linarith)) hm a
        have := dec.antitoneOn hm l2 g2
        constructor <;> linarith
    · have hm : t ∈ Icc meridianPeak (1 - meridianPeak) := ⟨by linarith, by linarith⟩
      have := dec.antitoneOn l2 hm g1
      have := dec.antitoneOn hm l3 g2
      constructor <;> linarith
    · have hm : t ∈ Icc meridianPeak (1 - meridianPeak) := ⟨by linarith, by linarith⟩
      have := dec.antitoneOn l3 hm g1
      have := dec.antitoneOn hm l4 g2
      constructor <;> linarith
    · rcases le_total t (1 - meridianPeak) with a | a
      · have hm : t ∈ Icc meridianPeak (1 - meridianPeak) := ⟨by linarith, a⟩
        have := dec.antitoneOn l4 hm g1
        have := dec.antitoneOn hm (right_mem_Icc.2 (by linarith)) a
        constructor <;> linarith
      · have hm : t ∈ Icc (1 - meridianPeak) 1 := ⟨a, by linarith⟩
        have := fin.monotoneOn (left_mem_Icc.2 (by linarith)) hm a
        have := fin.monotoneOn hm l5 g2
        constructor <;> linarith
    · have hm : t ∈ Icc (1 - meridianPeak) 1 := ⟨by linarith, by linarith⟩
      have := fin.monotoneOn l5 hm g1
      have := fin.monotoneOn hm l6 g2
      constructor <;> linarith
    · have hm : t ∈ Icc (1 - meridianPeak) 1 := ⟨by linarith, by linarith⟩
      have := fin.monotoneOn l6 hm g1
      have := fin.monotoneOn hm l7 g2
      constructor <;> linarith
  · rintro t ⟨g1, g2⟩
    simp at g1
    have hm : t ∈ Icc (1 - meridianPeak) 1 := ⟨by linarith, g2⟩
    have := fin.monotoneOn l7 hm g1
    have := fin.monotoneOn hm (right_mem_Icc.2 (by linarith)) g2
    constructor <;> linarith
  · rintro t ⟨g1, g2⟩ ⟨k, hk⟩
    obtain rfl : k = 0 := by
      have hlt := abs_meridianTurn_lt_one ⟨g1, g2.le⟩
      rw [hk] at hlt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simp only [Int.cast_zero] at hk
    simp
    rcases le_total t meridianPeak with a | a
    · exact .inl (inc.injOn ⟨g1, a⟩ l0 (hk.trans e0.symm))
    rcases le_total t (1 - meridianPeak) with b | b
    · exact .inr (.inl (dec.injOn ⟨a, b⟩ l3 (hk.trans e3.symm)))
    · exact .inr (.inr (fin.injOn ⟨b, g2.le⟩ l6 (hk.trans e6.symm)))
  · rintro t ⟨g1, g2⟩ ⟨k, hk⟩ hσ
    simp
    rcases meridianTurn_segment ⟨g1, g2.le⟩ hk hσ with ⟨e, a⟩ | ⟨e, a⟩
    · exact .inl (inc.injOn ⟨g1, a.le⟩ l1 (e.trans e1.symm))
    · exact .inr (fin.injOn ⟨a.le, g2.le⟩ l5 (e.trans e5.symm))

/-- The turn is stationary at the peak and the trough alone. -/
lemma fract_eq_of_deriv_meridianTurn_eq_zero {t : ℝ} (h : deriv meridianTurn t = 0) :
    Int.fract t = meridianPeak ∨ Int.fract t = 1 - meridianPeak := by
  rw [(hasDerivAt_meridianTurn t).deriv] at h
  obtain ⟨hp1, hp2⟩ := meridianPeak_mem
  set f := Int.fract t
  have hf : cos (2 * π * f) = cos (2 * π * meridianPeak) := by
    rw [cos_meridianPeak, ← cos_turn_add_int f ⌊t⌋, Int.fract_add_floor]
    field_simp
    linarith
  have inj : ∀ x ∈ Icc (0 : ℝ) (1 / 2), cos (2 * π * x) = cos (2 * π * meridianPeak) →
      x = meridianPeak := fun x hx e => mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)
    (injOn_cos ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ e)
  rcases le_or_gt f (1 / 2) with a | a
  · exact .inl (inj f ⟨Int.fract_nonneg t, a⟩ hf)
  · refine .inr ?_
    linarith [inj (1 - f) ⟨by linarith [Int.fract_lt_one t], by linarith⟩ (by
      rw [show 2 * π * (1 - f) = 2 * π - 2 * π * f by ring, cos_two_pi_sub, hf])]

/-- At a point of a radial line of the ray the shadow moves across it. -/
theorem deriv_meridianTurn_ne_zero {t : ℝ} {k : ℤ} (h : meridianTurn t = k) :
    deriv meridianTurn t ≠ 0 := fun e => by
  have hU : meridianTurn (Int.fract t) = ((k - ⌊t⌋ : ℤ) : ℝ) := by
    have := meridianTurn_add_int (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor, h] at this
    push_cast; linarith
  rcases fract_eq_of_deriv_meridianTurn_eq_zero e with a | a <;> rw [a] at hU
  · obtain ⟨p, q⟩ := meridianTurn_peak_mem
    rw [hU] at p q
    have h1 : 0 < k - ⌊t⌋ := by exact_mod_cast (show (0 : ℝ) < ((k - ⌊t⌋ : ℤ) : ℝ) by linarith)
    have h2 : k - ⌊t⌋ < 1 := by exact_mod_cast (show ((k - ⌊t⌋ : ℤ) : ℝ) < 1 by linarith)
    omega
  · obtain ⟨p, q⟩ := meridianTurn_trough_mem
    rw [hU] at p q
    have h1 : -1 < k - ⌊t⌋ := by exact_mod_cast (show (-1 : ℝ) < ((k - ⌊t⌋ : ℤ) : ℝ) by linarith)
    have h2 : k - ⌊t⌋ < 0 := by exact_mod_cast (show ((k - ⌊t⌋ : ℤ) : ℝ) < 0 by linarith)
    omega

/-! ### The radii and the double points -/

/-- The radius on the annulus along the meridian loop. -/
def meridianRadius (t : ℝ) : ℝ := shadowRadius (meridianWave t)

lemma contDiff_meridianRadius : ContDiff ℝ ∞ meridianRadius :=
  contDiff_shadowRadius.comp contDiff_meridianWave

lemma meridianRadius_eq_iff_sin {s t : ℝ} : meridianRadius s = meridianRadius t ↔
    sin (2 * π * s) = sin (2 * π * t) ∨ sin (2 * π * s) = -sin (2 * π * t) := by
  constructor
  · intro e
    obtain ⟨k, hk | hk⟩ := exists_int_of_shadowRadius_eq e <;>
      obtain ⟨a₁, a₂⟩ := meridianWave_mem s <;> obtain ⟨b₁, b₂⟩ := meridianWave_mem t
    · have h1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      have h2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
      obtain rfl : k = 0 := by omega
      simp only [meridianWave, Int.cast_zero, add_zero] at hk
      exact .inl (by linarith)
    · have h1 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith)
      have h2 : -2 < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith)
      obtain rfl : k = -1 := by omega
      simp only [meridianWave] at hk
      push_cast at hk
      exact .inr (by linarith)
  · intro e
    rcases e with e | e
    · rw [meridianRadius, meridianRadius, meridianWave, meridianWave, e]
    · rw [meridianRadius, meridianRadius, meridianWave, meridianWave, e,
        show -1 / 2 + -sin (2 * π * t) / 3 = -(-1 / 2 + sin (2 * π * t) / 3) - 1 by ring,
        shadowRadius_periodic.sub_eq, shadowRadius_neg]

lemma sin_meridianWave_eq (t : ℝ) :
    sin (2 * π * meridianWave t) = -sin (2 * π * sin (2 * π * t) / 3) := by
  rw [meridianWave, show 2 * π * (-1 / 2 + sin (2 * π * t) / 3) =
    2 * π * sin (2 * π * t) / 3 - π by ring, sin_sub_pi]

lemma sin_meridianWave_eq_zero_iff {t : ℝ} :
    sin (2 * π * meridianWave t) = 0 ↔ sin (2 * π * t) = 0 := by
  rw [sin_meridianWave_eq, neg_eq_zero, sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [pi_pos, neg_one_le_sin (2 * π * t)])
    (by nlinarith [pi_pos, sin_le_one (2 * π * t)])]
  simp [pi_ne_zero]

/-- The radius moves where neither the sine nor the cosine vanishes. -/
lemma deriv_meridianRadius_ne_zero {t : ℝ} (hs : sin (2 * π * t) ≠ 0)
    (hc : cos (2 * π * t) ≠ 0) : deriv meridianRadius t ≠ 0 := by
  obtain ⟨ρ', hρ, hne⟩ := exists_hasDerivAt_shadowRadius (meridianWave t)
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hw : HasDerivAt meridianWave (cos (2 * π * t) * (2 * π) / 3) t :=
    (hl.sin.div_const 3).const_add _
  rw [show deriv meridianRadius t = _ from (hρ.comp t hw).deriv]
  exact mul_ne_zero (hne (sin_meridianWave_eq_zero_iff.not.2 hs))
    (div_ne_zero (mul_ne_zero hc two_pi_pos.ne') three_ne_zero)

lemma four_mul_sqrt_three_div_two_ne_int (j : ℤ) : 4 * (√3 / 2) ≠ (j : ℝ) := fun e => by
  have h3 : √3 < 7 / 4 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have h4 : 8 / 5 < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have h1 : j < 4 := by exact_mod_cast (show (j : ℝ) < 4 by linarith)
  have h2 : 3 < j := by exact_mod_cast (show (3 : ℝ) < j by linarith)
  omega

/-- A double point of the shadow is transversal and lies on none of the radial lines through the
arcs of the disc. -/
theorem meridian_double {s t : ℝ} (hh : meridianRadius s = meridianRadius t) {j : ℤ}
    (hj : meridianTurn s = meridianTurn t + j) :
    (∃ m : ℤ, t = s + m) ∨
      (deriv meridianTurn s * deriv meridianRadius t -
          deriv meridianTurn t * deriv meridianRadius s ≠ 0 ∧
        ∀ i : ℤ, 2 * meridianTurn s ≠ i) := by
  have same : sin (2 * π * s) = sin (2 * π * t) → ∃ m : ℤ, t = s + m := fun e => ⟨-j, by
    simp only [meridianTurn, e] at hj; push_cast; linarith⟩
  rcases meridianRadius_eq_iff_sin.1 hh with e | e
  · exact .inl (same e)
  by_cases hσ : sin (2 * π * s) = 0
  · exact .inl (same (by linarith))
  refine .inr ?_
  have hc : cos (2 * π * s) ≠ 0 := fun hc => by
    have h1 : sin (2 * π * s) = 1 ∨ sin (2 * π * s) = -1 := by
      have := sin_sq_add_cos_sq (2 * π * s)
      rw [hc] at this
      exact sq_eq_one_iff.1 (by linarith)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, t = s + m := by
      simp only [meridianTurn] at hj
      rcases h1 with a | a
      · exact ⟨2 - j, by push_cast; linarith⟩
      · exact ⟨-2 - j, by push_cast; linarith⟩
    rw [hm, sin_turn_add_int] at e
    exact hσ (by linarith)
  have hY := deriv_meridianRadius_ne_zero hσ hc
  have e' : sin (2 * π * t) = sin (-(2 * π * s)) := by rw [sin_neg]; linarith
  obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 e'
  · -- the loop reflected
    have ht : t = -s + ((-k : ℤ) : ℝ) := by push_cast; field_simp at hk ⊢; nlinarith [pi_pos, hk]
    have hU : meridianTurn t = -meridianTurn s - 5 / 6 + ((-k : ℤ) : ℝ) := by
      rw [ht, meridianTurn_add_int, meridianTurn, meridianTurn, mul_neg, sin_neg]; ring
    have hdU : deriv meridianTurn t = deriv meridianTurn s := by
      rw [(hasDerivAt_meridianTurn t).deriv, (hasDerivAt_meridianTurn s).deriv, ht,
        cos_turn_add_int, mul_neg, cos_neg]
    have hdY : deriv meridianRadius t = -deriv meridianRadius s := by
      have hev : meridianRadius = fun x => meridianRadius (-x + ((-k : ℤ) : ℝ)) :=
        funext fun x => meridianRadius_eq_iff_sin.2 (.inr (by
          rw [sin_turn_add_int, mul_neg, sin_neg, neg_neg]))
      have h := ((contDiff_meridianRadius.differentiable (by simp)) t).hasDerivAt
      have h' : HasDerivAt (fun x => meridianRadius (-x + ((-k : ℤ) : ℝ)))
          (deriv meridianRadius t * -1) s :=
        h.comp_of_eq s (((hasDerivAt_id s).fun_neg).add_const _) ht
      rw [← hev] at h'
      rw [h'.deriv]
      ring
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hdU, hdY]
      have hU0 : deriv meridianTurn s ≠ 0 := fun hz => by
        have hUf : 2 * meridianTurn (Int.fract s) + 5 / 6 =
            ((j - k - 2 * ⌊s⌋ : ℤ) : ℝ) := by
          have := meridianTurn_add_int (Int.fract s) ⌊s⌋
          rw [Int.fract_add_floor] at this
          push_cast at hU ⊢
          linarith
        rcases fract_eq_of_deriv_meridianTurn_eq_zero hz with a | a <;> rw [a] at hUf
        · obtain ⟨p, q⟩ := meridianTurn_peak_mem
          have h1 : 2 < j - k - 2 * ⌊s⌋ := by exact_mod_cast
            (show (2 : ℝ) < ((j - k - 2 * ⌊s⌋ : ℤ) : ℝ) by linarith)
          have h2 : j - k - 2 * ⌊s⌋ < 3 := by exact_mod_cast
            (show ((j - k - 2 * ⌊s⌋ : ℤ) : ℝ) < 3 by linarith)
          omega
        · obtain ⟨p, q⟩ := meridianTurn_trough_mem
          have h1 : -1 < j - k - 2 * ⌊s⌋ := by exact_mod_cast
            (show (-1 : ℝ) < ((j - k - 2 * ⌊s⌋ : ℤ) : ℝ) by linarith)
          have h2 : j - k - 2 * ⌊s⌋ < 0 := by exact_mod_cast
            (show ((j - k - 2 * ⌊s⌋ : ℤ) : ℝ) < 0 by linarith)
          omega
      intro hz
      exact mul_ne_zero hU0 hY (by linarith)
    · have h6 : ((6 * (i - j + k) : ℤ) : ℝ) = ((-5 : ℤ) : ℝ) := by push_cast at hU ⊢; linarith
      have := Int.cast_injective (α := ℝ) h6
      omega
  · -- the loop half a period later
    have ht : t = s + 1 / 2 + (k : ℝ) := by field_simp at hk ⊢; nlinarith [pi_pos, hk]
    have hneg : sin (2 * π * (s + 1 / 2)) = -sin (2 * π * s) := by
      rw [show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, sin_add_pi]
    have hU : meridianTurn t = meridianTurn s + 1 / 2 - 2 * sin (2 * π * s) + (k : ℝ) := by
      rw [ht, meridianTurn_add_int, meridianTurn, meridianTurn, hneg]; ring
    have hdU : deriv meridianTurn t - deriv meridianTurn s = -(4 * π * cos (2 * π * s)) := by
      rw [(hasDerivAt_meridianTurn t).deriv, (hasDerivAt_meridianTurn s).deriv, ht,
        cos_turn_add_int, show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, cos_add_pi]
      ring
    have hdY : deriv meridianRadius t = deriv meridianRadius s := by
      have hev : meridianRadius = fun x => meridianRadius (x + (1 / 2 + (k : ℝ))) :=
        funext fun x => meridianRadius_eq_iff_sin.2 (.inr (by
          rw [← add_assoc, sin_turn_add_int,
            show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring, sin_add_pi, neg_neg]))
      conv_rhs => rw [hev]
      rw [deriv_comp_add_const, ← add_assoc, ← ht]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hdY, ← sub_mul, show deriv meridianTurn s - deriv meridianTurn t =
        4 * π * cos (2 * π * s) by linarith]
      exact mul_ne_zero (mul_ne_zero (by positivity) hc) hY
    · have hs : s = 1 / 6 + ((i - j - k : ℤ) : ℝ) / 2 := by
        simp only [meridianTurn] at hi hU hj
        push_cast; linarith
      have h4 : 4 * sin (2 * π * s) = ((2 * k + 1 + 2 * j : ℤ) : ℝ) := by push_cast; linarith
      obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (i - j - k)
      · rw [hs, hm, show (1 / 6 : ℝ) + ((2 * m : ℤ) : ℝ) / 2 = 1 / 6 + m by push_cast; ring,
          sin_turn_add_int, show 2 * π * (1 / 6) = π / 3 by ring, sin_pi_div_three] at h4
        exact four_mul_sqrt_three_div_two_ne_int _ h4
      · rw [hs, hm, show (1 / 6 : ℝ) + ((2 * m + 1 : ℤ) : ℝ) / 2 = 2 / 3 + m by push_cast; ring,
          sin_turn_add_int, show 2 * π * (2 / 3) = π / 3 + π by ring, sin_add_pi,
          sin_pi_div_three] at h4
        exact four_mul_sqrt_three_div_two_ne_int (-(2 * k + 1 + 2 * j))
          (by push_cast at h4 ⊢; linarith)

end Canon.PretzelTwoThree

end
