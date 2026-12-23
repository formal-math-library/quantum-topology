/-
The outer band and the bending band move to round bands; the loop is a loop band.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Pieces

/-!
# The smoothings of a turned resolution

The outer band moves to the round band of the side `1`: first its radius moves to `innerRadius`
while its angle stays, then its angle moves.  The bending band of the side `e` has the radius
`innerRadius` already and moves to the round band of the side `-e`.  The loop is described by an
even radius and an odd angle which are monotone where they are needed.

## Main statements

* `Skein.RogerYang.Quantum.outerBand_to_roundBand`, `bandsIsotopic_bendBand`.
* `Skein.RogerYang.Quantum.IsHump.isArch`, `isHump_loop`.
-/

open scoped ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge

/-! ### Odd angles -/

/-- A band with the radius `innerRadius` and an odd angle smaller than a half turn, measured
from a half-axis, which moves in the middle is an inner band. -/
theorem isInnerBand_oddAngle {H Φ : ℝ → ℝ} {c : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hodd : ∀ x, Φ (-x) = -Φ x) (hne : ∀ x, x ≠ 0 → Φ x ≠ 0 ∧ |Φ x| < π) (hzero : deriv Φ 0 ≠ 0)
    (hH : ContDiff ℝ ∞ H) (hH2 : ∀ x, |H x| ≤ 2)
    (hleft : ∀ x, x ≤ -1 → H x = 1 ∧ cos (c + Φ x) = -1 ∧ sin (c + Φ x) = 0)
    (hright : ∀ x, 1 ≤ x → H x = -1 ∧ cos (c + Φ x) = 1 ∧ sin (c + Φ x) = 0) :
    IsInnerBand standardBall fun p : ℝ × ℝ =>
      polarAt (innerRadius p.1) (c + Φ p.1) (H p.1 + p.2 / 4) := by
  refine isInnerBand_innerRadius (contDiff_const.add (hΦ.comp contDiff_fst)) hH hH2
    (fun x _ hx => hleft x hx) (fun x _ hx => hright x hx) ?_ fun s _ => ?_
  · intro x _ _ hx _ _ _ k e
    obtain ⟨h0, h1⟩ := hne x hx
    simp only [hodd] at e
    obtain ⟨b1, b2⟩ := abs_lt.1 h1
    have e' : Φ x = -(k * π) := by linarith
    have hk : k = 0 := by
      have k1 : -1 < (k : ℝ) := by nlinarith [pi_pos]
      have k2 : (k : ℝ) < 1 := by nlinarith [pi_pos]
      have k1' : -1 < k := by exact_mod_cast k1
      have k2' : k < 1 := by exact_mod_cast k2
      omega
    exact h0 (by simp [e', hk])
  · have hd := ((hΦ.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt
      (f := Prod.fst) ((0 : ℝ), s)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((0 : ℝ), s)))).const_add c
    simp only [Function.comp_def] at hd ⊢
    rw [hd.fderiv]
    simpa using hzero

/-! ### The outer band -/

theorem contDiff_outerRadius : ContDiff ℝ ∞ outerRadius :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothAbs.comp contDiff_outerTime))

theorem outerRadius_of_le {x : ℝ} (hx : 17 / 32 ≤ |x|) : outerRadius x = |x| := by
  have hc := crossScale_pos
  have key : ∀ y : ℝ, 17 / 32 ≤ y → outerRadius y = y := fun y hy => by
    have h : 3 / 2 ≤ |outerTime y| := by
      rw [outerTime_of_ge hy, abs_div, abs_of_pos hc]
      exact div_crossScale_ge (le_abs.2 (Or.inr (by linarith)))
    rw [outerRadius, smoothAbs_eq_abs_of_le h, outerTime_of_ge hy, abs_div, abs_of_pos hc,
      mul_div_cancel₀ _ hc.ne', abs_of_nonpos (by linarith)]
    ring
  rcases le_abs.1 hx with h | h
  · rw [key x h, abs_of_nonneg (by linarith)]
  · rw [abs_of_nonpos (by linarith), ← key (-x) h, outerRadius, outerRadius, outerTime_neg,
      smoothAbs_neg]

theorem outerRadius_neg (x : ℝ) : outerRadius (-x) = outerRadius x := by
  rw [outerRadius, outerRadius, outerTime_neg, smoothAbs_neg]

theorem le_outerRadius (x : ℝ) : 1 / 2 + crossScale ≤ outerRadius x := by
  rw [outerRadius]
  have := one_le_smoothAbs (outerTime x)
  nlinarith [crossScale_pos]

theorem abs_outerTime_le {x : ℝ} (hx : |x| ≤ 17 / 32) : |outerTime x| ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have a1 := strictAnti_outerTime.antitone h2
  have a2 := strictAnti_outerTime.antitone h1
  have e : outerTime (17 / 32) = -2 := by
    rw [outerTime_of_ge le_rfl, crossScale]
    norm_num
  rw [outerTime_neg, e] at a2
  rw [e] at a1
  exact abs_le.2 ⟨a1, by linarith⟩

theorem outerRadius_le_three {x : ℝ} (hx : |x| ≤ 3) : outerRadius x ≤ 3 := by
  rcases le_or_gt (17 / 32) |x| with h | h
  · rwa [outerRadius_of_le h]
  · have := smoothAbs_le_three (le_trans (abs_outerTime_le h.le) (by norm_num))
    rw [outerRadius, crossScale]
    linarith

/-- The angle of the outer band, measured from the second axis. -/
theorem turnAngle_outerTime_mem {x : ℝ} (hx : 0 < x) :
    turnAngle (outerTime x) < 0 ∧ -(π / 2) ≤ turnAngle (outerTime x) := by
  have hT := strictAnti_outerTime hx
  rw [outerTime_zero] at hT
  have := turnAngle_pos (neg_pos.2 hT)
  rw [turnAngle_neg] at this
  exact ⟨by linarith, (abs_le.1 (abs_turnAngle_le _)).1⟩

theorem hasDerivAt_outerAngle (x : ℝ) :
    HasDerivAt (fun y => turnAngle (outerTime y))
      (deriv turnAngle (outerTime x) * deriv outerTime x) x :=
  (contDiff_turnAngle.differentiable (by simp) _).hasDerivAt.comp x
    (contDiff_outerTime.differentiable (by simp) x).hasDerivAt

theorem deriv_outerAngle_neg {x : ℝ} (hx : |x| < 9 / 16) :
    deriv (fun y => turnAngle (outerTime y)) x < 0 := by
  rw [(hasDerivAt_outerAngle x).deriv]
  refine mul_neg_of_pos_of_neg (deriv_turnAngle_pos ?_) (deriv_outerTime_neg x)
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have e : outerTime (9 / 16) = -4 := by
    rw [outerTime_of_ge (by norm_num), crossScale]
    norm_num
  have a1 := strictAnti_outerTime h2
  have a2 := strictAnti_outerTime h1
  rw [outerTime_neg, e] at a2
  rw [e] at a1
  exact abs_lt.2 ⟨a1, by linarith⟩

theorem outer_out {x : ℝ} (hx : 1 ≤ x) : turnHeight (outerTime x) = -1 ∧
    turnAngle (outerTime x) = -(π / 2) := by
  have hc := crossScale_pos
  have e := outerTime_of_ge (x := x) (by linarith)
  have h : outerTime x ≤ -(3 / 2) := by
    rw [e, div_le_iff₀ hc, crossScale]
    linarith
  refine ⟨turnHeight_of_le h, ?_⟩
  rw [turnAngle_of_abs_ge (le_abs.2 (Or.inr (by linarith))), e, mul_div_cancel₀ _ hc.ne',
    crossAngle_of_le (by linarith)]

theorem isArch_outer {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x)
    (heven : ∀ x, ρ (-x) = ρ x) (hout : ∀ x, 17 / 32 ≤ x → ρ x = x) :
    IsArch 4 (-1) ρ fun x => turnAngle (outerTime x) := by
  refine ⟨hρ, contDiff_turnAngle.comp contDiff_outerTime, by simp, hpos, heven, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
  · simp only [outerTime_neg, turnAngle_neg]
  · rcases hx.1.eq_or_lt with h | h
    · simp [← h, outerTime_zero, turnAngle_zero, pi_pos.le]
    · obtain ⟨h1, h2⟩ := turnAngle_outerTime_mem h
      constructor <;> linarith [pi_pos]
  · obtain ⟨h1, h2⟩ := turnAngle_outerTime_mem hx.1
    constructor <;> linarith [pi_pos]
  · have hanti : StrictAntiOn (fun x => turnAngle (outerTime x)) (Icc 0 (9 / 16)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (contDiff_turnAngle.comp contDiff_outerTime).continuous.continuousOn fun x hx => by
          rw [interior_Icc] at hx
          exact deriv_outerAngle_neg (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)
    have hm : Antitone fun x => turnAngle (outerTime x) :=
      (monotone_of_deriv_nonneg (contDiff_turnAngle.differentiable (by simp))
        deriv_turnAngle_nonneg).comp_antitone strictAnti_outerTime.antitone
    have key := injOn_prod_of_strictMonoOn (f := fun x => -turnAngle (outerTime x)) (g := ρ)
      (b := 4) (p := 9 / 16) (by constructor <;> norm_num)
      ⟨fun a ha b hb hab => neg_lt_neg (hanti ha hb hab), fun a ha b hb e => by
        rw [hout a (by linarith [ha.1]), hout b (by linarith [hb.1])] at e
        exact e, fun a ha => neg_le_neg (hm ha.1)⟩
    exact fun a ha b hb e => key ha hb (Prod.ext (congrArg Neg.neg (congrArg Prod.snd e))
      (congrArg Prod.fst e))
  · rcases lt_or_ge x (9 / 16) with h | h
    · exact Or.inr (deriv_outerAngle_neg (abs_lt.2 ⟨by linarith [hx.1], h⟩)).ne
    · refine Or.inl ?_
      have hev : ρ =ᶠ[𝓝 x] id := by
        filter_upwards [eventually_gt_nhds (show (17 : ℝ) / 32 < x by linarith)] with y hy
        exact hout y hy.le
      simp [hev.deriv_eq]

/-- **The outer band moves to the round band of the side `1`.** -/
theorem outerBand_to_roundBand :
    ∃ W, BandsIsotopic outerBand W ∧ BandsIsotopic W (roundBand 1) := by
  set Φ : ℝ → ℝ := fun x => turnAngle (outerTime x) with hΦ
  set H : ℝ → ℝ := fun x => turnHeight (outerTime x) with hH
  have hΦd : ContDiff ℝ ∞ Φ := contDiff_turnAngle.comp contDiff_outerTime
  have hHd : ContDiff ℝ ∞ H := contDiff_turnHeight.comp contDiff_outerTime
  have hout : ∀ x, 1 ≤ |x| → (x ≤ -1 ∧ H x = 1 ∧ Φ x = π / 2) ∨
      (1 ≤ x ∧ H x = -1 ∧ Φ x = -(π / 2)) := fun x hx => by
    rcases le_abs.1 hx with h | h
    · exact Or.inr ⟨h, outer_out h⟩
    · obtain ⟨a, b⟩ := outer_out h
      rw [outerTime_neg, turnHeight_neg] at a
      rw [outerTime_neg, turnAngle_neg] at b
      exact Or.inl ⟨by linarith, by simp only [hH]; linarith, by simp only [hΦ]; linarith⟩
  have hl : ∀ x, x ≤ -1 → H x = 1 ∧ Φ x = π / 2 := fun x hx => by
    rcases hout x (le_abs.2 (Or.inr (by linarith))) with h | h
    · exact h.2
    · linarith [h.1]
  have hr : ∀ x, 1 ≤ x → H x = -1 ∧ Φ x = -(π / 2) := fun x hx => by
    rcases hout x (le_abs.2 (Or.inl hx)) with h | h
    · linarith [h.1]
    · exact h.2
  refine ⟨fun p => polarAt (innerRadius p.1) (π / 2 + Φ p.1) (H p.1 + p.2 / 4),
    ⟨fun u p => polarAt ((1 - familyTime u) * outerRadius p.1 + familyTime u * innerRadius p.1)
      (π / 2 + Φ p.1) (H p.1 + p.2 / 4), ?_, fun u => ?_, ?_, ?_⟩,
    ⟨fun u p => polarAt (innerRadius p.1)
      (π / 2 + ((1 - familyTime u) * Φ p.1 + familyTime u * -(π / 2 * middleStep p.1)))
      ((1 - familyTime u) * H p.1 + familyTime u * -middleStep p.1 + p.2 / 4),
      ?_, fun u => ?_, ?_, ?_⟩⟩
  · have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hl := contDiff_familyTime.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    exact contDiff_polarAt (((contDiff_const.sub hl).mul (contDiff_outerRadius.comp hx)).add
      (hl.mul (contDiff_innerRadius.comp hx))) (contDiff_const.add (hΦd.comp hx))
      ((hHd.comp hx).add ((contDiff_snd.comp contDiff_snd).div_const 4))
  · obtain ⟨l0, l1⟩ := familyTime_mem u
    have e : ∀ x : ℝ, 17 / 32 ≤ |x| →
        (1 - familyTime u) * outerRadius x + familyTime u * innerRadius x = |x| := fun x hx => by
      rw [outerRadius_of_le hx, innerRadius_of_le (le_trans (by norm_num) hx)]
      ring
    refine (isArch_outer
      (ρ := fun x => (1 - familyTime u) * outerRadius x + familyTime u * innerRadius x)
      ((contDiff_const.mul contDiff_outerRadius).add (contDiff_const.mul contDiff_innerRadius))
      (fun x => ?_) (fun x => ?_) fun x hx => ?_).isInnerBand (by norm_num) hHd
      (fun x => (abs_turnHeight_le _).trans one_le_two)
      (fun x hx => e x (le_trans (by norm_num) hx)) (fun x hx => ?_)
      (fun x hx => ⟨(hl x hx).1, ?_⟩) fun x hx => ⟨(hr x hx).1, ?_⟩
    · have := innerRadius_pos x
      have := le_outerRadius x
      have := crossScale_pos
      rcases l1.eq_or_lt with h | h
      · rw [h]
        linarith
      · nlinarith
    · simp only [outerRadius_neg, innerRadius_neg]
    · have h' := e x (le_abs.2 (Or.inl hx))
      rwa [abs_of_nonneg (by linarith)] at h'
    · have := outerRadius_le_three hx
      have := innerRadius_le (r := 3) (by norm_num) hx
      nlinarith
    · rw [show turnAngle (outerTime x) = π / 2 from (hl x hx).2,
        show π / 2 + π / 2 = π by ring]
      simp
    · rw [show turnAngle (outerTime x) = -(π / 2) from (hr x hx).2,
        show π / 2 + -(π / 2) = 0 by ring]
      simp
  · funext p
    simp [hΦ, hH, outerBand]
  · funext p
    simp
  · have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hl := contDiff_familyTime.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    exact contDiff_polarAt (contDiff_innerRadius.comp hx)
      (contDiff_const.add (((contDiff_const.sub hl).mul (hΦd.comp hx)).add
        (hl.mul (contDiff_const.mul (contDiff_middleStep.comp hx)).neg)))
      ((((contDiff_const.sub hl).mul (hHd.comp hx)).add
        (hl.mul (contDiff_middleStep.comp hx).neg)).add
          ((contDiff_snd.comp contDiff_snd).div_const 4))
  · obtain ⟨l0, l1⟩ := familyTime_mem u
    have hodd : ∀ x, Φ (-x) = -Φ x := fun x => by simp [hΦ, outerTime_neg, turnAngle_neg]
    have hneg : ∀ x, 0 < x → (1 - familyTime u) * Φ x + familyTime u * -(π / 2 * middleStep x) < 0 ∧
        -(π / 2) ≤ (1 - familyTime u) * Φ x + familyTime u * -(π / 2 * middleStep x) := by
      intro x hx
      obtain ⟨a, b⟩ := turnAngle_outerTime_mem hx
      have := middleStep_pos hx
      have := (middleStep_mem x).2
      simp only [hΦ]
      constructor
      · rcases l0.eq_or_lt with h | h
        · rw [← h]
          linarith
        · nlinarith [pi_pos, mul_pos pi_pos (middleStep_pos hx)]
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - familyTime u by linarith)
          (show 0 ≤ turnAngle (outerTime x) + π / 2 by linarith),
          mul_nonneg l0 (show 0 ≤ π / 2 - π / 2 * middleStep x by nlinarith [pi_pos])]
    refine isInnerBand_oddAngle
      (Φ := fun x => (1 - familyTime u) * Φ x + familyTime u * -(π / 2 * middleStep x))
      (H := fun x => (1 - familyTime u) * H x + familyTime u * -middleStep x)
      ((contDiff_const.mul hΦd).add (contDiff_const.mul (contDiff_const.mul
        contDiff_middleStep).neg)) (fun x => by simp only [hodd, middleStep_neg]; ring)
      (fun x hx => ?_) ?_ ((contDiff_const.mul hHd).add (contDiff_const.mul
        contDiff_middleStep.neg)) (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
    · rcases lt_or_gt_of_ne hx with h | h
      · obtain ⟨a, b⟩ := hneg (-x) (neg_pos.2 h)
        rw [hodd, middleStep_neg] at a b
        refine ⟨by intro e'; linarith, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [pi_pos]
      · obtain ⟨a, b⟩ := hneg x h
        refine ⟨a.ne, abs_lt.2 ⟨?_, ?_⟩⟩ <;> linarith [pi_pos]
    · have d1 : HasDerivAt Φ (deriv Φ 0) 0 := (hΦd.differentiable (by simp) 0).hasDerivAt
      have d := (d1.const_mul (1 - familyTime u)).add
        ((((contDiff_middleStep.differentiable (by simp)) 0).hasDerivAt.const_mul
          (π / 2)).neg.const_mul (familyTime u))
      rw [show deriv (fun x => (1 - familyTime u) * Φ x +
        familyTime u * -(π / 2 * middleStep x)) 0 = _ from d.deriv]
      have a : deriv Φ 0 < 0 := deriv_outerAngle_neg (by norm_num)
      have b := mul_pos pi_pos (deriv_middleStep_pos (x := 0) (by norm_num))
      refine ne_of_lt ?_
      rcases l0.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith
    · obtain ⟨a, b⟩ := middleStep_mem x
      obtain ⟨a', b'⟩ := abs_le.1 (abs_turnHeight_le (outerTime x))
      simp only [hH]
      rw [abs_le]
      constructor <;> nlinarith
    · simp only [(hl x hx).1, (hl x hx).2, middleStep_of_le (show x ≤ -(1 / 8) by linarith)]
      refine ⟨by ring, ?_⟩
      rw [show π / 2 + ((1 - familyTime u) * (π / 2) + familyTime u * -(π / 2 * -1)) = π by ring]
      simp
    · simp only [(hr x hx).1, (hr x hx).2, middleStep_of_ge (show (1 : ℝ) / 8 ≤ x by linarith)]
      refine ⟨by ring, ?_⟩
      rw [show π / 2 + ((1 - familyTime u) * -(π / 2) + familyTime u * -(π / 2 * 1)) = 0 by ring]
      simp
  · funext p
    simp
  · funext p
    simp [roundBand, resAngle]
    ring_nf

/-! ### The bending band -/

/-- The lengthwise variable of the turning ribbon along the bending band. -/
def bendTime (x : ℝ) : ℝ :=
  (1 / 2 - innerRadius x) / crossScale

/-- The angle of the bending band, measured from the angle `-(e * (π / 2))`. -/
def bendTurn (e x : ℝ) : ℝ :=
  middleStep x * (e * (π / 2) + (π / 2 - bendAngle (bendTime x)))

/-- The height of the middle line of the bending band. -/
def bendHeight (x : ℝ) : ℝ :=
  middleStep x * turnHeight (bendTime x)

/-- The band of the second smoothing. -/
def bendBand (e : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarAt (innerRadius p.1) (-(e * (π / 2)) + bendTurn e p.1) (bendHeight p.1 + p.2 / 4)

theorem contDiff_bendTime : ContDiff ℝ ∞ bendTime :=
  (contDiff_const.sub contDiff_innerRadius).div_const _

theorem bendTime_neg (x : ℝ) : bendTime (-x) = bendTime x := by
  rw [bendTime, bendTime, innerRadius_neg]

theorem contDiff_bendTurn (e : ℝ) : ContDiff ℝ ∞ (bendTurn e) :=
  contDiff_middleStep.mul (contDiff_const.add
    (contDiff_const.sub (contDiff_bendAngle.comp contDiff_bendTime)))

theorem contDiff_bendHeight : ContDiff ℝ ∞ bendHeight :=
  contDiff_middleStep.mul (contDiff_turnHeight.comp contDiff_bendTime)

/-- **The bending band moves to the round band of the opposite side.** -/
theorem bandsIsotopic_bendBand {e : ℝ} (he : |e| = 1) :
    BandsIsotopic (bendBand e) (roundBand (-e)) := by
  refine ⟨fun u p => polarAt (innerRadius p.1)
      (-(e * (π / 2)) + ((1 - familyTime u) * bendTurn e p.1 +
        familyTime u * (e * (π / 2 * middleStep p.1))))
      ((1 - familyTime u) * bendHeight p.1 + familyTime u * -middleStep p.1 + p.2 / 4),
    ?_, fun u => ?_, ?_, ?_⟩
  · have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    have hl := contDiff_familyTime.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
    exact contDiff_polarAt (contDiff_innerRadius.comp hx)
      (contDiff_const.add (((contDiff_const.sub hl).mul ((contDiff_bendTurn e).comp hx)).add
        (hl.mul (contDiff_const.mul (contDiff_const.mul (contDiff_middleStep.comp hx))))))
      ((((contDiff_const.sub hl).mul (contDiff_bendHeight.comp hx)).add
        (hl.mul (contDiff_middleStep.comp hx).neg)).add
          ((contDiff_snd.comp contDiff_snd).div_const 4))
  · obtain ⟨l0, l1⟩ := familyTime_mem u
    set G : ℝ → ℝ := fun x => e * (π / 2) + (1 - familyTime u) * (π / 2 - bendAngle (bendTime x))
    have hG : ∀ x, (1 - familyTime u) * bendTurn e x + familyTime u * (e * (π / 2 * middleStep x)) =
        middleStep x * G x := fun x => by
      simp only [bendTurn, G]
      ring
    have hGb : ∀ x, G x ≠ 0 ∧ |G x| < π := fun x => by
      obtain ⟨a, b⟩ := bendAngle_mem (bendTime x)
      have c1 : |(1 - familyTime u) * (π / 2 - bendAngle (bendTime x))| < π / 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - familyTime u)]
        have : |π / 2 - bendAngle (bendTime x)| < π / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (π / 2 - bendAngle (bendTime x))]
      obtain ⟨c2, c3⟩ := abs_lt.1 c1
      simp only [G]
      rcases abs_eq_one_iff he with rfl | rfl
      · refine ⟨ne_of_gt (by linarith), abs_lt.2 ⟨by linarith [pi_pos], by linarith⟩⟩
      · refine ⟨ne_of_lt (by linarith), abs_lt.2 ⟨by linarith, by linarith [pi_pos]⟩⟩
    have hend : ∀ x, 1 ≤ |x| → turnHeight (bendTime x) = -1 ∧ bendAngle (bendTime x) = π / 2 := by
      intro x hx
      have hr : innerRadius x = |x| := innerRadius_of_le (le_trans (by norm_num) hx)
      have hle : bendTime x ≤ -(3 / 2) := by
        rw [bendTime, hr, div_le_iff₀ crossScale_pos, crossScale]
        linarith
      refine ⟨turnHeight_of_le hle, ?_⟩
      rw [bendAngle_of_abs_ge (le_abs.2 (Or.inr (by linarith))), abs_of_nonpos (by linarith),
        bendTime, hr, mul_neg, mul_div_cancel₀ _ crossScale_pos.ne', crossAngle_of_ge (by linarith)]
    simp only [hG]
    refine isInnerBand_oddAngle (Φ := fun x => middleStep x * G x)
      (H := fun x => (1 - familyTime u) * bendHeight x + familyTime u * -middleStep x)
      (contDiff_middleStep.mul (contDiff_const.add (contDiff_const.mul
        (contDiff_const.sub (contDiff_bendAngle.comp contDiff_bendTime)))))
      (fun x => by simp only [G, bendTime_neg, middleStep_neg, neg_mul])
      (fun x hx => ⟨mul_ne_zero (mt middleStep_eq_zero_iff.1 hx) (hGb x).1, ?_⟩) ?_
      ((contDiff_const.mul contDiff_bendHeight).add (contDiff_const.mul contDiff_middleStep.neg))
      (fun x => ?_) (fun x hx => ?_) fun x hx => ?_
    · rw [abs_mul]
      have := abs_le.2 (middleStep_mem x)
      nlinarith [(hGb x).2, abs_nonneg (G x), abs_nonneg (middleStep x)]
    · have hGd : DifferentiableAt ℝ G 0 := (contDiff_const.add (contDiff_const.mul
        (contDiff_const.sub (contDiff_bendAngle.comp contDiff_bendTime)))).differentiable
          (n := ∞) (by simp) 0
      have d := ((contDiff_middleStep.differentiable (by simp)) 0).hasDerivAt.mul hGd.hasDerivAt
      rw [show deriv (fun x => middleStep x * G x) 0 = _ from d.deriv, middleStep_zero, zero_mul,
        add_zero]
      exact mul_ne_zero (deriv_middleStep_pos (by norm_num)).ne' (hGb 0).1
    · obtain ⟨a, b⟩ := middleStep_mem x
      obtain ⟨a', b'⟩ := abs_le.1 (abs_turnHeight_le (bendTime x))
      have : |bendHeight x| ≤ 1 := by
        rw [bendHeight, abs_mul]
        exact mul_le_one₀ (abs_le.2 ⟨a, b⟩) (abs_nonneg _) (abs_le.2 ⟨a', b'⟩)
      obtain ⟨c, d⟩ := abs_le.1 this
      rw [abs_le]
      constructor <;> nlinarith
    · obtain ⟨a, b⟩ := hend x (le_abs.2 (Or.inr (by linarith)))
      simp only [bendHeight, G, a, b, middleStep_of_le (show x ≤ -(1 / 8) by linarith)]
      refine ⟨by ring, ?_⟩
      rw [show -(e * (π / 2)) + -1 * (e * (π / 2) + (1 - familyTime u) * (π / 2 - π / 2)) =
        -(e * π) by ring]
      rcases abs_eq_one_iff he with rfl | rfl <;> simp
    · obtain ⟨a, b⟩ := hend x (le_abs.2 (Or.inl hx))
      simp only [bendHeight, G, a, b, middleStep_of_ge (show (1 : ℝ) / 8 ≤ x by linarith)]
      refine ⟨by ring, ?_⟩
      rw [show -(e * (π / 2)) + 1 * (e * (π / 2) + (1 - familyTime u) * (π / 2 - π / 2)) = 0
        by ring]
      simp
  · funext p
    simp [bendBand]
  · funext p
    simp [roundBand, resAngle]
    ring_nf

/-! ### The loop -/

theorem contDiff_loopMiddle (e : ℝ) : ContDiff ℝ ∞ (loopMiddle e) :=
  (contDiff_const.mul (contDiff_const.mul contDiff_middleStep)).neg.add
    (contDiff_spiralTurn.sub contDiff_const)

theorem loopMiddle_neg (e w : ℝ) : loopMiddle e (-w) = -loopMiddle e w := by
  rw [loopMiddle, loopMiddle, middleStep_neg, spiralTurn, spiralTurn, neg_neg]
  ring

theorem contDiff_loopSide :
    ContDiff ℝ ∞ (fun v => 1 / 2 - crossScale * smoothAbs (v / crossScale)) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_smoothAbs.comp (contDiff_id.div_const _)))

theorem contDiff_loopRadius : ContDiff ℝ ∞ loopRadius :=
  contDiff_periodicGlue isGlueable_loopRadius contDiff_innerRadius contDiff_loopSide

theorem contDiff_loopAngle (e : ℝ) : ContDiff ℝ ∞ (loopAngle e) :=
  contDiff_periodicGlue (isGlueable_loopAngle e) (contDiff_loopMiddle e)
    (((contDiff_turnAngle.comp (contDiff_id.div_const _)).neg).sub contDiff_const)

theorem contDiff_loopHeight : ContDiff ℝ ∞ loopHeight :=
  contDiff_periodicGlue isGlueable_loopHeight contDiff_middleStep.neg
    (contDiff_turnHeight.comp (contDiff_id.div_const _))

theorem loopRadius_neg (u : ℝ) : loopRadius (-u) = loopRadius u :=
  periodicGlue_neg_even isGlueable_loopRadius innerRadius_neg
    (fun v => by rw [neg_div, smoothAbs_neg]) u

theorem loopAngle_neg (e u : ℝ) : loopAngle e (-u) = -loopAngle e u :=
  periodicGlue_neg (isGlueable_loopAngle e) (loopMiddle_neg e)
    (fun v => by rw [neg_div, turnAngle_neg]; ring) u

theorem loopAngle_add_one (e u : ℝ) : loopAngle e (u + 1) = loopAngle e u + -(2 * loopShift e) :=
  periodicGlue_add_one u

theorem periodic_loopRadius : Periodic loopRadius 1 := fun u =>
  (periodicGlue_add_one u).trans (add_zero _)

theorem periodic_loopHeight : Periodic loopHeight 1 := fun u =>
  (periodicGlue_add_one u).trans (add_zero _)

/-- The loop near the middle and near the crossing, over half a period. -/
theorem loop_cases (e : ℝ) {u : ℝ} :
    (|u| < 3 / 8 → loopRadius u = innerRadius u ∧ loopAngle e u = loopMiddle e u ∧
      loopHeight u = -middleStep u) ∧
    (|u - 1 / 2| < 3 / 8 →
      loopRadius u = 1 / 2 - crossScale * smoothAbs ((u - 1 / 2) / crossScale) ∧
      loopAngle e u = -turnAngle ((u - 1 / 2) / crossScale) - loopShift e ∧
      loopHeight u = turnHeight ((u - 1 / 2) / crossScale)) := by
  constructor <;> intro h
  · have h' : |u - ((0 : ℤ) : ℝ)| < 3 / 8 := by simpa using h
    refine ⟨?_, ?_, ?_⟩
    · exact (periodicGlue_near isGlueable_loopRadius h').trans (by simp)
    · exact (periodicGlue_near (isGlueable_loopAngle e) h').trans (by simp)
    · exact (periodicGlue_near isGlueable_loopHeight h').trans (by simp)
  · have h' : |u - ((0 : ℤ) : ℝ) - 1 / 2| < 3 / 8 := by simpa using h
    refine ⟨?_, ?_, ?_⟩
    · exact (periodicGlue_far isGlueable_loopRadius h').trans (by simp)
    · exact (periodicGlue_far (isGlueable_loopAngle e) h').trans (by simp)
    · exact (periodicGlue_far isGlueable_loopHeight h').trans (by simp)

theorem loopRadius_mem (u : ℝ) : loopRadius u ∈ Ioc (0 : ℝ) (1 / 2 - crossScale) := by
  have hc := crossScale_pos
  rcases periodicGlue_cases u with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [show loopRadius u = _ from periodicGlue_near isGlueable_loopRadius hn, mul_zero, add_zero]
    refine ⟨innerRadius_pos _, (innerRadius_le (r := 3 / 8) (by norm_num) hn.le).trans ?_⟩
    rw [crossScale]
    norm_num
  · rw [show loopRadius u = _ from periodicGlue_far isGlueable_loopRadius hn, mul_zero, add_zero]
    have h1 := smoothAbs_le ((u - n - 1 / 2) / crossScale)
    have h2 := one_le_smoothAbs ((u - n - 1 / 2) / crossScale)
    have h3 : crossScale * (|(u - n - 1 / 2) / crossScale| + 1) =
        |u - n - 1 / 2| + crossScale := by
      rw [abs_div, abs_of_pos hc, mul_add, mul_div_cancel₀ _ hc.ne', mul_one]
    have h4 := mul_le_mul_of_nonneg_left h1 hc.le
    rw [h3, crossScale] at h4
    rw [crossScale] at *
    constructor <;> linarith

theorem abs_loopHeight_le (u : ℝ) : |loopHeight u| ≤ 1 := by
  rcases periodicGlue_cases u with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [show loopHeight u = _ from periodicGlue_near isGlueable_loopHeight hn, mul_zero, add_zero,
      abs_neg]
    exact abs_le.2 (middleStep_mem _)
  · rw [show loopHeight u = _ from periodicGlue_far isGlueable_loopHeight hn, mul_zero, add_zero]
    exact abs_turnHeight_le _

/-- An even radius and an odd angle over half a period: the radius increases up to `p`, the angle
moves at `0` and is monotone beyond `p`, where the radius stays beyond its value at `p`. -/
structure IsHump (p κ ν : ℝ) (ρ Φ : ℝ → ℝ) : Prop where
  contDiff_radius : ContDiff ℝ ∞ ρ
  contDiff_angle : ContDiff ℝ ∞ Φ
  pos : ∀ x, 0 < ρ x
  radius_neg : ∀ x, ρ (-x) = ρ x
  angle_neg : ∀ x, Φ (-x) = -Φ x
  mem_Ioo : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), κ * Φ x ∈ Ioo 0 π
  mem_Icc : κ * Φ (1 / 2) ∈ Icc 0 π
  deriv_zero : 0 < κ * deriv Φ 0
  deriv_radius : ∀ x ∈ Ioc 0 p, 0 < deriv ρ x
  deriv_angle : ∀ x ∈ Icc p (1 / 2), 0 < ν * deriv Φ x
  le_radius : ∀ x ∈ Icc p (1 / 2), ρ p ≤ ρ x

namespace IsHump

variable {p κ ν : ℝ} {ρ Φ ρ' Φ' : ℝ → ℝ}

theorem isArch (h : IsHump p κ ν ρ Φ) (hκ : |κ| = 1) (hp : p ∈ Icc (0 : ℝ) (1 / 2)) :
    IsArch (1 / 2) κ ρ Φ := by
  refine ⟨h.contDiff_radius, h.contDiff_angle, hκ, h.pos, h.radius_neg, h.angle_neg,
    fun x hx => ?_, h.mem_Ioo, injOn_prod_of_strictMonoOn hp ⟨?_, ?_, h.le_radius⟩,
    fun x hx => ?_⟩
  · rcases hx.1.eq_or_lt with e | e
    · have h0 := h.angle_neg 0
      rw [neg_zero] at h0
      simp [← e, show Φ 0 = 0 by linarith, pi_pos.le]
    · rcases hx.2.eq_or_lt with e' | e'
      · exact e' ▸ h.mem_Icc
      · exact Ioo_subset_Icc_self (h.mem_Ioo x ⟨e, e'⟩)
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.contDiff_radius.continuous.continuousOn
      fun x hx => ?_
    rw [interior_Icc] at hx
    exact h.deriv_radius x ⟨hx.1, hx.2.le⟩
  · have hν : ν ≠ 0 := fun e => by
      simpa [e] using h.deriv_angle p ⟨le_rfl, hp.2⟩
    have hm : StrictMonoOn (fun x => ν * Φ x) (Icc p (1 / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (contDiff_const.mul h.contDiff_angle).continuous.continuousOn fun x hx => ?_
      rw [interior_Icc] at hx
      simpa [deriv_const_mul_field'] using h.deriv_angle x (Ioo_subset_Icc_self hx)
    exact fun a ha b hb e => hm.injOn ha hb (congrArg (ν * ·) e)
  · rcases hx.1.eq_or_lt with e | e
    · refine Or.inr fun e' => ?_
      have h0 := h.deriv_zero
      subst e
      rw [e', mul_zero] at h0
      exact lt_irrefl 0 h0
    · rcases le_or_gt x p with e' | e'
      · exact Or.inl (h.deriv_radius x ⟨e, e'⟩).ne'
      · exact Or.inr fun e'' => by simpa [e''] using h.deriv_angle x ⟨e'.le, hx.2⟩

theorem convex (h : IsHump p κ ν ρ Φ) (h' : IsHump p κ ν ρ' Φ') {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 1) :
    IsHump p κ ν (fun x => (1 - l) * ρ x + l * ρ' x) fun x => (1 - l) * Φ x + l * Φ' x := by
  obtain ⟨l0, l1⟩ := hl
  have comb : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - l) * a + l * b := fun ha hb => by
    rcases l0.eq_or_lt with e | e
    · simp [← e, ha]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ha.le) (mul_pos e hb)
  have hd : ∀ (f g : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x,
      deriv (fun y => (1 - l) * f y + l * g y) x = (1 - l) * deriv f x + l * deriv g x :=
    fun f g hf hg x => (((hf.differentiable (by simp) x).hasDerivAt.const_mul _).add
      ((hg.differentiable (by simp) x).hasDerivAt.const_mul _)).deriv
  refine ⟨(contDiff_const.mul h.contDiff_radius).add (contDiff_const.mul h'.contDiff_radius),
    (contDiff_const.mul h.contDiff_angle).add (contDiff_const.mul h'.contDiff_angle),
    fun x => comb (h.pos x) (h'.pos x), fun x => by simp only [h.radius_neg, h'.radius_neg],
    fun x => by simp only [h.angle_neg, h'.angle_neg]; ring, fun x hx => ?_, ?_, ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, b⟩ := h.mem_Ioo x hx
    obtain ⟨a', b'⟩ := h'.mem_Ioo x hx
    rw [mul_add, mul_left_comm, mul_left_comm κ l]
    refine ⟨comb a a', ?_⟩
    have := comb (sub_pos.2 b) (sub_pos.2 b')
    linarith
  · obtain ⟨a, b⟩ := h.mem_Icc
    obtain ⟨a', b'⟩ := h'.mem_Icc
    rw [mul_add, mul_left_comm, mul_left_comm κ l]
    constructor <;> nlinarith
  · rw [hd _ _ h.contDiff_angle h'.contDiff_angle, mul_add, mul_left_comm, mul_left_comm κ l]
    exact comb h.deriv_zero h'.deriv_zero
  · rw [hd _ _ h.contDiff_radius h'.contDiff_radius]
    exact comb (h.deriv_radius x hx) (h'.deriv_radius x hx)
  · rw [hd _ _ h.contDiff_angle h'.contDiff_angle, mul_add, mul_left_comm, mul_left_comm ν l]
    exact comb (h.deriv_angle x hx) (h'.deriv_angle x hx)
  · have := h.le_radius x hx
    have := h'.le_radius x hx
    nlinarith

end IsHump

/-- **The radius and the angle of the loop form a hump.** -/
theorem isHump_loop {e : ℝ} (he : |e| = 1) :
    IsHump (29 / 64) (-e) (-1) loopRadius (loopAngle e) := by
  have hc := crossScale_pos
  have hgd : ∀ x, |x - 1 / 2| < 3 / 8 → HasDerivAt (loopAngle e)
      (-(deriv turnAngle ((x - 1 / 2) / crossScale) * (1 / crossScale))) x := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => (y - 1 / 2) / crossScale) (1 / crossScale) x :=
      ((hasDerivAt_id x).sub_const _).div_const _
    refine ((((contDiff_turnAngle.differentiable (by simp) _).hasDerivAt.comp x h1).neg).sub_const
      (loopShift e)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y : ℝ => |y - 1 / 2|)
      continuous_const).mem_nhds hx] with y hy
    exact ((loop_cases e).2 hy).2.1
  have he2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  refine ⟨contDiff_loopRadius, contDiff_loopAngle e, fun x => (loopRadius_mem x).1, loopRadius_neg,
    loopAngle_neg e, fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge x (3 / 8) with h | h
    · rw [((loop_cases e).1 (abs_lt.2 ⟨by linarith [hx.1], h⟩)).2.1, loopMiddle,
        show -e * (-(e * (π / 2 * middleStep x)) + (spiralTurn x - π)) =
          e * e * (π / 2 * middleStep x) + e * (π - spiralTurn x) by ring, he2, one_mul,
        spiralTurn_of_nonneg hx.1.le]
      obtain ⟨a, b⟩ := abs_le.1 (abs_crossAngle_le (x - 1 / 2))
      have hu : crossAngle (x - 1 / 2) < 0 := by
        rcases le_or_gt (x - 1 / 2) (-(1 / 4)) with h' | h'
        · rw [crossAngle_of_le h']
          linarith [pi_pos]
        · rw [← crossAngle_zero]
          exact strictMonoOn_crossAngle ⟨h'.le, by linarith⟩ (by constructor <;> norm_num)
            (by linarith)
      have s0 := middleStep_pos hx.1
      have s1 := (middleStep_mem x).2
      rcases abs_eq_one_iff he with rfl | rfl
      · constructor <;> nlinarith [pi_pos]
      · rcases le_or_gt x (1 / 8) with h8 | h8
        · rw [crossAngle_of_le (by linarith)]
          constructor <;> nlinarith [pi_pos]
        · rw [middleStep_of_ge h8.le]
          constructor <;> linarith [pi_pos]
    · rw [((loop_cases e).2 (abs_lt.2 ⟨by linarith, by linarith [hx.2]⟩)).2.1, loopShift]
      have ht : (x - 1 / 2) / crossScale < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hc
      have := turnAngle_pos (neg_pos.2 ht)
      rw [turnAngle_neg] at this
      have := (abs_le.1 (abs_turnAngle_le ((x - 1 / 2) / crossScale))).1
      rcases abs_eq_one_iff he with rfl | rfl <;> constructor <;> linarith [pi_pos]
  · rw [((loop_cases e).2 (by norm_num)).2.1, loopShift]
    simp only [sub_self, zero_div, turnAngle_zero]
    rcases abs_eq_one_iff he with rfl | rfl <;> constructor <;> linarith [pi_pos]
  · have hev : loopAngle e =ᶠ[𝓝 0] fun w => -(e * (π / 2 * middleStep w)) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
        (show (0 : ℝ) ∈ {w : ℝ | |w| < 1 / 4} by norm_num)] with w hw
      rw [((loop_cases e).1 (lt_trans (show |w| < 1 / 4 from hw) (by norm_num))).2.1, loopMiddle,
        spiralTurn_of_abs_le (le_of_lt hw), sub_self, add_zero]
    rw [hev.deriv_eq, ((((contDiff_middleStep.differentiable (by simp)) 0).hasDerivAt.const_mul
      (π / 2)).const_mul e).fun_neg.deriv,
      show -e * -(e * (π / 2 * deriv middleStep 0)) = e * e * (π / 2 * deriv middleStep 0) by ring,
      he2, one_mul]
    exact mul_pos (by positivity) (deriv_middleStep_pos (by norm_num))
  · rcases lt_or_ge x (3 / 8) with h | h
    · have hev : loopRadius =ᶠ[𝓝 x] innerRadius := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show x ∈ {w : ℝ | |w| < 3 / 8} from abs_lt.2 ⟨by linarith [hx.1], h⟩)] with w hw
        exact ((loop_cases e).1 hw).1
      rw [hev.deriv_eq]
      exact deriv_innerRadius_pos hx.1
    · have hev : loopRadius =ᶠ[𝓝 x] id := by
        filter_upwards [eventually_gt_nhds (show (1 : ℝ) / 4 < x by linarith),
          eventually_lt_nhds (show x < 61 / 128 by linarith [hx.2])] with y hy hy'
        rcases lt_or_ge y (3 / 8) with hh | hh
        · rw [((loop_cases e).1 (abs_lt.2 ⟨by linarith, hh⟩)).1,
            innerRadius_of_le (le_abs.2 (Or.inl (by linarith))), id,
            abs_of_nonneg (by linarith)]
        · rw [((loop_cases e).2 (abs_lt.2 ⟨by linarith, by linarith⟩)).1, id,
            smoothAbs_eq_abs_of_le (by
              rw [abs_div, abs_of_pos hc]
              exact div_crossScale_ge (le_abs.2 (Or.inr (by linarith)))),
            abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne', abs_of_nonpos (by linarith)]
          ring
      simp [hev.deriv_eq]
  · rw [(hgd x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).deriv]
    have ht : |(x - 1 / 2) / crossScale| < 4 := by
      rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, crossScale, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have := deriv_turnAngle_pos ht
    rw [neg_one_mul, neg_neg]
    positivity
  · rw [((loop_cases e).2 (abs_lt.2 ⟨by norm_num, by norm_num⟩)).1,
      ((loop_cases e).2 (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1]
    have h1 : smoothAbs ((29 / 64 - 1 / 2) / crossScale) = 3 := by
      rw [smoothAbs_eq_abs_of_le] <;> norm_num [crossScale]
    have h2 : smoothAbs ((x - 1 / 2) / crossScale) ≤ 3 := smoothAbs_le_three (by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc, crossScale, abs_le]
      constructor <;> linarith [hx.1, hx.2])
    rw [h1]
    nlinarith

end Skein.RogerYang.Quantum
