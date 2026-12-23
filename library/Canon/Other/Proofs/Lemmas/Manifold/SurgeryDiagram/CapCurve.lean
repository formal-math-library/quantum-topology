import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleCurves

/-!
# The curve round the hole at a handle

In handle coordinates `(x, w, h)`: the curve on a sheet which comes along the line `x = 1 / 8` of
the plane, leads round the hole below it, meeting the meridian once, and leaves along the line
`x = -1 / 8`.

## Main definitions

* `Canon.SurgeryDiagram.capCurve`: the curve round the hole.

## Main results

* `Canon.SurgeryDiagram.capCurve_of_one_le`: the curve is straight far out;
* `Canon.SurgeryDiagram.injective_capCurve`, `Canon.SurgeryDiagram.deriv_capCurve_ne_zero`: it is
  an embedded regular curve.
-/

noncomputable section

open Real (smoothTransition)
open Set
open scoped ContDiff Real Topology

namespace Canon.SurgeryDiagram

/-- How far the curve round the hole has turned from it to the lines `x = a` and `x = -a`. -/
def capBlend (p : ℝ) : ℝ := smoothTransition (9 / 5 * (p ^ 2 - 4 / 9))

/-- The first coordinate of the curve round the hole. -/
def capX (p : ℝ) : ℝ :=
  4 / 5 * (2 * smoothTransition (3 * p + 1 / 2) - 1) * (1 - 27 / 32 * capBlend p)

/-- The level of the curve round the hole: `(|p| + 1) ^ 2` far out. -/
def capY (p : ℝ) : ℝ :=
  (1 - capBlend p) * (3 / 10 + 18 / 5 * p ^ 2) + capBlend p * (|p| + 1) ^ 2

theorem capBlend_eq_zero {p : ℝ} (hp : |p| ≤ 2 / 3) : capBlend p = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs p, abs_nonneg p])

theorem capBlend_eq_one {p : ℝ} (hp : 1 ≤ |p|) : capBlend p = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs p])

theorem capX_neg (p : ℝ) : capX (-p) = -capX p := by
  have h : smoothTransition (3 * -p + 1 / 2) = 1 - smoothTransition (3 * p + 1 / 2) := by
    rw [show (3 * -p + 1 / 2 : ℝ) = 1 - (3 * p + 1 / 2) by ring]
    rw [smoothTransition, smoothTransition, sub_sub_cancel,
      one_sub_div (smoothTransition.pos_denom _).ne', add_sub_cancel_left,
      add_comm (expNegInvGlue (1 - _))]
  simp only [capX, capBlend, neg_sq, h]
  ring

theorem capY_neg (p : ℝ) : capY (-p) = capY p := by simp [capY, capBlend]

theorem capX_pos {p : ℝ} (hp : 0 < p) : 0 < capX p := by
  have hc : (0 : ℝ) < 2 * smoothTransition (3 * p + 1 / 2) - 1 := by
    rcases le_or_gt (1 / 6) p with h | h
    · rw [smoothTransition.one_of_one_le (by linarith)]; norm_num
    · have := smoothTransition_strictMonoOn (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
        (show 3 * p + 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
      rw [smoothTransition_half] at this
      linarith
  have := smoothTransition.le_one (9 / 5 * (p ^ 2 - 4 / 9))
  exact mul_pos (mul_pos (by norm_num) hc) (by unfold capBlend; linarith)

theorem capX_eq_zero_iff {p : ℝ} : capX p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_trichotomy p 0 with hp | hp | hp
    · linarith [capX_pos (neg_pos.2 hp), capX_neg p]
    · exact hp
    · linarith [capX_pos hp]
  · subst h
    have := capX_neg 0
    rw [neg_zero] at this
    linarith

/-- Between the blended levels the second is the greater. -/
theorem le_blend {p : ℝ} (hp : |p| ≤ 1) : 3 / 10 + 18 / 5 * p ^ 2 ≤ (|p| + 1) ^ 2 := by
  rw [← sq_abs p]
  nlinarith [mul_nonneg (abs_nonneg p) (sub_nonneg.2 hp)]

theorem le_capY (p : ℝ) : 3 / 10 + 18 / 5 * min |p| (2 / 3) ^ 2 ≤ capY p := by
  have h0 := smoothTransition.nonneg (9 / 5 * (p ^ 2 - 4 / 9))
  have hm : min |p| (2 / 3) ^ 2 ≤ p ^ 2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (le_min (abs_nonneg p) (by norm_num)) (min_le_left _ _) 2
  rcases le_or_gt |p| 1 with hp | hp
  · have := le_blend hp
    unfold capY capBlend
    nlinarith
  · rw [capY, capBlend_eq_one hp.le]
    nlinarith [min_le_right |p| (2 / 3), le_min (abs_nonneg p) (show (0 : ℝ) ≤ 2 / 3 by norm_num)]

/-- The curve passes outside the hole and above the edge. -/
theorem potential_cap_pos (p : ℝ) : 0 < potential (capX p) (capY p) := by
  have hY := le_capY p
  have hY0 : 3 / 10 ≤ capY p := le_trans (by nlinarith [sq_nonneg (min |p| (2 / 3))]) hY
  suffices h : 1 / 4 < holeDist (capX p) (capY p) by
    exact mul_pos (by linarith) (weight_pos h)
  unfold holeDist
  rcases le_or_gt |p| (1 / 6) with h1 | h1
  · have : capY p ≤ 9 / 20 := by
      rw [capY, capBlend_eq_zero (by linarith), ← sq_abs p]
      nlinarith [abs_nonneg p]
    nlinarith [sq_nonneg (capX p)]
  rcases le_or_gt |p| (2 / 3) with h2 | h2
  · have hx : capX |p| = 4 / 5 := by
      rw [capX, capBlend_eq_zero (by rwa [abs_abs]), smoothTransition.one_of_one_le (by linarith)]
      norm_num
    rcases abs_choice p with e | e <;> rw [e] at hx
    · nlinarith [sq_nonneg (capY p - 1)]
    · rw [capX_neg] at hx
      nlinarith [sq_nonneg (capY p - 1)]
  · rw [min_eq_right h2.le] at hY
    nlinarith [sq_nonneg (capX p)]

theorem contDiff_capX : ContDiff ℝ ∞ capX :=
  (contDiff_const.mul ((contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub
    contDiff_const)).mul (contDiff_const.sub (contDiff_const.mul
      (smoothTransition.contDiff.comp (by fun_prop))))

theorem contDiff_capY : ContDiff ℝ ∞ capY := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have hb : ContDiff ℝ ∞ capBlend := smoothTransition.contDiff.comp (by fun_prop)
  by_cases h : p = 0
  · subst h
    refine (show ContDiff ℝ ∞ fun p : ℝ => 3 / 10 + 18 / 5 * p ^ 2 by fun_prop).contDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 2 / 3 by norm_num)] with q hq
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hq
    simp [capY, capBlend_eq_zero hq.le]
  · exact ((contDiffAt_const.sub hb.contDiffAt).mul (by fun_prop)).add
      (hb.contDiffAt.mul (((contDiffAt_abs h).add contDiffAt_const).pow 2))

/-- The curve round the hole on the sheet of the sign `s`. -/
def capCurve (s p : ℝ) : ℝ × ℝ × ℝ := sheetPoint s (capX p) (capY p)

theorem contDiff_capCurve (s : ℝ) : ContDiff ℝ ∞ (capCurve s) :=
  contDiff_sheetPoint s contDiff_capX contDiff_capY potential_cap_pos

/-- Far out the curve runs along the lines `x = ± a` of the plane, `a = 1 / 8`. -/
theorem capCurve_of_one_le {s p : ℝ} (hp : 1 ≤ |p|) :
    capCurve s p = (if 0 ≤ p then 1 / 8 else -(1 / 8), s * (|p| + 1), 0) := by
  have hY : capY p = (|p| + 1) ^ 2 := by rw [capY, capBlend_eq_one hp]; ring
  have hpot : potential (capX p) (capY p) = capY p :=
    potential_eq_self (by
      have h4 : 4 ≤ capY p := by rw [hY]; nlinarith
      unfold holeDist; nlinarith [sq_nonneg (capX p)])
  have hX : capX |p| = 1 / 8 := by
    rw [capX, capBlend_eq_one (by rwa [abs_abs]), smoothTransition.one_of_one_le (by linarith)]
    norm_num
  simp only [capCurve, sheetPoint, hpot, sub_self, Prod.mk.injEq, and_true]
  refine ⟨?_, by rw [hY, Real.sqrt_sq (by positivity)]⟩
  split_ifs with h
  · rw [← hX, abs_of_nonneg h]
  · rw [← hX, abs_of_neg (not_le.1 h), capX_neg, neg_neg]

/-- At the meridian the curve is in the plane. -/
theorem capCurve_zero (s : ℝ) : capCurve s 0 = (0, s * √(3 / 10), 0) := by
  have hY : capY 0 = 3 / 10 := by
    simp [capY, capBlend_eq_zero (show |(0 : ℝ)| ≤ 2 / 3 by norm_num)]
  simp only [capCurve, sheetPoint, capX_eq_zero_iff.2 rfl, hY,
    potential_eq_self_of_le (show (3 / 10 : ℝ) ≤ 3 / 8 by norm_num), sub_self]

theorem capCurve_add_sq {s : ℝ} (hs : s ^ 2 = 1) (p : ℝ) :
    (capCurve s p).2.2 + (capCurve s p).2.1 ^ 2 = capY p := by
  simp only [capCurve, sheetPoint, mul_pow, hs, Real.sq_sqrt (potential_cap_pos p).le, one_mul,
    sub_add_cancel]

theorem three_tenths_le_capY (p : ℝ) : 3 / 10 ≤ capY p :=
  le_trans (by nlinarith [sq_nonneg (min |p| (2 / 3))]) (le_capY p)

/-- Away from the middle the level of the curve rises. -/
theorem deriv_capY_pos {p : ℝ} (hp : 0 < p) : 0 < deriv capY p := by
  set t := deriv smoothTransition (9 / 5 * (p ^ 2 - 4 / 9))
  have hb : HasDerivAt capBlend (t * (9 / 5 * (2 * p))) p := by
    have hi : HasDerivAt (fun p : ℝ => 9 / 5 * (p ^ 2 - 4 / 9)) (9 / 5 * (2 * p)) p :=
      ((((hasDerivAt_id' p).fun_pow 2).sub_const _).const_mul _).congr_deriv (by simp)
    exact ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp p hi
  have hl : HasDerivAt (fun p : ℝ => 3 / 10 + 18 / 5 * p ^ 2) (18 / 5 * (2 * p)) p :=
    ((((hasDerivAt_id' p).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp)
  have hr : HasDerivAt (fun p : ℝ => (p + 1) ^ 2) (2 * (p + 1)) p :=
    (((hasDerivAt_id' p).add_const 1).fun_pow 2).congr_deriv (by simp)
  have hY := ((hb.const_sub 1).fun_mul hl).fun_add (hb.fun_mul hr)
  rw [(hY.congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hp] with q hq
    simp [capY, abs_of_pos hq])).deriv]
  have h0 : 0 ≤ t * (9 / 5 * (2 * p)) * ((p + 1) ^ 2 - (3 / 10 + 18 / 5 * p ^ 2)) := by
    rcases le_or_gt p 1 with h | h
    · refine mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (by positivity)) ?_
      have := le_blend (show |p| ≤ 1 by rwa [abs_of_pos hp])
      rw [abs_of_pos hp] at this
      linarith
    · rw [show t = 0 from deriv_smoothTransition_eq_zero (Or.inr (by nlinarith)), zero_mul,
        zero_mul]
  have h1 : 0 < (1 - capBlend p) * (18 / 5 * (2 * p)) + capBlend p * (2 * (p + 1)) := by
    have hc0 : 0 ≤ capBlend p := smoothTransition.nonneg _
    have hc1 : capBlend p ≤ 1 := smoothTransition.le_one _
    rcases le_or_gt (capBlend p) (1 / 2) with h | h <;> nlinarith
  linarith

theorem strictMonoOn_capY : StrictMonoOn capY (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_capY.continuous.continuousOn fun p hp => by
    rw [interior_Ici] at hp
    exact deriv_capY_pos hp

/-- The curve round the hole does not meet itself. -/
theorem injective_capCurve {s : ℝ} (hs : s ^ 2 = 1) : Function.Injective (capCurve s) := by
  intro p q e
  have hX : capX p = capX q := congrArg Prod.fst e
  have hY : capY |p| = capY |q| := by
    have h := capCurve_add_sq hs p
    rw [e, capCurve_add_sq hs q] at h
    rcases abs_choice p with a | a <;> rcases abs_choice q with b | b <;>
      simp only [a, b, capY_neg, h]
  rcases abs_eq_abs.1 (strictMonoOn_capY.injOn (abs_nonneg p) (abs_nonneg q) hY) with h | h
  · exact h
  · rw [h, capX_neg] at hX
    rw [h, capX_eq_zero_iff.1 (show capX q = 0 by linarith), neg_zero]

theorem deriv_capX_zero : deriv capX 0 = 48 / 5 := by
  have hi : HasDerivAt (fun p : ℝ => 3 * p + 1 / 2) 3 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 3).add_const (1 / 2)).congr_deriv (by simp)
  have h := (((smoothTransition_hasDerivAt_half.comp_of_eq 0 hi (by norm_num)).const_mul
    2).sub_const 1).const_mul (4 / 5)
  refine ((h.congr_of_eventuallyEq ?_).congr_deriv (by norm_num)).deriv
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 2 / 3 by norm_num)] with q hq
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hq
  simp [capX, capBlend_eq_zero hq.le]

/-- Where it meets the meridian the curve moves along the first coordinate. -/
theorem hasDerivAt_capCurve_zero {s : ℝ} : HasDerivAt (capCurve s) (48 / 5, 0, 0) 0 := by
  have hx : HasDerivAt capX (48 / 5) 0 :=
    deriv_capX_zero ▸ (contDiff_capX.differentiable (by simp) 0).hasDerivAt
  have hy : HasDerivAt (fun p : ℝ => 3 / 10 + 18 / 5 * p ^ 2) 0 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp)
  have hw : HasDerivAt (fun p : ℝ => s * √(3 / 10 + 18 / 5 * p ^ 2)) 0 0 :=
    ((hy.sqrt (by norm_num)).const_mul s).congr_deriv (by simp)
  refine (hx.prodMk (hw.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 10 by norm_num)] with q hq
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hq
  have hY : capY q = 3 / 10 + 18 / 5 * q ^ 2 := by
    simp [capY, capBlend_eq_zero (hq.le.trans (by norm_num))]
  have hq2 : q ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
  simp only [capCurve, sheetPoint, hY,
    potential_eq_self_of_le (show 3 / 10 + 18 / 5 * q ^ 2 ≤ (3 / 8 : ℝ) by linarith), sub_self]

/-- The curve round the hole is regular. -/
theorem deriv_capCurve_ne_zero {s : ℝ} (hs : s ^ 2 = 1) (p : ℝ) : deriv (capCurve s) p ≠ 0 := by
  intro h0
  have hd := ((contDiff_capCurve s).differentiable (by simp) p).hasDerivAt
  rw [h0] at hd
  obtain ⟨hx', hw', hh'⟩ := hasDerivAt_components hd
  have hX : deriv capX p = 0 := hx'.deriv
  have hY : deriv capY p = 0 :=
    (((hh'.fun_add (hw'.fun_pow 2)).congr_deriv (by simp)).congr_of_eventuallyEq
      (.of_forall fun q => (capCurve_add_sq hs q).symm)).deriv
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have := deriv_capY_pos (neg_pos.2 hp)
    have he : deriv capY p = -deriv capY (-p) := by
      conv_lhs => rw [← funext capY_neg, deriv_comp_neg]
    linarith
  · rw [deriv_capX_zero] at hX; norm_num at hX
  · linarith [deriv_capY_pos hp]

end Canon.SurgeryDiagram
