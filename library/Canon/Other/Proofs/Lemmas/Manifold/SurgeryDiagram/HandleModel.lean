import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A plane with one handle

In coordinates `(x, w, h)` put `y = h + w ^ 2`. The surface `w ^ 2 = potential x y` is the double
of the upper half-plane less the round hole `x ^ 2 + (y - 1) ^ 2 < 1 / 4`, bent so that it is the
plane `h = 0` away from a bounded set: a plane with one handle. A strand under a crossing runs
along the line `w = h = 0`, one over it along the upper arc of `x = 0` across the rim of the hole.

## Main definitions

* `Canon.SurgeryDiagram.weight`, `Canon.SurgeryDiagram.potential`: the double;
* `Canon.SurgeryDiagram.bump`: the height of the handle, with bounded support.

## Main results

* `Canon.SurgeryDiagram.bump_eq_iff`: the zeros of `bump - h` are the double;
* `Canon.SurgeryDiagram.bump_eq_zero_of_large`: the bump has bounded support.
-/

noncomputable section

open Real (smoothTransition)
open scoped ContDiff

namespace Canon.SurgeryDiagram

/-- The weight of the hole: negative inside the circle of squared radius `1 / 4`, one outside that
of squared radius `3 / 8`, as a function of the squared distance from the centre. -/
def weight (ρ : ℝ) : ℝ := 2 * smoothTransition (4 * (ρ - 1 / 8)) - 1

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const

theorem weight_le_one (ρ : ℝ) : weight ρ ≤ 1 := by
  linarith [smoothTransition.le_one (4 * (ρ - 1 / 8)), weight.eq_def ρ]

theorem weight_eq_one {ρ : ℝ} (h : 3 / 8 ≤ ρ) : weight ρ = 1 := by
  rw [weight, smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem weight_rim : weight (1 / 4) = 0 := by
  rw [weight, show (4 : ℝ) * (1 / 4 - 1 / 8) = 1 / 2 by norm_num, smoothTransition_half]
  norm_num

theorem weight_neg {ρ : ℝ} (h : ρ < 1 / 4) : weight ρ < 0 := by
  linarith [smoothTransition_lt_half (x := 4 * (ρ - 1 / 8)) (by linarith), weight.eq_def ρ]

theorem monotone_weight : Monotone weight := fun a b h => by
  linarith [smoothTransition.monotone (show 4 * (a - 1 / 8) ≤ 4 * (b - 1 / 8) by linarith),
    weight.eq_def a, weight.eq_def b]

theorem weight_pos {ρ : ℝ} (h : 1 / 4 < ρ) : 0 < weight ρ := by
  rcases le_or_gt (3 / 8) ρ with h' | h'
  · rw [weight_eq_one h']; exact one_pos
  · have := smoothTransition_strictMonoOn (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
      (show 4 * (ρ - 1 / 8) ∈ Set.Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) (by linarith)
    rw [smoothTransition_half] at this
    linarith [weight.eq_def ρ]

theorem weight_eq_zero_iff {ρ : ℝ} : weight ρ = 0 ↔ ρ = 1 / 4 := by
  refine ⟨fun h => ?_, fun h => h ▸ weight_rim⟩
  rcases lt_trichotomy ρ (1 / 4) with h' | h' | h'
  · linarith [weight_neg h']
  · exact h'
  · linarith [weight_pos h']

theorem hasDerivAt_weight_rim : HasDerivAt weight 16 (1 / 4) := by
  have h : HasDerivAt (fun ρ : ℝ => 4 * (ρ - 1 / 8)) (4 * 1) (1 / 4) :=
    ((hasDerivAt_id' (1 / 4 : ℝ)).sub_const _).const_mul 4
  exact (((smoothTransition_hasDerivAt_half.comp_of_eq (1 / 4) h (by norm_num)).const_mul
    2).sub_const 1).congr_deriv (by norm_num)

/-- The squared distance from the centre `(0, 1)` of the hole. -/
def holeDist (x y : ℝ) : ℝ := x ^ 2 + (y - 1) ^ 2

/-- The function of which the surface is the double: zero on the edge and on the rim. -/
def potential (x y : ℝ) : ℝ := y * weight (holeDist x y)

theorem contDiff_potential : ContDiff ℝ ∞ fun q : ℝ × ℝ => potential q.1 q.2 := by
  unfold potential holeDist
  exact contDiff_snd.mul (contDiff_weight.comp (by fun_prop))

theorem potential_eq_self {x y : ℝ} (h : 3 / 8 ≤ holeDist x y) : potential x y = y := by
  rw [potential, weight_eq_one h, mul_one]

theorem holeDist_le_imp {x y : ℝ} (h : holeDist x y ≤ 3 / 8) :
    |x| < 5 / 8 ∧ |y - 1| < 5 / 8 := by
  unfold holeDist at h
  constructor <;> rw [abs_lt] <;> constructor <;>
    nlinarith [sq_nonneg x, sq_nonneg (y - 1)]

theorem potential_eq_self_of_le {x y : ℝ} (h : y ≤ 3 / 8) : potential x y = y := by
  refine potential_eq_self (le_of_not_gt fun h' => ?_)
  linarith [(abs_lt.1 (holeDist_le_imp h'.le).2).1]

/-- The potential is non-negative exactly over the half-plane less the open hole. -/
theorem potential_nonneg_iff {x y : ℝ} :
    0 ≤ potential x y ↔ 0 ≤ y ∧ 1 / 4 ≤ holeDist x y := by
  rcases le_or_gt y (3 / 8) with hy | hy
  · rw [potential_eq_self_of_le hy, iff_self_and]
    exact fun _ => by unfold holeDist; nlinarith [sq_nonneg x]
  · rw [potential, mul_nonneg_iff_of_pos_left (by linarith)]
    refine ⟨fun h => ⟨by linarith, le_of_not_gt fun h' => absurd h (not_le.2 (weight_neg h'))⟩,
      fun h => ?_⟩
    exact weight_rim ▸ monotone_weight h.2

/-- A cut-off of the height of the handle across the strand under it. -/
def sideCutoff (w : ℝ) : ℝ := smoothTransition (3 - w ^ 2)

theorem sideCutoff_eq_one {w : ℝ} (h : w ^ 2 ≤ 2) : sideCutoff w = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem sideCutoff_eq_zero {w : ℝ} (h : 3 ≤ w ^ 2) : sideCutoff w = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The bump that makes the plane `h = 0` the plane with a handle. -/
def bump (x w h : ℝ) : ℝ :=
  sideCutoff w * ((h + w ^ 2) * (1 - weight (holeDist x (h + w ^ 2))))

theorem contDiff_bump : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => bump q.1 q.2.1 q.2.2 := by
  unfold bump sideCutoff holeDist
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul ((show ContDiff ℝ ∞
    fun q : ℝ × ℝ × ℝ => q.2.2 + q.2.1 ^ 2 by fun_prop).mul
    (contDiff_const.sub (contDiff_weight.comp (by fun_prop))))

theorem bump_nonneg (x w h : ℝ) : 0 ≤ bump x w h := by
  refine mul_nonneg (smoothTransition.nonneg _) ?_
  by_cases hd : 3 / 8 ≤ holeDist x (h + w ^ 2)
  · simp [weight_eq_one hd]
  · exact mul_nonneg (by linarith [(abs_lt.1 (holeDist_le_imp (not_le.1 hd).le).2).1])
      (sub_nonneg.2 (weight_le_one _))

/-- Outside a bounded box the bump is zero. -/
theorem bump_eq_zero_of_large {x w h : ℝ} (hl : 5 / 8 ≤ |x| ∨ 2 ≤ |w| ∨ 4 ≤ |h|) :
    bump x w h = 0 := by
  by_cases hw : 3 ≤ w ^ 2
  · simp [bump, sideCutoff_eq_zero hw]
  by_cases hd : 3 / 8 ≤ holeDist x (h + w ^ 2)
  · simp [bump, weight_eq_one hd]
  exfalso
  obtain ⟨hx, hy⟩ := holeDist_le_imp (not_le.1 hd).le
  rw [abs_lt] at hy
  rcases hl with h' | h' | h'
  · linarith
  · nlinarith [sq_abs w, abs_nonneg w]
  · rcases le_abs.1 h' with h'' | h'' <;> nlinarith [sq_nonneg w]

/-- The zeros of `bump - h` are the double of the half-plane less the hole. -/
theorem bump_eq_iff {x w h : ℝ} : bump x w h = h ↔ w ^ 2 = potential x (h + w ^ 2) := by
  set y := h + w ^ 2 with hy
  rcases le_or_gt (w ^ 2) 2 with hw | hw
  · rw [bump, sideCutoff_eq_one hw, ← hy, one_mul, potential, mul_one_sub]
    constructor <;> intro e <;> linarith
  · constructor <;> intro e
    · have h0 : 0 ≤ h := e ▸ bump_nonneg x w h
      have hd : 3 / 8 ≤ holeDist x y := by unfold holeDist; nlinarith [sq_nonneg x]
      rw [potential_eq_self hd]
      rw [bump, ← hy, weight_eq_one hd, sub_self, mul_zero, mul_zero] at e
      linarith
    · have h0 : 0 ≤ potential x y := e ▸ sq_nonneg w
      have h1 : w ^ 2 ≤ y := e ▸ mul_le_of_le_one_right
        (potential_nonneg_iff.1 h0).1 (weight_le_one _)
      have hd : 3 / 8 ≤ holeDist x y := by unfold holeDist; nlinarith [sq_nonneg x]
      rw [potential_eq_self hd] at e
      rw [bump, ← hy, weight_eq_one hd, sub_self, mul_zero, mul_zero]
      linarith

/-- Near a point with `w ^ 2 < 2` the defining function is that of the double. -/
theorem bump_sub_eq {x w h : ℝ} (hw : w ^ 2 ≤ 2) :
    bump x w h - h = w ^ 2 - potential x (h + w ^ 2) := by
  rw [bump, sideCutoff_eq_one hw, potential]
  ring

/-- Through every zero of `bump - h` runs a curve along which its derivative is not zero. -/
theorem exists_hasDerivAt_bump_sub_ne_zero {x w h : ℝ} (e : bump x w h = h) :
    ∃ (γ : ℝ → ℝ × ℝ × ℝ) (d : ℝ), Differentiable ℝ γ ∧ γ 0 = (x, w, h) ∧ d ≠ 0 ∧
      HasDerivAt (fun s => bump (γ s).1 (γ s).2.1 (γ s).2.2 - (γ s).2.2) d 0 := by
  have hz := bump_eq_iff.1 e
  set y := h + w ^ 2 with hy
  rcases le_or_gt 2 (w ^ 2) with hw | hw
  · -- far out the surface is the plane
    have hy2 : 2 ≤ y := by linarith [bump_nonneg x w h]
    refine ⟨fun s => (x, w, h + s), -1, by fun_prop, by simp, by norm_num, ?_⟩
    refine ((hasDerivAt_id' (0 : ℝ)).neg.sub_const h).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (-1 / 8 : ℝ) < 0 by norm_num)] with s hs
    have hd : 3 / 8 ≤ holeDist x (h + s + w ^ 2) := by
      unfold holeDist
      nlinarith [sq_nonneg x, show h + s + w ^ 2 = y + s by rw [hy]; ring]
    simp only [bump, weight_eq_one hd, sub_self, mul_zero]
    show 0 - (h + s) = -s - h
    ring
  · by_cases h0 : w = 0
    · -- on the edge and on the rim
      subst h0
      have hyh : y = h := by simp [hy]
      rw [hyh, potential] at hz
      have hz' : h * weight (holeDist x h) = 0 := by linarith
      rcases mul_eq_zero.1 hz' with hh | hρ
      · refine ⟨fun s => (x, 0, h + s), -1, by fun_prop, by simp, by norm_num, ?_⟩
        refine ((hasDerivAt_id' (0 : ℝ)).neg.sub_const h).congr_of_eventuallyEq ?_
        filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 3 / 8 by norm_num)] with s hs
        rw [bump_sub_eq (by norm_num), zero_pow two_ne_zero, add_zero,
          potential_eq_self_of_le (by linarith), Pi.neg_apply]
        ring
      · have hr := weight_eq_zero_iff.1 hρ
        have hpos : 1 / 2 ≤ h := by unfold holeDist at hr; nlinarith [sq_nonneg x]
        refine ⟨fun s => ((1 + s) * x, 0, 1 + (1 + s) * (h - 1)),
          -(h * (16 * (1 / 2))), by fun_prop, by simp, by
            have : 0 < h * (16 * (1 / 2)) := by linarith
            linarith, ?_⟩
        have hq : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 * (1 / 4)) (1 / 2) 0 :=
          ((((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).mul_const _).congr_deriv (by norm_num)
        have hd : HasDerivAt (fun s : ℝ => (1 + (1 + s) * (h - 1)) * weight ((1 + s) ^ 2 * (1 / 4)))
            ((h - 1) * 0 + h * (16 * (1 / 2))) 0 :=
          ((((hasDerivAt_id' (0 : ℝ)).const_add 1).mul_const (h - 1)).const_add 1).mul
            (hasDerivAt_weight_rim.comp_of_eq 0 hq (by norm_num)) |>.congr_deriv
            (by simp [show weight 4⁻¹ = 0 by rw [← one_div]; exact weight_rim])
        refine (hd.neg.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun s => ?_)
        dsimp only
        rw [bump_sub_eq (by norm_num), potential, zero_pow two_ne_zero, add_zero,
          show holeDist ((1 + s) * x) (1 + (1 + s) * (h - 1)) = (1 + s) ^ 2 * (1 / 4) by
            rw [← hr, holeDist, holeDist]; ring, Pi.neg_apply]
        ring
    · -- on a sheet, moving across it
      refine ⟨fun s => (x, w + s, y - (w + s) ^ 2), 2 * w, by fun_prop, by simp [hy],
        mul_ne_zero two_ne_zero h0, ?_⟩
      have hd : HasDerivAt (fun s : ℝ => (w + s) ^ 2 - potential x y) (2 * w) 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).const_add w).pow 2).sub_const _).congr_deriv (by simp)
      refine hd.congr_of_eventuallyEq ?_
      have hc : Continuous fun s : ℝ => (w + s) ^ 2 := by fun_prop
      filter_upwards [(hc.tendsto 0).eventually_le_const (by simpa using hw)] with s hs
      rw [bump_sub_eq hs, sub_add_cancel]

end Canon.SurgeryDiagram
