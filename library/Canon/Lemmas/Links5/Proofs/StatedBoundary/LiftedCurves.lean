/-
The curves of an exchange of states in a slot.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.Skein.CapProfile
import Canon.Other.Proofs.Lemmas.Skein.Bigon.BlendTurn

/-!
# The curves of an exchange of states

In a slot the two strands of the standard picture of an exchange of states are graphs, and the
standard cap is a turnback.  One side is lifted near the far side of the slot, where the two strands
would be at the same height.

## Main definitions

* `Links5.strandHeight`, `Links5.capHeight`: the heights of the strands and of the cap.

## Main results

* `Links5.isGraphPair_strandHeight`, `Links5.isUShape_cap`, `Links5.cap_eq_far`
-/

open Set Skein
open Canon.Skein.Bigon (IsGraphPair IsUShape farX farY lateRamp slantHeight)
open scoped ContDiff

noncomputable section

namespace Links5

/-! ### The strands -/

/-- The heights of the two strands in the slot. -/
def strandHeight (κ : ℝ → ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => 1 / 3 + Real.smoothTransition (1 - κ t) / 3 + lateRamp t / 6, fun _ => 1 / 3]

variable {κ : ℝ → ℝ} {t : ℝ}

theorem strandHeight_zero (h : κ 0 = 0) : strandHeight κ 0 0 = 2 / 3 := by
  show 1 / 3 + Real.smoothTransition (1 - κ 0) / 3 + lateRamp 0 / 6 = 2 / 3
  rw [h, sub_zero, Real.smoothTransition.one_of_one_le le_rfl,
    Canon.Skein.Bigon.lateRamp_of_le (by norm_num)]
  norm_num

/-- Near the far side of the slot the heights are constant. -/
theorem strandHeight_of_le (ht : 7 / 8 ≤ t) (h : 1 ≤ κ t) (i : Fin 2) :
    strandHeight κ i t = ![1 / 2, 1 / 3] i := by
  fin_cases i
  · show 1 / 3 + Real.smoothTransition (1 - κ t) / 3 + Real.smoothTransition (8 * t - 6) / 6 = 1 / 2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rfl

/-- **The two strands** are graphs. -/
theorem isGraphPair_strandHeight (hκ : ContDiff ℝ ∞ κ) (h₀ : κ 0 = 0) (h₁ : 1 ≤ κ 1) :
    IsGraphPair (1 / 2) (1 / 3) ![fun _ => -(1 / 4), fun _ => 1 / 4] (strandHeight κ) := by
  have hs := fun t => Real.smoothTransition.nonneg t
  have hs' := fun t => Real.smoothTransition.le_one t
  have h := Real.smoothTransition.contDiff (n := ⊤)
  refine ⟨fun i => ?_, fun i t ht => ?_, fun t _ => ⟨rfl, rfl⟩, fun i t _ => ?_, ?_, ?_,
    fun t _ => .inl (by norm_num)⟩
  · fin_cases i
    · exact ⟨contDiff_const, (contDiff_const.add ((h.comp (contDiff_const.sub hκ)).div_const 3)).add
        ((h.comp (by fun_prop)).div_const 6)⟩
    · exact ⟨contDiff_const, contDiff_const⟩
  · fin_cases i
    · show 1 / 3 + Real.smoothTransition (1 - κ t) / 3 + lateRamp t / 6 ∈ _
      rw [Canon.Skein.Bigon.lateRamp_of_le ht.2]
      exact ⟨by linarith [hs (1 - κ t)], by linarith [hs' (1 - κ t)]⟩
    · exact ⟨by norm_num [strandHeight], by norm_num [strandHeight]⟩
  · fin_cases i
    · show 1 / 3 + Real.smoothTransition (1 - κ t) / 3 + Real.smoothTransition (8 * t - 6) / 6 ∈ _
      exact ⟨by linarith [hs (1 - κ t), hs (8 * t - 6)],
        by linarith [hs' (1 - κ t), hs' (8 * t - 6)]⟩
    · exact ⟨by norm_num [strandHeight], by norm_num [strandHeight]⟩
  · rw [strandHeight_zero h₀]
    show (2 / 3 : ℝ) ≠ 1 / 3
    norm_num
  · exact ⟨strandHeight_of_le (by norm_num) h₁ 0, strandHeight_of_le (by norm_num) h₁ 1⟩

/-! ### The cap -/

/-- The derivative of the standard cap across the boundary coordinate. -/
theorem sqrt_mul_deriv_capCoord {q : ℝ} (hq : q ≠ 0) :
    √(capSlope (q ^ 2)) * deriv capCoord q = 2 * deriv Real.smoothTransition (1 / 2 - q ^ 2) := by
  have h1 : HasDerivAt (fun q => capCoord q ^ 2) (2 * capCoord q * deriv capCoord q) q := by
    simpa using ((contDiff_capCoord.differentiable (by simp)) q).hasDerivAt.fun_pow 2
  have h2 : HasDerivAt (fun q : ℝ => capProfile (q ^ 2))
      (2 * deriv Real.smoothTransition (1 / 2 - q ^ 2) * (2 * q)) q := by
    have hd := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp))
      (1 / 2 - q ^ 2)).hasDerivAt.comp q ((hasDerivAt_pow 2 q).const_sub (1 / 2))
    exact ((hd.const_mul 2).const_sub 1).congr_deriv (by norm_num; ring)
  have h3 : 2 * capCoord q * deriv capCoord q =
      2 * deriv Real.smoothTransition (1 / 2 - q ^ 2) * (2 * q) :=
    h1.unique (by simpa only [capCoord_sq] using h2)
  have h4 : capCoord q = q * √(capSlope (q ^ 2)) := rfl
  rw [h4] at h3
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hq) (by linear_combination h3)

theorem deriv_capCoord_nonneg (q : ℝ) : 0 ≤ deriv capCoord q := by
  by_cases hq : q = 0
  · rw [hq, deriv_capCoord_zero]
    norm_num
  · have h := sqrt_mul_deriv_capCoord hq
    have h0 : 0 ≤ deriv Real.smoothTransition (1 / 2 - q ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    rw [← mul_nonneg_iff_of_pos_left (Real.sqrt_pos.2 (capSlope_pos (q ^ 2))), h]
    exact mul_nonneg zero_le_two h0

theorem deriv_capCoord_pos {q : ℝ} (h2 : q ^ 2 < 1 / 2) : 0 < deriv capCoord q := by
  by_cases hq : q = 0
  · rw [hq, deriv_capCoord_zero]
    norm_num
  · have h := sqrt_mul_deriv_capCoord hq
    have h0 := FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos
      (t := 1 / 2 - q ^ 2) (by linarith) (by nlinarith [sq_nonneg q])
    rw [← mul_pos_iff_of_pos_left (Real.sqrt_pos.2 (capSlope_pos (q ^ 2))), h]
    exact mul_pos two_pos h0

/-- **The cap** is a turnback, whatever its heights. -/
theorem isUShape_cap_of_height {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, ζ s ∈ Ioo (0 : ℝ) 1) :
    IsUShape (1 / 192) 1 1 (fun s => (1 + 255 * s ^ 2) / 256)
      (fun s => capCoord (√(7 / 8) * s) / 4) ζ := by
  have h78 : 0 < √(7 / 8 : ℝ) := by positivity
  have dξ : ∀ s : ℝ, deriv (fun s : ℝ => (1 + 255 * s ^ 2) / 256) s = 255 / 128 * s := fun s =>
    ((((hasDerivAt_pow 2 s).const_mul 255).const_add 1).div_const 256).deriv.trans
      (by norm_num; ring)
  have dη : ∀ s : ℝ, deriv (fun s => capCoord (√(7 / 8) * s) / 4) s =
      √(7 / 8) / 4 * deriv capCoord (√(7 / 8) * s) := fun s =>
    ((((contDiff_capCoord.differentiable (by simp)) (√(7 / 8) * s)).hasDerivAt.comp s
      ((hasDerivAt_id' s).const_mul _)).div_const 4).deriv.trans (by ring)
  refine ⟨⟨by fun_prop, (contDiff_capCoord.comp (by fun_prop)).div_const 4, hζ⟩, by norm_num,
    fun s hs => ⟨by positivity, ?_⟩, h, fun s _ => ?_, fun s hs => ?_, fun s _ hs => ?_⟩
  · have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    linarith
  · rw [dη]
    exact mul_nonneg (by positivity) (deriv_capCoord_nonneg _)
  · rw [dη]
    refine mul_pos (by positivity) (deriv_capCoord_pos ?_)
    have h2 : s ^ 2 ≤ (1 / 192) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (a := 1 / 192) (by norm_num)])
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  · have h0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [dξ]
    have := mul_self_pos.2 h0
    linarith

/-- The height of the cap in the slot. -/
def capHeight (s : ℝ) : ℝ :=
  1 / 3 + lateRamp ((1 + 255 * s ^ 2) / 256) * Real.smoothTransition (-capCoord (√(7 / 8) * s)) / 6

theorem isUShape_cap : IsUShape (1 / 192) 1 1 (fun s => (1 + 255 * s ^ 2) / 256)
    (fun s => capCoord (√(7 / 8) * s) / 4) capHeight := by
  have h := Real.smoothTransition.contDiff (n := ⊤)
  refine isUShape_cap_of_height (contDiff_const.add (((h.comp (by fun_prop)).mul
    (h.comp (contDiff_capCoord.comp (by fun_prop)).neg)).div_const 6)) fun s _ => ?_
  have h1 := Real.smoothTransition.nonneg (8 * ((1 + 255 * s ^ 2) / 256) - 6)
  have h2 := Real.smoothTransition.le_one (8 * ((1 + 255 * s ^ 2) / 256) - 6)
  have h3 := Real.smoothTransition.nonneg (-capCoord (√(7 / 8) * s))
  have h4 := Real.smoothTransition.le_one (-capCoord (√(7 / 8) * s))
  have h5 := mul_nonneg h1 h3
  have h6 := mul_le_one₀ h2 h3 h4
  rw [capHeight, lateRamp]
  exact ⟨by linarith, by linarith⟩

/-- Near its ends the cap is the standard turnback. -/
theorem cap_eq_far {s : ℝ} (h : 31 / 32 ≤ |s|) :
    (1 + 255 * s ^ 2) / 256 = farX s ∧ capCoord (√(7 / 8) * s) / 4 = farY s ∧
      capHeight s = slantHeight (1 / 2) (1 / 3) (farX s) (farY s) := by
  obtain ⟨k1, -⟩ := Canon.Skein.Bigon.farScale_bounds
  have h2 : (31 / 32 : ℝ) ^ 2 ≤ s ^ 2 :=
    sq_le_sq.2 (by rwa [abs_of_pos (a := 31 / 32) (by norm_num)])
  have hx : (1 + 255 * s ^ 2) / 256 = farX s := by
    rw [farX, Canon.Skein.Bigon.turnX_of_ge, mul_pow, Canon.Skein.Bigon.farScale,
      Real.sq_sqrt (by norm_num), add_comm]
    rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith
  have hr : lateRamp (farX s) = 1 := Real.smoothTransition.one_of_one_le (by rw [← hx]; linarith)
  have hq : 1 / 2 ≤ (√(7 / 8) * s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have h78 : 0 < √(7 / 8 : ℝ) := by positivity
  refine ⟨hx, ?_⟩
  rw [capHeight, hx, hr, slantHeight, hr]
  rcases le_abs.1 h with h | h
  · rw [capCoord_eq_one (mul_pos h78 (by linarith)) hq,
      Canon.Skein.Bigon.farY_of_ge (by linarith), Canon.Skein.Bigon.rightHeight_top,
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  · rw [capCoord_eq_neg_one (mul_neg_of_pos_of_neg h78 (by linarith)) hq,
      Canon.Skein.Bigon.farY_of_le (by linarith), Canon.Skein.Bigon.rightHeight_bot,
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num

end Links5
