/-
The profile by which the complement of a surface is stretched onto the cut manifold.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The stretch profile

For `0 < η` the stretch carries `(0, ∞)` increasingly onto `(1, ∞)`, extends to zero with value
one, fixes what is beyond `1 + η`, and is smooth with positive derivative.  Extended oddly it
opens the line at zero to the width `[-1, 1]`.

## Main definitions

* `Sutured.Profile.stretch`, `Sutured.Profile.oddStretch`
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Sutured.Profile

/-- The stretch: linear of small slope from the value one at zero, blended into the identity by
`1 + η`. -/
def stretch (η t : ℝ) : ℝ :=
  (1 - smoothTransition ((t - (1 + η / 2)) / (η / 2))) * (1 + min (η / 4) (1 / 4) * t) +
    smoothTransition ((t - (1 + η / 2)) / (η / 2)) * t

/-- The odd extension of the stretch. -/
def oddStretch (η t : ℝ) : ℝ :=
  if 0 < t then stretch η t else -stretch η (-t)

theorem contDiff_stretch (η : ℝ) : ContDiff ℝ ∞ (stretch η) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => smoothTransition ((t - (1 + η / 2)) / (η / 2)) :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub h).mul (contDiff_const.add (contDiff_const.mul contDiff_id))).add
    (h.mul contDiff_id)

theorem stretch_zero {η : ℝ} (hη : 0 < η) : stretch η 0 = 1 := by
  rw [stretch, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))]
  ring

theorem stretch_of_le {η t : ℝ} (hη : 0 < η) (h : 1 + η ≤ t) : stretch η t = t := by
  rw [stretch, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  ring

/-- The linear part is below the identity where the blending runs. -/
theorem le_of_transition_pos {η t : ℝ} (hη : 0 < η)
    (h : 0 < smoothTransition ((t - (1 + η / 2)) / (η / 2))) :
    1 + min (η / 4) (1 / 4) * t ≤ t := by
  have ht : 1 + η / 2 < t := by
    by_contra hle
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))] at h
    exact h.false
  rcases le_total η 1 with h' | h'
  · rw [min_eq_left (by linarith)]
    nlinarith
  · rw [min_eq_right (by linarith)]
    nlinarith

theorem deriv_stretch_pos {η : ℝ} (hη : 0 < η) (t : ℝ) : 0 < deriv (stretch η) t := by
  set u : ℝ → ℝ := fun t => (t - (1 + η / 2)) / (η / 2) with hu
  set c := min (η / 4) (1 / 4) with hc
  have hcpos : 0 < c := lt_min (by linarith) (by norm_num)
  have hud : HasDerivAt u (1 / (η / 2)) t := ((hasDerivAt_id t).sub_const _).div_const _
  have hd' : HasDerivAt smoothTransition (deriv smoothTransition (u t)) (u t) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have hs := hd'.comp t hud
  have h : HasDerivAt (stretch η)
      (-(deriv smoothTransition (u t) * (1 / (η / 2))) * (1 + c * t) +
          (1 - smoothTransition (u t)) * c +
        (deriv smoothTransition (u t) * (1 / (η / 2)) * t + smoothTransition (u t) * 1)) t :=
    ((hs.const_sub 1).mul (((hasDerivAt_id t).const_mul c).const_add 1 |>.congr_deriv
      (mul_one c))).add (hs.mul (hasDerivAt_id t))
  rw [h.deriv]
  have h0 := smoothTransition.nonneg (u t)
  have h1 := smoothTransition.le_one (u t)
  have hd : 0 ≤ deriv smoothTransition (u t) := smoothTransition.monotone.deriv_nonneg
  have hpos : 0 < (1 - smoothTransition (u t)) * c + smoothTransition (u t) := by
    rcases h1.eq_or_lt with e | e
    · rw [e]; norm_num
    · have := mul_pos (sub_pos.2 e) hcpos
      linarith
  have hmul : 0 ≤ deriv smoothTransition (u t) * (1 / (η / 2)) * (t - (1 + c * t)) := by
    rcases h0.eq_or_lt with e | e
    · have hz : u t ≤ 0 := by
        by_contra hp
        exact (smoothTransition.pos_of_pos (not_le.1 hp)).ne e
      have hder : deriv smoothTransition (u t) = 0 := by
        refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
        rw [smoothTransition.zero_of_nonpos hz]
        exact smoothTransition.nonneg y
      simp [hder]
    · exact mul_nonneg (mul_nonneg hd (by positivity))
        (sub_nonneg.2 (le_of_transition_pos hη e))
  linarith

theorem strictMono_stretch {η : ℝ} (hη : 0 < η) : StrictMono (stretch η) :=
  strictMono_of_deriv_pos (deriv_stretch_pos hη)

theorem one_lt_stretch {η t : ℝ} (hη : 0 < η) (ht : 0 < t) : 1 < stretch η t := by
  simpa [stretch_zero hη] using strictMono_stretch hη ht

theorem stretch_le {η t : ℝ} (hη : 0 < η) (ht : t ≤ 1 + η) : stretch η t ≤ 1 + η := by
  conv_rhs => rw [← stretch_of_le hη le_rfl]
  exact (strictMono_stretch hη).monotone ht

theorem surjOn_stretch {η : ℝ} (hη : 0 < η) : SurjOn (stretch η) (Ioi 0) (Ioi 1) := by
  intro y (hy : 1 < y)
  obtain ⟨t, ⟨ht, -⟩, hty⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ max y (1 + η) from
      le_trans (by linarith) (le_max_left _ _)) (contDiff_stretch η).continuous.continuousOn
    (show y ∈ Icc (stretch η 0) (stretch η (max y (1 + η))) by
      rw [stretch_zero hη, stretch_of_le hη (le_max_right _ _)]
      exact ⟨hy.le, le_max_left _ _⟩)
  refine ⟨t, lt_of_le_of_ne ht fun h => hy.ne ?_, hty⟩
  rw [← hty, ← h, stretch_zero hη]

theorem oddStretch_of_pos {η t : ℝ} (ht : 0 < t) : oddStretch η t = stretch η t := if_pos ht

theorem oddStretch_of_neg {η t : ℝ} (ht : t < 0) : oddStretch η t = -stretch η (-t) :=
  if_neg ht.le.not_gt

theorem one_lt_abs_oddStretch {η t : ℝ} (hη : 0 < η) (ht : t ≠ 0) :
    1 < |oddStretch η t| ∧ (0 < oddStretch η t ↔ 0 < t) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have h1 := one_lt_stretch hη (neg_pos.2 h)
    rw [oddStretch_of_neg h, abs_neg, abs_of_pos (by linarith)]
    exact ⟨h1, ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩⟩
  · have h1 := one_lt_stretch hη h
    rw [oddStretch_of_pos h, abs_of_pos (by linarith)]
    exact ⟨h1, ⟨fun _ => h, fun _ => by linarith⟩⟩

theorem oddStretch_of_le_abs {η t : ℝ} (hη : 0 < η) (h : 1 + η ≤ |t|) : oddStretch η t = t := by
  rcases le_abs.1 h with h | h
  · rw [oddStretch_of_pos (by linarith), stretch_of_le hη h]
  · rw [oddStretch_of_neg (by linarith), stretch_of_le hη h, neg_neg]

theorem contDiffAt_oddStretch {η t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (oddStretch η) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ((contDiff_stretch η).comp contDiff_neg).neg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs using oddStretch_of_neg hs
  · refine (contDiff_stretch η).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs using oddStretch_of_pos hs

theorem deriv_oddStretch_pos {η t : ℝ} (hη : 0 < η) (ht : t ≠ 0) :
    0 < deriv (oddStretch η) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hd := ((((contDiff_stretch η).differentiable (by simp) (-t)).hasDerivAt).comp t
      (hasDerivAt_neg t)).neg
    have he : oddStretch η =ᶠ[𝓝 t] fun s => -stretch η (-s) := by
      filter_upwards [gt_mem_nhds h] with s hs using oddStretch_of_neg hs
    rw [(hd.congr_of_eventuallyEq he).deriv]
    simpa using deriv_stretch_pos hη (-t)
  · have he : oddStretch η =ᶠ[𝓝 t] stretch η := by
      filter_upwards [lt_mem_nhds h] with s hs using oddStretch_of_pos hs
    rw [he.deriv_eq]
    exact deriv_stretch_pos hη t

theorem injOn_oddStretch {η : ℝ} (hη : 0 < η) : InjOn (oddStretch η) {0}ᶜ := by
  intro a ha b hb h
  obtain ⟨-, hsa⟩ := one_lt_abs_oddStretch hη ha
  obtain ⟨-, hsb⟩ := one_lt_abs_oddStretch hη hb
  rcases lt_or_gt_of_ne ha with a' | a' <;> rcases lt_or_gt_of_ne hb with b' | b'
  · rw [oddStretch_of_neg a', oddStretch_of_neg b'] at h
    linarith [(strictMono_stretch hη).injective (neg_injective h)]
  · linarith [hsa.1 (by rw [h]; exact hsb.2 b')]
  · linarith [hsb.1 (by rw [← h]; exact hsa.2 a')]
  · rw [oddStretch_of_pos a', oddStretch_of_pos b'] at h
    exact (strictMono_stretch hη).injective h

theorem surjOn_oddStretch {η : ℝ} (hη : 0 < η) {y : ℝ} (hy : 1 < |y|) :
    ∃ t, t ≠ 0 ∧ oddStretch η t = y := by
  rcases lt_abs.1 hy with h | h
  · obtain ⟨t, (ht : 0 < t), rfl⟩ := surjOn_stretch hη h
    exact ⟨t, ht.ne', oddStretch_of_pos ht⟩
  · obtain ⟨t, (ht : 0 < t), e⟩ := surjOn_stretch hη h
    refine ⟨-t, neg_ne_zero.2 ht.ne', ?_⟩
    rw [oddStretch_of_neg (neg_lt_zero.2 ht), neg_neg, e, neg_neg]

/-- Inside width `1 + η` the stretch stays inside. -/
theorem abs_oddStretch_le {η t : ℝ} (hη : 0 < η) (ht : t ≠ 0) (h : |t| ≤ 1 + η) :
    |oddStretch η t| ≤ 1 + η := by
  rcases lt_or_gt_of_ne ht with h' | h'
  · rw [oddStretch_of_neg h', abs_neg, abs_of_pos (by linarith [one_lt_stretch hη (neg_pos.2 h')])]
    exact stretch_le hη ((neg_le_abs t).trans h)
  · rw [oddStretch_of_pos h', abs_of_pos (by linarith [one_lt_stretch hη h'])]
    exact stretch_le hη ((le_abs_self t).trans h)

end Sutured.Profile
