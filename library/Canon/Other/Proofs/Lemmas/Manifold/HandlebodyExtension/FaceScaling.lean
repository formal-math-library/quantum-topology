import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Stretching a cone over a disc into a cone with a cylinder on it

Scaling along rays in the coordinates of a cone over the unit disc carries the square cone
`{(z, t) | ‖z‖ ≤ 1, t ≤ 1}` onto `{(z, t) | ‖z‖ ≤ 1, t ≤ 2}` and fixes the points over the rim.

## Main definitions

* `faceScale`, `faceUnscale`: the two inverse scalings.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The stretched point. -/
def faceScale (a : E2 × ℝ) : E2 × ℝ := (max ‖a.1‖ a.2 / max ‖a.1‖ (a.2 / 2)) • a

/-- The shrunk point. -/
def faceUnscale (a : E2 × ℝ) : E2 × ℝ := (max ‖a.1‖ (a.2 / 2) / max ‖a.1‖ a.2) • a

theorem max_pos_of_ne_zero {a : E2 × ℝ} (ha : 0 ≤ a.2) (h : a ≠ 0) :
    0 < max ‖a.1‖ (a.2 / 2) := by
  rcases ha.lt_or_eq with h2 | h2
  · exact lt_max_of_lt_right (half_pos h2)
  · exact lt_max_of_lt_left (norm_pos_iff.2 fun h1 => h (Prod.ext h1 h2.symm))

theorem scaleFactor_mem (a : E2 × ℝ) :
    max ‖a.1‖ a.2 / max ‖a.1‖ (a.2 / 2) ∈ Icc (0 : ℝ) 2 := by
  have hn := norm_nonneg a.1
  refine ⟨div_nonneg (hn.trans (le_max_left _ _)) (hn.trans (le_max_left _ _)), ?_⟩
  refine div_le_of_le_mul₀ (hn.trans (le_max_left _ _)) zero_le_two ?_
  rw [mul_max_of_nonneg _ _ zero_le_two]
  exact max_le_max (by linarith) (by linarith)

theorem faceUnscale_faceScale {a : E2 × ℝ} (ha : 0 ≤ a.2) : faceUnscale (faceScale a) = a := by
  by_cases h : a = 0
  · simp [h, faceScale, faceUnscale]
  have hp := max_pos_of_ne_zero ha h
  have hp' : 0 < max ‖a.1‖ a.2 := hp.trans_le (max_le_max le_rfl (by linarith))
  set c := max ‖a.1‖ a.2 / max ‖a.1‖ (a.2 / 2) with hc
  have hc0 : 0 < c := div_pos hp' hp
  simp only [faceScale, faceUnscale, ← hc, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc0, smul_eq_mul, mul_div_assoc, ← mul_max_of_nonneg _ _ hc0.le,
    mul_div_mul_left _ _ hc0.ne', smul_smul]
  rw [hc, div_mul_div_cancel₀ hp'.ne', div_self hp.ne', one_smul]

theorem faceScale_faceUnscale {a : E2 × ℝ} (ha : 0 ≤ a.2) : faceScale (faceUnscale a) = a := by
  by_cases h : a = 0
  · simp [h, faceScale, faceUnscale]
  have hp := max_pos_of_ne_zero ha h
  have hp' : 0 < max ‖a.1‖ a.2 := hp.trans_le (max_le_max le_rfl (by linarith))
  set c := max ‖a.1‖ (a.2 / 2) / max ‖a.1‖ a.2 with hc
  have hc0 : 0 < c := div_pos hp hp'
  simp only [faceScale, faceUnscale, ← hc, Prod.smul_fst, Prod.smul_snd, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc0, smul_eq_mul, mul_div_assoc, ← mul_max_of_nonneg _ _ hc0.le,
    mul_div_mul_left _ _ hc0.ne', smul_smul]
  rw [hc, div_mul_div_cancel₀ hp.ne', div_self hp'.ne', one_smul]

theorem faceScale_mem {a : E2 × ℝ} (ha : a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) :
    faceScale a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 2 := by
  obtain ⟨hz, ht0, ht1⟩ := ha
  rw [mem_closedBall_zero_iff] at hz
  have hc := scaleFactor_mem a
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_, ?_⟩
  · rw [faceScale, Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1,
      div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ ((norm_nonneg _).trans (le_max_left _ _)) zero_le_one ?_
    rw [one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (max_le hz ht1)).trans (le_max_left _ _)
  · exact mul_nonneg hc.1 ht0
  · exact (mul_le_mul hc.2 ht1 ht0 zero_le_two).trans_eq (mul_one 2)

theorem faceUnscale_mem {a : E2 × ℝ} (ha : a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 2) :
    faceUnscale a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨hz, ht0, ht2⟩ := ha
  rw [mem_closedBall_zero_iff] at hz
  have hn := norm_nonneg a.1
  have hm := hn.trans (le_max_left ‖a.1‖ a.2)
  have hm2 := hn.trans (le_max_left ‖a.1‖ (a.2 / 2))
  refine ⟨mem_closedBall_zero_iff.2 ?_, mul_nonneg (div_nonneg hm2 hm) ht0, ?_⟩
  · rw [faceUnscale, Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm2 hm),
      div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ hm zero_le_one ?_
    rw [one_mul]
    exact (mul_le_of_le_one_left hn (max_le hz (by linarith))).trans (le_max_left _ _)
  · change max ‖a.1‖ (a.2 / 2) / max ‖a.1‖ a.2 * a.2 ≤ 1
    rw [div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ hm zero_le_one ?_
    rw [one_mul]
    exact (mul_le_of_le_one_left ht0 (max_le hz (by linarith))).trans (le_max_right _ _)

theorem continuousOn_faceScale : ContinuousOn faceScale {a | 0 ≤ a.2} := by
  intro a ha
  by_cases h : a = 0
  · subst h
    have h0 : faceScale (0 : E2 × ℝ) = 0 := smul_zero _
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun v => 2 * ‖v‖)
      (eventually_nhdsWithin_of_forall fun v _ => ?_) ?_
    · rw [faceScale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (scaleFactor_mem v).1]
      exact mul_le_mul_of_nonneg_right (scaleFactor_mem v).2 (norm_nonneg _)
    · simpa using ((continuous_norm.const_mul (2 : ℝ)).tendsto (0 : E2 × ℝ)).mono_left
        nhdsWithin_le_nhds
  · exact ((((by fun_prop : Continuous fun v : E2 × ℝ => max ‖v.1‖ v.2).continuousAt).div
      (by fun_prop : Continuous fun v : E2 × ℝ => max ‖v.1‖ (v.2 / 2)).continuousAt
      (max_pos_of_ne_zero ha h).ne').smul continuousAt_id).continuousWithinAt

/-- On the rim the scaling does nothing. -/
theorem faceScale_of_norm_eq_one {a : E2 × ℝ} (hz : ‖a.1‖ = 1) (ht : a.2 ∈ Icc (0 : ℝ) 1) :
    faceScale a = a := by
  rw [faceScale, hz, max_eq_left ht.2, max_eq_left (by linarith [ht.2]), div_one, one_smul]

/-- The bottom is fixed. -/
theorem faceScale_snd_eq_zero_iff {a : E2 × ℝ} (ha : 0 ≤ a.2) :
    (faceScale a).2 = 0 ↔ a.2 = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [faceScale, h]⟩
  by_contra hne
  refine (mul_pos (div_pos ?_ (max_pos_of_ne_zero ha fun e => hne (by simp [e])))
    (ha.lt_of_ne' hne)).ne' h
  exact lt_max_of_lt_right (ha.lt_of_ne' hne)

/-- A point over the face goes to the wall beside it, as far out as it was from the rim. -/
theorem faceScale_one {z : E2} (h : 1 / 2 ≤ ‖z‖) (h1 : ‖z‖ ≤ 1) :
    faceScale (z, 1) = (‖z‖⁻¹ • z, ‖z‖⁻¹) := by
  show (max ‖z‖ 1 / max ‖z‖ (1 / 2)) • (z, (1 : ℝ)) = _
  rw [max_eq_right h1, max_eq_left h, Prod.smul_mk, smul_eq_mul, mul_one, one_div]

/-- The inner half of the face goes to the far end. -/
theorem faceScale_half {z : E2} (h : ‖z‖ ≤ 1) : faceScale ((1 / 2 : ℝ) • z, 1) = (z, 2) := by
  have hz : ‖(1 / 2 : ℝ) • z‖ = ‖z‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
  rw [faceScale, hz, max_eq_right (by linarith), max_eq_right (by linarith)]
  simp [smul_smul]

/-- The wall beside the far part comes from the outer half of the face. -/
theorem faceUnscale_of_norm_eq_one {a : E2 × ℝ} (hz : ‖a.1‖ = 1) (ht : a.2 ∈ Icc (1 : ℝ) 2) :
    faceUnscale a = (a.2⁻¹ • a.1, 1) := by
  rw [faceUnscale, hz, max_eq_left (by linarith [ht.2]), max_eq_right ht.1, one_div]
  exact Prod.ext rfl (inv_mul_cancel₀ (by linarith [ht.1] : a.2 ≠ 0))

end Canon
