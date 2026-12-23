/-
The functions of one variable in the collar of a germ of tangles of the bigon.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.SmoothWave

/-!
# The functions of the collar of a germ of tangles of the bigon

The collar `Skein.Bigon.collarArc` of a germ of a tangle of the strip is written with three
functions of one variable: the change of the parameter `Skein.Bigon.collarParam`, the profile
`Skein.Bigon.collarShift` of the shift of an end and the affine map `Skein.Bigon.squeeze`.  This
file has their derivatives, the signs of these and the values which the collar needs.

## Main results

* `Skein.Bigon.hasDerivAt_collarParam`, `Skein.Bigon.deriv_collarParam_nonneg`,
  `Skein.Bigon.deriv_collarParam_pos_of_lt`, `Skein.Bigon.deriv_collarParam_pos_of_mem`: the
  change of the parameter does not decrease; it increases strictly while the strip is not yet
  widened, and always on `(1/8, 7/8)`.
* `Skein.Bigon.collarParam_mem`, `Skein.Bigon.collarParam_le_of_le`,
  `Skein.Bigon.le_collarParam_of_ge`: it maps `[0, 1]` to itself, and once the strip is widened it
  maps `[0, 1/4]` into `[0, δ]` and `[3/4, 1]` into `[1 - δ, 1]`.
* `Skein.Bigon.deriv_collarShift_neg`, `Skein.Bigon.deriv_collarShift_of_ge`: the profile of the
  shift decreases strictly before `1/4` and is constant after it.
* `Skein.Bigon.squeeze_sub_mem_Icc`: the first coordinate of the collar lies in `[0, 1]`.
-/

open scoped ContDiff
open Set Real

noncomputable section

namespace Skein.Bigon

/-! ### The two steps -/

/-- The derivative of the step from `1/8` to `7/8`. -/
theorem hasDerivAt_collarStep (t : ℝ) :
    HasDerivAt collarStep (deriv smoothTransition ((8 * t - 1) / 6) * (4 / 3)) t := by
  have h : HasDerivAt (fun t : ℝ => (8 * t - 1) / 6) (4 / 3) t :=
    ((((hasDerivAt_id' t).const_mul 8).sub_const 1).div_const 6).congr_deriv (by norm_num)
  exact (hasDerivAt_smoothTransition _).comp t h

/-- The derivative of the step from `1/4` to `3/4`. -/
theorem hasDerivAt_collarCore (t : ℝ) :
    HasDerivAt collarCore (deriv smoothTransition (2 * t - 1 / 2) * 2) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) 2 t :=
    (((hasDerivAt_id' t).const_mul 2).sub_const (1 / 2)).congr_deriv (by norm_num)
  exact (hasDerivAt_smoothTransition _).comp t h

/-- The step from `1/8` to `7/8` does not decrease. -/
theorem deriv_collarStep_nonneg (t : ℝ) : 0 ≤ deriv collarStep t := by
  rw [(hasDerivAt_collarStep t).deriv]
  exact mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)

/-- The step from `1/4` to `3/4` does not decrease. -/
theorem deriv_collarCore_nonneg (t : ℝ) : 0 ≤ deriv collarCore t := by
  rw [(hasDerivAt_collarCore t).deriv]
  exact mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num)

/-- The step from `1/8` to `7/8` increases strictly between these two points. -/
theorem deriv_collarStep_pos {t : ℝ} (h : t ∈ Ioo (1 / 8 : ℝ) (7 / 8)) :
    0 < deriv collarStep t := by
  rw [(hasDerivAt_collarStep t).deriv]
  have h0 : (0 : ℝ) < (8 * t - 1) / 6 := by linarith [h.1]
  have h1 : (8 * t - 1) / 6 < 1 := by linarith [h.2]
  exact mul_pos (deriv_smoothTransition_pos h0 h1) (by norm_num)

/-- The step from `1/8` to `7/8` takes its values in `[0, 1]`. -/
theorem collarStep_mem (t : ℝ) : collarStep t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The step from `1/4` to `3/4` takes its values in `[0, 1]`. -/
theorem collarCore_mem (t : ℝ) : collarCore t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The step from `1/4` to `3/4` is `0` up to `1/4`. -/
theorem collarCore_of_le {t : ℝ} (h : t ≤ 1 / 4) : collarCore t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The step from `1/4` to `3/4` is `1` from `3/4` on. -/
theorem collarCore_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : collarCore t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-! ### The change of the parameter -/

/-- A mean of two points of `[0, 1]` with weights in `[0, 1]` lies in `[0, 1]`. -/
private theorem mix_mem_Icc {a x y : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : (1 - a) * x + a * y ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - a := sub_nonneg.2 ha.2
  constructor
  · exact add_nonneg (mul_nonneg h1 hx.1) (mul_nonneg ha.1 hy.1)
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 h1, mul_le_mul_of_nonneg_left hy.2 ha.1]

/-- The derivative of the change of the parameter. -/
theorem hasDerivAt_collarParam (δ θ t : ℝ) :
    HasDerivAt (collarParam δ θ)
      ((1 - smoothTransition (2 * θ)) + smoothTransition (2 * θ) *
        (δ * ((1 - smoothTransition (2 * θ - 1)) +
          smoothTransition (2 * θ - 1) * deriv collarStep t) + (1 - δ) * deriv collarCore t))
      t := by
  have hid := hasDerivAt_id' t
  have hs : HasDerivAt collarStep (deriv collarStep t) t := by
    rw [(hasDerivAt_collarStep t).deriv]; exact hasDerivAt_collarStep t
  have hc : HasDerivAt collarCore (deriv collarCore t) t := by
    rw [(hasDerivAt_collarCore t).deriv]; exact hasDerivAt_collarCore t
  exact ((hid.const_mul (1 - smoothTransition (2 * θ))).add
    (((((hid.const_mul (1 - smoothTransition (2 * θ - 1))).add
      (hs.const_mul (smoothTransition (2 * θ - 1)))).const_mul δ).add
        (hc.const_mul (1 - δ))).const_mul (smoothTransition (2 * θ)))).congr_deriv (by ring)

/-- The change of the parameter does not decrease. -/
theorem deriv_collarParam_nonneg {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (θ t : ℝ) :
    0 ≤ deriv (collarParam δ θ) t := by
  rw [(hasDerivAt_collarParam δ θ t).deriv]
  have hμ0 := smoothTransition.nonneg (2 * θ)
  have hμ1 := smoothTransition.le_one (2 * θ)
  have hϑ0 := smoothTransition.nonneg (2 * θ - 1)
  have hϑ1 := smoothTransition.le_one (2 * θ - 1)
  have hs := deriv_collarStep_nonneg t
  have hc := deriv_collarCore_nonneg t
  exact add_nonneg (sub_nonneg.2 hμ1) (mul_nonneg hμ0 (add_nonneg
    (mul_nonneg hδ.1 (add_nonneg (sub_nonneg.2 hϑ1) (mul_nonneg hϑ0 hs)))
    (mul_nonneg (sub_nonneg.2 hδ.2) hc)))

/-- Before the time `1` the change of the parameter increases strictly. -/
theorem deriv_collarParam_pos_of_lt {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {θ : ℝ} (hθ : θ < 1)
    (t : ℝ) : 0 < deriv (collarParam δ θ) t := by
  rw [(hasDerivAt_collarParam δ θ t).deriv]
  have hμ0 := smoothTransition.nonneg (2 * θ)
  have hμ1 := smoothTransition.le_one (2 * θ)
  have hϑ0 := smoothTransition.nonneg (2 * θ - 1)
  have hϑ1 : smoothTransition (2 * θ - 1) < 1 := smoothTransition.lt_one_of_lt_one (by linarith)
  have hs := deriv_collarStep_nonneg t
  have hc := deriv_collarCore_nonneg t
  have h2 : 0 < δ * ((1 - smoothTransition (2 * θ - 1)) +
      smoothTransition (2 * θ - 1) * deriv collarStep t) + (1 - δ) * deriv collarCore t :=
    add_pos_of_pos_of_nonneg (mul_pos hδ.1 (add_pos_of_pos_of_nonneg (sub_pos.2 hϑ1)
      (mul_nonneg hϑ0 hs))) (mul_nonneg (sub_nonneg.2 hδ.2) hc)
  rcases hμ0.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hμ1) (mul_pos h h2)
  · rw [← h]; norm_num

/-- The change of the parameter increases strictly on `(1/8, 7/8)`. -/
theorem deriv_collarParam_pos_of_mem {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (1 / 8 : ℝ) (7 / 8)) : 0 < deriv (collarParam δ θ) t := by
  rw [(hasDerivAt_collarParam δ θ t).deriv]
  have hμ0 := smoothTransition.nonneg (2 * θ)
  have hμ1 := smoothTransition.le_one (2 * θ)
  have hϑ0 := smoothTransition.nonneg (2 * θ - 1)
  have hϑ1 := smoothTransition.le_one (2 * θ - 1)
  have hs := deriv_collarStep_pos ht
  have hc := deriv_collarCore_nonneg t
  have h1 : 0 < (1 - smoothTransition (2 * θ - 1)) +
      smoothTransition (2 * θ - 1) * deriv collarStep t := by
    rcases hϑ1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg hϑ0 hs.le)
    · rw [h]; simpa using hs
  have h2 : 0 < δ * ((1 - smoothTransition (2 * θ - 1)) +
      smoothTransition (2 * θ - 1) * deriv collarStep t) + (1 - δ) * deriv collarCore t :=
    add_pos_of_pos_of_nonneg (mul_pos hδ.1 h1) (mul_nonneg (sub_nonneg.2 hδ.2) hc)
  rcases hμ0.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hμ1) (mul_pos h h2)
  · rw [← h]; norm_num

/-- The change of the parameter maps `[0, 1]` to itself. -/
theorem collarParam_mem {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : collarParam δ θ t ∈ Icc (0 : ℝ) 1 := by
  have hμ : smoothTransition (2 * θ) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hϑ : smoothTransition (2 * θ - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 := mix_mem_Icc hϑ ht (collarStep_mem t)
  have h2 := mix_mem_Icc hδ (collarCore_mem t) h1
  have h3 := mix_mem_Icc hμ ht h2
  have h4 : collarParam δ θ t = (1 - smoothTransition (2 * θ)) * t + smoothTransition (2 * θ) *
      ((1 - δ) * collarCore t + δ * ((1 - smoothTransition (2 * θ - 1)) * t +
        smoothTransition (2 * θ - 1) * collarStep t)) := by
    unfold collarParam; ring
  rw [h4]
  exact h3

/-- Once the strip is widened, the change of the parameter maps `[0, 1/4]` into `[0, δ]`. -/
theorem collarParam_le_of_le {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : 1 / 2 ≤ θ) {t : ℝ}
    (h0 : 0 ≤ t) (ht : t ≤ 1 / 4) : collarParam δ θ t ≤ δ := by
  have hϑ : smoothTransition (2 * θ - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h1 := mix_mem_Icc hϑ (⟨h0, by linarith⟩ : t ∈ Icc (0 : ℝ) 1) (collarStep_mem t)
  unfold collarParam
  rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * θ by linarith), collarCore_of_le ht]
  nlinarith [mul_le_mul_of_nonneg_left h1.2 hδ.1]

/-- Once the strip is widened, the change of the parameter maps `[3/4, 1]` into
`[1 - δ, 1]`. -/
theorem le_collarParam_of_ge {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθ : 1 / 2 ≤ θ) {t : ℝ}
    (ht : 3 / 4 ≤ t) (h1 : t ≤ 1) : 1 - δ ≤ collarParam δ θ t := by
  have hϑ : smoothTransition (2 * θ - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have h2 := mix_mem_Icc hϑ (⟨by linarith, h1⟩ : t ∈ Icc (0 : ℝ) 1) (collarStep_mem t)
  unfold collarParam
  rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * θ by linarith), collarCore_of_ge ht]
  nlinarith [mul_nonneg hδ.1 h2.1]

/-! ### The profile of the shift -/

/-- The derivative of the profile of the shift. -/
theorem hasDerivAt_collarShift (t : ℝ) :
    HasDerivAt collarShift (-4 * (1 - smoothTransition (8 * t - 1)) -
      (1 - 4 * t) * (deriv smoothTransition (8 * t - 1) * 8)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 8 * t - 1) 8 t :=
    (((hasDerivAt_id' t).const_mul 8).sub_const 1).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => smoothTransition (8 * t - 1))
      (deriv smoothTransition (8 * t - 1) * 8) t := (hasDerivAt_smoothTransition _).comp t h1
  have h3 : HasDerivAt (fun t : ℝ => 1 - 4 * t) (-4) t :=
    (((hasDerivAt_id' t).const_mul 4).const_sub 1).congr_deriv (by norm_num)
  exact (h3.mul (h2.const_sub 1)).congr_deriv (by ring)

/-- The profile of the shift decreases strictly before `1/4`. -/
theorem deriv_collarShift_neg {t : ℝ} (h : t < 1 / 4) : deriv collarShift t < 0 := by
  rw [(hasDerivAt_collarShift t).deriv]
  have h1 : smoothTransition (8 * t - 1) < 1 := smoothTransition.lt_one_of_lt_one (by linarith)
  have h2 : 0 ≤ (1 - 4 * t) * (deriv smoothTransition (8 * t - 1) * 8) :=
    mul_nonneg (by linarith) (mul_nonneg (deriv_smoothTransition_nonneg _) (by norm_num))
  linarith

/-- The profile of the shift is constant from `1/4` on. -/
theorem deriv_collarShift_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : deriv collarShift t = 0 := by
  rw [(hasDerivAt_collarShift t).deriv,
    smoothTransition.one_of_one_le (show 1 ≤ 8 * t - 1 by linarith),
    deriv_smoothTransition_of_one_le (show 1 ≤ 8 * t - 1 by linarith)]
  ring

/-- The profile of the shift is `0` from `1/4` on. -/
theorem collarShift_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : collarShift t = 0 := by
  unfold collarShift
  rw [smoothTransition.one_of_one_le (show 1 ≤ 8 * t - 1 by linarith)]
  ring

/-- On the half-line of the parameters `t ≥ 0` the profile of the shift has its values in
`[0, 1]`. -/
theorem collarShift_mem {t : ℝ} (h : 0 ≤ t) : collarShift t ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt (1 / 4) t with h4 | h4
  · rw [collarShift_of_ge h4]; exact ⟨le_rfl, zero_le_one⟩
  · have h0 := smoothTransition.nonneg (8 * t - 1)
    have h1 := smoothTransition.le_one (8 * t - 1)
    have h2 : 0 ≤ 1 - 4 * t := by linarith
    have h3 : 1 - 4 * t ≤ 1 := by linarith
    unfold collarShift
    exact ⟨mul_nonneg h2 (sub_nonneg.2 h1), by nlinarith⟩

/-! ### The first coordinate of the collar -/

/-- The first coordinate of the collar of an arc with its two ends on the walls lies in
`[0, 1]`: the shifted arc stays in the widened strip. -/
theorem squeeze_sub_mem_Icc {ϑ x x₀ x₁ t : ℝ} (hϑ : 0 ≤ ϑ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hx₀ : x₀ = 0 ∨ x₀ = 1) (hx₁ : x₁ = 0 ∨ x₁ = 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    squeeze ϑ (x - ϑ * (collarShift t * (1 - 2 * x₀) + collarShift (1 - t) * (1 - 2 * x₁))) ∈
      Icc (0 : ℝ) 1 := by
  have hw : collarShift t * (1 - 2 * x₀) + collarShift (1 - t) * (1 - 2 * x₁) ∈
      Icc (-1 : ℝ) 1 := by
    rcases le_or_gt (1 / 4) t with h | h
    · have h1 := collarShift_mem (sub_nonneg.2 ht.2)
      rw [collarShift_of_ge h]
      rcases hx₁ with rfl | rfl <;> constructor <;> linarith [h1.1, h1.2]
    · have h1 := collarShift_mem ht.1
      rw [collarShift_of_ge (show 1 / 4 ≤ 1 - t by linarith)]
      rcases hx₀ with rfl | rfl <;> constructor <;> linarith [h1.1, h1.2]
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hw.1 hϑ
  have h2 := mul_le_mul_of_nonneg_left hw.2 hϑ
  unfold squeeze
  constructor
  · exact div_nonneg (by linarith [hx.1]) hpos.le
  · rw [div_le_one hpos]; linarith [hx.2]

end Skein.Bigon
