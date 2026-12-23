/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonCollarParam

/-!
# The profile functions of the collar of a germ of a tangle of the strip

The collar of a germ of a tangle of the strip (`Skein.Bigon.collarArc`,
`Skein.Bigon.collarClosed`) is built from functions of one real variable made of
`Real.smoothTransition`: the steps `Skein.Bigon.collarStep` and `Skein.Bigon.collarCore`, the
shift `Skein.Bigon.collarShift`, the change of parameter `Skein.Bigon.collarParam` and the affine
map `Skein.Bigon.squeeze`.  Their derivatives and ranges are in
`Canon/Lemmas/Skein/BigonCollarParam.lean`; this file adds smoothness, the values on the flat
parts, monotonicity and the joint injectivity of the change of parameter and the shift near the
two ends.

## Main results

* `Skein.Bigon.contDiff_collarParam`: the change of parameter is smooth in the width, the time
  and the parameter together.
* `Skein.Bigon.monotone_collarParam`, `Skein.Bigon.strictMono_collarParam_of_lt`,
  `Skein.Bigon.strictMonoOn_collarParam`: it does not decrease; it increases strictly before
  the time `1`, and at all times on `[1/8, 7/8]`.
* `Skein.Bigon.eq_of_collarParam_eq_of_collarShift_eq`,
  `Skein.Bigon.eq_of_collarParam_eq_of_collarShift_one_sub_eq`: near an end the change of
  parameter and the shift determine the parameter.
* `Skein.Bigon.squeeze_mem`, `Skein.Bigon.squeeze_injective`: the affine map carries
  `[-ϑ, 1 + ϑ]` into `[0, 1]` and is injective.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

/-! ### The steps `collarStep` and `collarCore` -/

theorem contDiff_collarStep : ContDiff ℝ ∞ collarStep :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 6)

theorem collarStep_of_le {t : ℝ} (h : t ≤ 1 / 8) : collarStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem collarStep_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : collarStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_collarCore : ContDiff ℝ ∞ collarCore :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-! ### The shift `collarShift` -/

theorem contDiff_collarShift : ContDiff ℝ ∞ collarShift :=
  (contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem collarShift_of_le {t : ℝ} (h : t ≤ 1 / 8) : collarShift t = 1 - 4 * t := by
  rw [collarShift, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

theorem collarShift_pos {t : ℝ} (h : t < 1 / 4) : 0 < collarShift t :=
  mul_pos (by linarith)
    (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith)))

theorem collarShift_lt_half {t : ℝ} (h : 1 / 8 < t) : collarShift t < 1 / 2 := by
  rcases le_or_gt (1 / 4) t with ht | ht
  · rw [collarShift_of_ge ht]
    norm_num
  · have h1 := Real.smoothTransition.nonneg (8 * t - 1)
    have h2 := Real.smoothTransition.le_one (8 * t - 1)
    rw [collarShift]
    nlinarith

theorem strictAntiOn_collarShift : StrictAntiOn collarShift (Iic (1 / 4 : ℝ)) :=
  strictAntiOn_of_deriv_neg (convex_Iic _) contDiff_collarShift.continuous.continuousOn
    fun x hx => by
      rw [interior_Iic] at hx
      exact deriv_collarShift_neg hx

/-- At most one of the two shifts `collarShift t`, `collarShift (1 - t)` is not zero. -/
theorem collarShift_mul_collarShift_one_sub (t : ℝ) :
    collarShift t * collarShift (1 - t) = 0 := by
  rcases le_or_gt (1 / 4) t with ht | ht
  · rw [collarShift_of_ge ht, zero_mul]
  · rw [collarShift_of_ge (by linarith : 1 / 4 ≤ 1 - t), mul_zero]

/-! ### The change of parameter `collarParam` -/

/-- The change of parameter is smooth in the width, the time and the parameter together. -/
theorem contDiff_collarParam :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarParam q.1 q.2.1 q.2.2 := by
  have hδ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition (2 * q.2.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hθ)
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition (2 * q.2.1 - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul hθ).sub contDiff_const)
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarStep q.2.2 := contDiff_collarStep.comp ht
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => collarCore q.2.2 := contDiff_collarCore.comp ht
  exact ((contDiff_const.sub ha).mul ht).add (ha.mul ((hδ.mul
    (((contDiff_const.sub hb).mul ht).add (hb.mul hs))).add ((contDiff_const.sub hδ).mul hc)))

theorem collarParam_zero (δ θ : ℝ) : collarParam δ θ 0 = 0 := by
  rw [collarParam, collarStep_of_le (by norm_num), collarCore_of_le (by norm_num)]
  ring

theorem collarParam_one (δ θ : ℝ) : collarParam δ θ 1 = 1 := by
  rw [collarParam, collarStep_of_ge (by norm_num), collarCore_of_ge (by norm_num)]
  ring

/-- At the time `0` the change of parameter is the identity. -/
theorem collarParam_time_zero (δ t : ℝ) : collarParam δ 0 t = t := by
  rw [collarParam, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl]
  ring

/-- The second half of the time. -/
theorem collarParam_of_half_le (δ : ℝ) {θ : ℝ} (hθ : 1 / 2 ≤ θ) (t : ℝ) :
    collarParam δ θ t = δ * ((1 - Real.smoothTransition (2 * θ - 1)) * t +
      Real.smoothTransition (2 * θ - 1) * collarStep t) + (1 - δ) * collarCore t := by
  rw [collarParam, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * θ)]
  ring

theorem monotone_collarParam {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    Monotone (collarParam δ θ) :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_collarParam δ θ t).differentiableAt)
    (deriv_collarParam_nonneg hδ θ)

theorem strictMonoOn_collarParam {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (θ : ℝ) :
    StrictMonoOn (collarParam δ θ) (Icc (1 / 8 : ℝ) (7 / 8)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hasDerivAt_collarParam δ θ t).continuousAt.continuousWithinAt) fun t ht => by
      rw [interior_Icc] at ht
      exact deriv_collarParam_pos_of_mem hδ θ ht

theorem strictMono_collarParam_of_lt {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {θ : ℝ} (hθ : θ < 1) :
    StrictMono (collarParam δ θ) :=
  strictMono_of_deriv_pos (deriv_collarParam_pos_of_lt hδ hθ)

/-- At the time `1` the change of parameter stalls on `[0, 1/8]`. -/
theorem collarParam_time_one_of_le (δ : ℝ) {t : ℝ} (ht : t ≤ 1 / 8) : collarParam δ 1 t = 0 := by
  rw [collarParam_of_half_le δ (by norm_num), collarStep_of_le ht,
    collarCore_of_le (by linarith), Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- At the time `1` the change of parameter stalls on `[7/8, 1]`. -/
theorem collarParam_time_one_of_ge (δ : ℝ) {t : ℝ} (ht : 7 / 8 ≤ t) : collarParam δ 1 t = 1 := by
  rw [collarParam_of_half_le δ (by norm_num), collarStep_of_ge ht,
    collarCore_of_ge (by linarith), Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- **Joint injectivity at the end `0`.**  On `(-∞, 1/4]` the change of parameter and the
shift, multiplied by the widening `ϑ = smoothTransition (2 θ - 1)`, determine the parameter.
(Before the time `1` the change of parameter is strictly increasing; at the time `1` the
widening is `1` and the shift is strictly decreasing.) -/
theorem eq_of_collarParam_eq_of_collarShift_eq {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (θ : ℝ)
    {t t' : ℝ} (ht : t ≤ 1 / 4) (ht' : t' ≤ 1 / 4)
    (h : collarParam δ θ t = collarParam δ θ t')
    (h' : Real.smoothTransition (2 * θ - 1) * collarShift t =
      Real.smoothTransition (2 * θ - 1) * collarShift t') : t = t' := by
  rcases lt_or_ge θ 1 with hθ | hθ
  · exact (strictMono_collarParam_of_lt hδ hθ).injective h
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * θ - 1), one_mul,
      one_mul] at h'
    exact strictAntiOn_collarShift.injOn ht ht' h'

/-- **Joint injectivity at the end `1`.** -/
theorem eq_of_collarParam_eq_of_collarShift_one_sub_eq {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (θ : ℝ) {t t' : ℝ} (ht : 3 / 4 ≤ t) (ht' : 3 / 4 ≤ t')
    (h : collarParam δ θ t = collarParam δ θ t')
    (h' : Real.smoothTransition (2 * θ - 1) * collarShift (1 - t) =
      Real.smoothTransition (2 * θ - 1) * collarShift (1 - t')) : t = t' := by
  rcases lt_or_ge θ 1 with hθ | hθ
  · exact (strictMono_collarParam_of_lt hδ hθ).injective h
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * θ - 1), one_mul,
      one_mul] at h'
    have h1 := strictAntiOn_collarShift.injOn (show 1 - t ∈ Iic (1 / 4 : ℝ) by
      rw [mem_Iic]
      linarith) (show 1 - t' ∈ Iic (1 / 4 : ℝ) by
      rw [mem_Iic]
      linarith) h'
    linarith

/-! ### The affine map `squeeze` -/

theorem squeeze_zero (x : ℝ) : squeeze 0 x = x := by
  simp [squeeze]

/-- The squeeze carries `[-ϑ, 1 + ϑ]` into `[0, 1]`. -/
theorem squeeze_mem {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {x : ℝ} (hx : x ∈ Icc (-ϑ) (1 + ϑ)) :
    squeeze ϑ x ∈ Icc (0 : ℝ) 1 := by
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  exact ⟨div_nonneg (by linarith [hx.1]) hpos.le, (div_le_one hpos).2 (by linarith [hx.2])⟩

theorem squeeze_injective {ϑ : ℝ} (hϑ : 0 ≤ ϑ) : Function.Injective (squeeze ϑ) := by
  intro x y h
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  have h1 := (div_left_inj' hpos.ne').1 h
  linarith

/-- The squeeze reaches the wall `0` exactly at `-ϑ` and the wall `1` exactly at `1 + ϑ`. -/
theorem squeeze_eq_zero_iff {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {x : ℝ} : squeeze ϑ x = 0 ↔ x = -ϑ := by
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  rw [squeeze, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h hpos.ne'
  · intro h
    exact Or.inl (by linarith)

theorem squeeze_eq_one_iff {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {x : ℝ} : squeeze ϑ x = 1 ↔ x = 1 + ϑ := by
  have hpos : 0 < 1 + 2 * ϑ := by linarith
  rw [squeeze, div_eq_one_iff_eq hpos.ne']
  constructor <;> intro h <;> linarith

end Skein.Bigon
