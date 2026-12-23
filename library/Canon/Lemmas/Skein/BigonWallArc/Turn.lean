/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonWallArc.CollarPicture
import Canon.Lemmas.Skein.BigonCollarParam

/-!
# The collar of a finger is a turn

The collar, at the time `1`, of the finger `Skein.Bigon.wallFinger e₀ e₁ xt d` at a wall of the
thickened strip is sent by `Skein.Bigon.boxMap` onto the part in the unit box of the turn
`Skein.Bigon.turn e₀ e₁ ((xt + 1) / 3) (d / 3)` between the legs over the two points of the wall
of the finger, and its framing vectors in the box point towards the viewer.

With `τ = 2 - 4 * collarParam δ 1 t` the point of the parameter `t` of the collar is the point
of the turn of the parameter `Skein.Bigon.fingerTurn d δ t`, whose square is
`τ² + (collarShift t + collarShift (1 - t)) / |d|` and whose sign is the sign of `τ`: where no
end is shifted this is `τ`, and where an end is shifted the point is on a leg.

The image of a point of the collar of any arc is a point of a leg
(`Skein.Bigon.boxMap_collarArc`), so what is proved here is the identity of the levels.

## Main results

* `Skein.Bigon.boxMap_collarArc_wallFinger`: the point of the turn.
* `Skein.Bigon.germFraming_collar_wallFinger`: the collar of a finger is the turn in the box.
-/

open Set

noncomputable section

namespace Skein.Bigon

/-! ### The parameter on the turn -/

/-- The parameter on the turn of the point of the parameter `t` of the collar of width `δ` of a
finger of coefficient `d`: with `τ = 2 - 4 * collarParam δ 1 t`, the number of the sign of `τ`
whose square is `τ² + (collarShift t + collarShift (1 - t)) / |d|`. -/
def fingerTurn (d δ t : ℝ) : ℝ :=
  (2 - 4 * collarParam δ 1 t) * Real.sqrt (1 + (collarShift t + collarShift (1 - t)) /
    (|d| * max ((2 - 4 * collarParam δ 1 t) ^ 2) 1))

/-- The square of a number `τ` stretched by a shift `S` which is on only where `|τ| ≥ 3/2`,
and its place with respect to the interval `[-1, 1]`. -/
theorem sq_mul_sqrt_shift {a τ S : ℝ} (ha : 0 < a) (hS : 0 ≤ S)
    (h : S = 0 ∨ 3 / 2 ≤ τ ∨ τ ≤ -(3 / 2)) :
    (τ * Real.sqrt (1 + S / (a * max (τ ^ 2) 1))) ^ 2 = τ ^ 2 + S / a ∧
      Real.smoothTransition ((τ * Real.sqrt (1 + S / (a * max (τ ^ 2) 1)) + 1) / 2) =
        Real.smoothTransition ((τ + 1) / 2) := by
  have hmax : 1 ≤ max (τ ^ 2) 1 := le_max_right _ _
  have hden : 0 < a * max (τ ^ 2) 1 := mul_pos ha (by linarith)
  have hfrac : 0 ≤ S / (a * max (τ ^ 2) 1) := div_nonneg hS hden.le
  have hsqrt : 1 ≤ Real.sqrt (1 + S / (a * max (τ ^ 2) 1)) := by
    rw [Real.one_le_sqrt]
    linarith
  have hsq : (τ * Real.sqrt (1 + S / (a * max (τ ^ 2) 1))) ^ 2 =
      τ ^ 2 * (1 + S / (a * max (τ ^ 2) 1)) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  rcases h with h | h | h
  · subst h
    simp
  · have hm : max (τ ^ 2) 1 = τ ^ 2 := max_eq_left (by nlinarith)
    have hτ : τ ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [hsq, hm]
      field_simp
    · have hT : τ ≤ τ * Real.sqrt (1 + S / (a * max (τ ^ 2) 1)) := by nlinarith
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
  · have hm : max (τ ^ 2) 1 = τ ^ 2 := max_eq_left (by nlinarith)
    have hτ : τ ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [hsq, hm]
      field_simp
    · have hT : τ * Real.sqrt (1 + S / (a * max (τ ^ 2) 1)) ≤ τ := by nlinarith
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]

/-- On `[0, 1]` an end of the collar of width at most `1/8` is shifted only where the changed
parameter is within `1/8` of this end. -/
theorem collarShift_add_eq_zero_or {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    collarShift t + collarShift (1 - t) = 0 ∨ 3 / 2 ≤ 2 - 4 * collarParam δ 1 t ∨
      2 - 4 * collarParam δ 1 t ≤ -(3 / 2) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.le, by linarith⟩
  rcases lt_or_ge t (1 / 4) with h | h
  · have h1 := collarParam_le_of_le hδI (θ := 1) (by norm_num) ht.1 h.le
    exact Or.inr (Or.inl (by linarith))
  · rcases le_or_gt t (3 / 4) with h' | h'
    · left
      rw [collarShift_of_ge h, collarShift_of_ge (by linarith : 1 / 4 ≤ 1 - t), add_zero]
    · have h1 := le_collarParam_of_ge hδI (θ := 1) (by norm_num) h'.le ht.2
      exact Or.inr (Or.inr (by linarith))

/-- The square of the parameter on the turn. -/
theorem fingerTurn_sq {d δ t : ℝ} (hd : d ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    fingerTurn d δ t ^ 2 = (2 - 4 * collarParam δ 1 t) ^ 2 +
      (collarShift t + collarShift (1 - t)) / |d| :=
  (sq_mul_sqrt_shift (abs_pos.2 hd)
    (add_nonneg (collarShift_mem ht.1).1 (collarShift_mem (sub_nonneg.2 ht.2)).1)
    (collarShift_add_eq_zero_or hδ hδ' ht)).1

/-- The parameter on the turn is on the same side of `[-1, 1]` as `2 - 4 * collarParam δ 1 t`,
or equal to it. -/
theorem smoothTransition_fingerTurn {d δ t : ℝ} (hd : d ≠ 0) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.smoothTransition ((fingerTurn d δ t + 1) / 2) =
      Real.smoothTransition ((3 - 4 * collarParam δ 1 t) / 2) := by
  have h := (sq_mul_sqrt_shift (abs_pos.2 hd)
    (add_nonneg (collarShift_mem ht.1).1 (collarShift_mem (sub_nonneg.2 ht.2)).1)
    (collarShift_add_eq_zero_or hδ hδ' ht)).2
  rw [show (3 - 4 * collarParam δ 1 t) / 2 = (2 - 4 * collarParam δ 1 t + 1) / 2 by ring]
  exact h

/-- The parameter on the turn is a continuous function of the parameter of the collar. -/
theorem continuous_fingerTurn {d : ℝ} (hd : d ≠ 0) (δ : ℝ) : Continuous (fingerTurn d δ) := by
  have hcp : Continuous (collarParam δ 1) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_collarParam δ 1 t).continuousAt
  have hτ : Continuous fun t : ℝ => 2 - 4 * collarParam δ 1 t :=
    continuous_const.sub (continuous_const.mul hcp)
  have hS : Continuous fun t : ℝ => collarShift t + collarShift (1 - t) :=
    contDiff_collarShift.continuous.add
      (contDiff_collarShift.continuous.comp (continuous_const.sub continuous_id))
  have hden : Continuous fun t : ℝ => |d| * max ((2 - 4 * collarParam δ 1 t) ^ 2) 1 :=
    continuous_const.mul ((hτ.pow 2).max continuous_const)
  have hne : ∀ t : ℝ, |d| * max ((2 - 4 * collarParam δ 1 t) ^ 2) 1 ≠ 0 := fun t =>
    (mul_pos (abs_pos.2 hd) (lt_of_lt_of_le one_pos (le_max_right _ _))).ne'
  exact hτ.mul (Real.continuous_sqrt.comp (continuous_const.add (hS.div hden hne)))

/-- The parameter on the turn of the end `t = 0` of the collar. -/
theorem fingerTurn_zero (d δ : ℝ) :
    fingerTurn d δ 0 = 2 * Real.sqrt (1 + 1 / (|d| * 4)) := by
  rw [fingerTurn, collarParam_zero, collarShift_of_le (by norm_num),
    show (1 : ℝ) - 0 = 1 by norm_num, collarShift_of_ge (by norm_num)]
  norm_num

/-- The parameter on the turn of the end `t = 1` of the collar. -/
theorem fingerTurn_one (d δ : ℝ) :
    fingerTurn d δ 1 = -(2 * Real.sqrt (1 + 1 / (|d| * 4))) := by
  rw [fingerTurn, collarParam_one, show (1 : ℝ) - 1 = 0 by norm_num,
    collarShift_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8), collarShift_of_ge (by norm_num)]
  norm_num

/-! ### The collar of a finger in the box -/

/-- The first coordinate of a finger which ends on a wall. -/
theorem wallFinger_fst (e₀ e₁ : ℝ × ℝ) {e xt d : ℝ} (he : e = 0 ∨ e = 1)
    (hxt : xt ∈ Icc (0 : ℝ) 1) (hd : xt + d * 4 = e) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (r : ℝ) :
    ((wallFinger e₀ e₁ xt d (s, r)).1.1 : ℝ) = xt + d * (2 - 4 * s) ^ 2 := by
  have hq : (2 - 4 * s) ^ 2 ∈ Icc (0 : ℝ) 4 := ⟨sq_nonneg _, by nlinarith [hs.1, hs.2]⟩
  have hmem : xt + d * (2 - 4 * s) ^ 2 ∈ Icc (0 : ℝ) 1 := by
    rcases he with rfl | rfl
    · have hd0 : d ≤ 0 := by linarith [hxt.1]
      constructor <;> nlinarith [hq.1, hq.2, hxt.1, hxt.2]
    · have hd0 : 0 ≤ d := by linarith [hxt.2]
      constructor <;> nlinarith [hq.1, hq.2, hxt.1, hxt.2]
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)

/-- **The point of the turn.**  The image in the box of the point of the parameter `t` of the
collar of a finger at a wall is the point of the parameter `fingerTurn d δ t` of the turn between
the legs over the two points of the wall of the finger. -/
theorem boxMap_collarArc_wallFinger (e₀ e₁ : ℝ × ℝ) {e xt d δ : ℝ} (he : e = 0 ∨ e = 1)
    (hxt : xt ∈ Icc (0 : ℝ) 1) (hd : xt + d * 4 = e) (hd' : 0 < (2 * e - 1) * d) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxMap (collarArc δ 1 (wallFinger e₀ e₁ xt d) (t, 0)) =
      turnPt e₀ e₁ ((xt + 1) / 3) (d / 3) (fingerTurn d δ t) := by
  have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at hd'; exact lt_irrefl _ hd'
  have hcp : collarParam δ 1 t ∈ Icc (0 : ℝ) 1 := collarParam_mem ⟨hδ.le, by linarith⟩ 1 ht
  have h0 : ((wallFinger e₀ e₁ xt d (0, 0)).1.1 : ℝ) = e := by
    rw [wallFinger_fst e₀ e₁ he hxt hd ⟨le_rfl, zero_le_one⟩ 0, ← hd]
    ring
  have h1 : ((wallFinger e₀ e₁ xt d (1, 0)).1.1 : ℝ) = e := by
    rw [wallFinger_fst e₀ e₁ he hxt hd ⟨zero_le_one, le_rfl⟩ 0, ← hd]
    ring
  have hlev : (((wallFinger e₀ e₁ xt d (collarParam δ 1 t, 0)).1.1 : ℝ) -
      collarSlide (wallFinger e₀ e₁ xt d) t + 1) / 3 =
      (xt + 1) / 3 + d / 3 * fingerTurn d δ t ^ 2 := by
    rw [wallFinger_fst e₀ e₁ he hxt hd hcp 0, collarSlide, h0, h1,
      fingerTurn_sq hd0 hδ hδ' ht]
    rcases he with rfl | rfl
    · rw [abs_of_neg (by linarith)]
      field_simp
      ring
    · rw [abs_of_pos (by linarith)]
      field_simp
      ring
  have hwall : ((wallFinger e₀ e₁ xt d (collarParam δ 1 t, 0)).1.2,
      (wallFinger e₀ e₁ xt d (collarParam δ 1 t, 0)).2) =
      e₀ + Real.smoothTransition ((fingerTurn d δ t + 1) / 2) • (e₁ - e₀) := by
    rw [smoothTransition_fingerTurn hd0 hδ hδ' ht]
    exact Prod.ext rfl (add_zero _)
  rw [boxMap_collarArc δ _ ht, hlev, hwall]
  rfl

/-- The framed set in the box of the collar of a finger at a wall is
the turn between the legs over its two points of the wall, as far as it lies in the box, with
framing vectors towards the viewer. -/
theorem germFraming_collar_wallFinger (e₀ e₁ : ℝ × ℝ) {e xt d δ : ℝ} (he : e = 0 ∨ e = 1)
    (hxt : xt ∈ Icc (0 : ℝ) 1) (hd : xt + d * 4 = e) (hd' : 0 < (2 * e - 1) * d) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      boxMap (collarArc δ 1 (wallFinger e₀ e₁ xt d) (t, 0)) ∈ turn e₀ e₁ ((xt + 1) / 3) (d / 3) ∧
      ∃ l : ℝ, 0 < l ∧ boxFrame (collarArc δ 1 (wallFinger e₀ e₁ xt d)) t =
        l • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∧
    ∀ p ∈ turn e₀ e₁ ((xt + 1) / 3) (d / 3), 0 ≤ p.2.2 → p.2.2 ≤ 1 →
      ∃ t ∈ Icc (0 : ℝ) 1, boxMap (collarArc δ 1 (wallFinger e₀ e₁ xt d) (t, 0)) = p := by
  have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at hd'; exact lt_irrefl _ hd'
  have ha : 0 < |d| := abs_pos.2 hd0
  refine ⟨fun t ht => ⟨⟨fingerTurn d δ t,
    (boxMap_collarArc_wallFinger e₀ e₁ he hxt hd hd' hδ hδ' ht).symm⟩,
    boxFrame_collarArc δ (fun s => rfl) ?_⟩, ?_⟩
  · -- the transversals of a finger are run through upwards, with the speed `1`
    have hup : HasDerivAt (fun s : ℝ => (wallFinger e₀ e₁ xt d (collarParam δ 1 t, s)).2) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add
        (e₀ + Real.smoothTransition ((3 - 4 * collarParam δ 1 t) / 2) • (e₁ - e₀)).2
    rw [hup.deriv]
    exact one_pos
  rintro p ⟨T, rfl⟩ hp0 hp1
  have hlev : (turnPt e₀ e₁ ((xt + 1) / 3) (d / 3) T).2.2 = (xt + 1) / 3 + d / 3 * T ^ 2 := rfl
  rw [hlev] at hp0 hp1
  -- the level of the point is in `[0, 1]`: a bound on its parameter
  have hmain : |d| * T ^ 2 ≤ 1 + 4 * |d| := by
    rcases he with rfl | rfl
    · rw [abs_of_neg (by linarith)]
      nlinarith
    · rw [abs_of_pos (by linarith)]
      nlinarith
  have hT : T ^ 2 ≤ (2 * Real.sqrt (1 + 1 / (|d| * 4))) ^ 2 := by
    have hpos : (0 : ℝ) ≤ 1 + 1 / (|d| * 4) := by positivity
    rw [mul_pow, Real.sq_sqrt hpos]
    have hfr : (2 : ℝ) ^ 2 * (1 + 1 / (|d| * 4)) = (1 + 4 * |d|) / |d| := by
      field_simp
      ring
    rw [hfr, le_div_iff₀ ha]
    linarith
  have hb := abs_le_of_sq_le_sq' hT (by positivity)
  -- the parameter on the turn runs from the one end of this interval to the other
  obtain ⟨t, ht, htT⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
    (continuous_fingerTurn hd0 δ).continuousOn
    (show T ∈ Icc (fingerTurn d δ 1) (fingerTurn d δ 0) by
      rw [fingerTurn_zero, fingerTurn_one]; exact hb)
  exact ⟨t, ht, by rw [boxMap_collarArc_wallFinger e₀ e₁ he hxt hd hd' hδ hδ' ht, htT]⟩

end Skein.Bigon
