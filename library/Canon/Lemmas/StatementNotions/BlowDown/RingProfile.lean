/-
The profile of a ring with two vertical legs, and its angle.
-/
import Canon.Lemmas.Tangle.CollaredCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The profile of a ring with two legs

A closed curve in the half-plane of the radius and the height: the height is `1 / 2` less a
quarter of a cosine and the radial offset is a saturated sine, so that the curve is vertical on
two legs.  The sweep is the number of turns made along it: one turn per period, made on the
rising leg as a function of the height alone.

## Main definitions

* `StatementNotions.BlowDown.ringRadial`, `ringLevel`, `ringSweep`: the three functions.
* `StatementNotions.BlowDown.lowerTurn`, `middleTurn`: two steps of the height.
-/

open Set Real Filter
open scoped ContDiff Topology
open TangleB.Curve (smoothStep)

noncomputable section

namespace StatementNotions.BlowDown

/-- An increasing function that is `-1` up to `-1 / 2` and `1` from `1 / 2` on. -/
def saturation (y : ℝ) : ℝ :=
  2 * smoothStep (y / 3 + 1 / 2) - 1

/-- The saturation is smooth. -/
theorem contDiff_saturation : ContDiff ℝ ∞ saturation :=
  (contDiff_const.mul (TangleB.Curve.smoothStep_contDiff.comp
    ((contDiff_id.div_const 3).add contDiff_const))).sub contDiff_const

/-- The saturation is monotone. -/
theorem monotone_saturation : Monotone saturation := fun x y h => by
  have := TangleB.Curve.smoothStep_monotone (show x / 3 + 1 / 2 ≤ y / 3 + 1 / 2 by linarith)
  simp only [saturation]
  linarith

/-- The saturation takes values between `-1` and `1`. -/
theorem abs_saturation_le (y : ℝ) : |saturation y| ≤ 1 := by
  have h1 := TangleB.Curve.smoothStep_nonneg (y / 3 + 1 / 2)
  have h2 := TangleB.Curve.smoothStep_le_one (y / 3 + 1 / 2)
  rw [abs_le]
  constructor <;> simp only [saturation] <;> linarith

theorem saturation_zero : saturation 0 = 0 := by
  simp only [saturation]
  rw [TangleB.Curve.smoothStep_eq_half_iff.2 (by norm_num)]
  norm_num

/-- The saturation vanishes at zero alone. -/
theorem saturation_eq_zero_iff {y : ℝ} : saturation y = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ saturation_zero⟩
  have e : smoothStep (y / 3 + 1 / 2) = 1 / 2 := by
    simp only [saturation] at h
    linarith
  linarith [TangleB.Curve.smoothStep_eq_half_iff.1 e]

theorem saturation_of_le {y : ℝ} (h : y ≤ -(1 / 2)) : saturation y = -1 := by
  simp only [saturation]
  rw [TangleB.Curve.smoothStep_of_le (by linarith)]
  norm_num

theorem saturation_of_ge {y : ℝ} (h : 1 / 2 ≤ y) : saturation y = 1 := by
  simp only [saturation]
  rw [TangleB.Curve.smoothStep_of_ge (by linarith)]
  norm_num

theorem hasDerivAt_saturation_zero : HasDerivAt saturation 4 0 := by
  have h1 : HasDerivAt (fun y : ℝ => y / 3 + 1 / 2) (1 / 3) 0 :=
    (((hasDerivAt_id (0 : ℝ)).div_const 3).add_const _)
  have h2 : HasDerivAt (fun y : ℝ => smoothStep (y / 3 + 1 / 2)) (6 * (1 / 3)) 0 :=
    TangleB.Curve.smoothStep_hasDerivAt_half.comp_of_eq 0 h1 (by norm_num)
  exact ((h2.const_mul 2).sub_const 1).congr_deriv (by norm_num)

/-- The radial offset along the ring, in units of its amplitude. -/
def ringRadial (s : ℝ) : ℝ :=
  saturation (-sin (2 * π * s))

/-- The height along the ring, in units of the height of the box. -/
def ringLevel (s : ℝ) : ℝ :=
  1 / 2 - cos (2 * π * s) / 4

/-- The radial offset is smooth. -/
theorem contDiff_ringRadial : ContDiff ℝ ∞ ringRadial :=
  contDiff_saturation.comp (contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg

/-- The height is smooth. -/
theorem contDiff_ringLevel : ContDiff ℝ ∞ ringLevel :=
  contDiff_const.sub ((contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const 4)

theorem ringRadial_periodic (s : ℝ) : ringRadial (s + 1) = ringRadial s := by
  simp only [ringRadial, mul_add, mul_one, sin_add_two_pi]

theorem ringLevel_periodic (s : ℝ) : ringLevel (s + 1) = ringLevel s := by
  simp only [ringLevel, mul_add, mul_one, cos_add_two_pi]

/-- The height stays between `1 / 4` and `3 / 4`. -/
theorem ringLevel_mem (s : ℝ) : ringLevel s ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have h1 := neg_one_le_cos (2 * π * s)
  have h2 := cos_le_one (2 * π * s)
  constructor <;> simp only [ringLevel] <;> linarith

/-- The derivative of the height. -/
theorem hasDerivAt_ringLevel (s : ℝ) :
    HasDerivAt ringLevel (π / 2 * sin (2 * π * s)) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  exact ((h.cos.div_const 4).const_sub (1 / 2)).congr_deriv (by ring)

/-- The derivative of the radial offset. -/
theorem deriv_ringRadial (s : ℝ) : deriv ringRadial s =
    deriv saturation (-sin (2 * π * s)) * -(2 * π * cos (2 * π * s)) := by
  have h : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h1 : HasDerivAt (fun s : ℝ => -sin (2 * π * s)) (-(2 * π * cos (2 * π * s))) s :=
    h.sin.neg.congr_deriv (by ring)
  exact (((contDiff_saturation.differentiable (by simp)) _).hasDerivAt.comp s h1).deriv

/-- The radial offset does not grow where the sine does. -/
theorem deriv_ringRadial_mul_cos_nonpos (s : ℝ) :
    deriv ringRadial s * cos (2 * π * s) ≤ 0 := by
  rw [deriv_ringRadial]
  have h1 : 0 ≤ deriv saturation (-sin (2 * π * s)) := monotone_saturation.deriv_nonneg
  have h2 : 0 ≤ 2 * π * cos (2 * π * s) ^ 2 := by positivity
  nlinarith [mul_nonneg h1 h2]

/-- Where the ring is level its radial velocity is `-8 π` or `8 π`. -/
theorem deriv_ringRadial_of_sin_eq_zero {s : ℝ} (h : sin (2 * π * s) = 0) :
    deriv ringRadial s = -(8 * π * cos (2 * π * s)) := by
  rw [deriv_ringRadial, h, neg_zero, hasDerivAt_saturation_zero.deriv]
  ring

theorem eq_of_cos_sin_eq {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (hc : cos (2 * π * s) = cos (2 * π * s')) (hn : sin (2 * π * s) = sin (2 * π * s')) :
    s = s' := by
  have e : cos (2 * π * s - 2 * π * s') = 1 := by
    rw [cos_sub, hc, hn, ← sq, ← sq, cos_sq_add_sin_sq]
  obtain ⟨n, hn'⟩ := (cos_eq_one_iff _).1 e
  have e' : (n : ℝ) = s - s' :=
    mul_right_cancel₀ (show (2 * π) ≠ 0 by positivity) (by rw [hn']; ring)
  have h1 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hs.1, hs'.2])
  have h2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hs.2, hs'.1])
  have h0 : n = 0 := by omega
  rw [h0, Int.cast_zero] at e'
  linarith

/-- The profile is injective on a period. -/
theorem eq_of_ringRadial_eq {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (hX : ringRadial s = ringRadial s') (hZ : ringLevel s = ringLevel s') : s = s' := by
  have hc : cos (2 * π * s) = cos (2 * π * s') := by
    simp only [ringLevel] at hZ
    linarith
  refine eq_of_cos_sin_eq hs hs' hc ?_
  have hsq : sin (2 * π * s) ^ 2 = sin (2 * π * s') ^ 2 := by rw [sin_sq, sin_sq, hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact h
  · -- opposite sines with the same radial offset vanish
    have key : ∀ y : ℝ, 0 ≤ y → saturation y = saturation (-y) → y = 0 := fun y hy e => by
      have h1 := monotone_saturation hy
      have h2 := monotone_saturation (neg_nonpos.2 hy)
      rw [saturation_zero] at h1 h2
      exact saturation_eq_zero_iff.1 (le_antisymm (e ▸ h2) h1)
    simp only [ringRadial, h, neg_neg] at hX
    rcases le_total 0 (sin (2 * π * s')) with h0 | h0
    · rw [h, key _ h0 hX, neg_zero]
    · have := key _ (neg_nonneg.2 h0) (by rw [neg_neg]; exact hX.symm)
      rw [h]
      linarith

/-- The step from `0` to `1` between a twentieth and three twentieths of the height. -/
def lowerTurn (x : ℝ) : ℝ :=
  smoothTransition (10 * x - 1 / 2)

/-- The step from `0` to `1` between two and three fifths of the height. -/
def middleTurn (x : ℝ) : ℝ :=
  smoothTransition (5 * x - 2)

theorem contDiff_lowerTurn : ContDiff ℝ ∞ lowerTurn :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_middleTurn : ContDiff ℝ ∞ middleTurn :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem lowerTurn_of_le {x : ℝ} (h : x ≤ 1 / 20) : lowerTurn x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem lowerTurn_of_ge {x : ℝ} (h : 3 / 20 ≤ x) : lowerTurn x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem middleTurn_of_le {x : ℝ} (h : x ≤ 2 / 5) : middleTurn x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem middleTurn_of_ge {x : ℝ} (h : 3 / 5 ≤ x) : middleTurn x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The number of turns made along the ring in one period, as a function on `[0, 1]`. -/
def periodSweep (u : ℝ) : ℝ :=
  middleTurn (ringLevel u) + (1 - middleTurn (ringLevel u)) * smoothTransition (16 * u - 8)

/-- The number of turns made along the ring: one turn per period. -/
def ringSweep (s : ℝ) : ℝ :=
  ⌊s⌋ + periodSweep (s - ⌊s⌋)

/-- The sweep makes one turn per period. -/
theorem ringSweep_add_one (s : ℝ) : ringSweep (s + 1) = ringSweep s + 1 := by
  simp only [ringSweep, Int.floor_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]
  ring

theorem periodSweep_of_le {u : ℝ} (h : u ≤ 1 / 2) : periodSweep u = middleTurn (ringLevel u) := by
  rw [periodSweep, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem periodSweep_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : periodSweep u = 1 := by
  rcases le_or_gt (9 / 16) u with h1 | h1
  · rw [periodSweep, smoothTransition.one_of_one_le (by linarith), mul_one]
    ring
  · have hx : |2 * π * u - π| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [pi_pos, pi_le_four]
    have hc : 1 / 2 ≤ cos (2 * π * u - π) := by
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * u - π),
        sq_abs (2 * π * u - π), abs_nonneg (2 * π * u - π)]
    rw [cos_sub_pi] at hc
    rw [periodSweep, middleTurn_of_ge (show 3 / 5 ≤ ringLevel u by
      simp only [ringLevel]; linarith)]
    ring

/-- The sweep is smooth. -/
theorem contDiff_ringSweep : ContDiff ℝ ∞ ringSweep := by
  have hG : ContDiff ℝ ∞ periodSweep :=
    (contDiff_middleTurn.comp contDiff_ringLevel).add
      ((contDiff_const.sub (contDiff_middleTurn.comp contDiff_ringLevel)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  rw [contDiff_iff_contDiffAt]
  intro s
  rcases eq_or_ne (s - ⌊s⌋) 0 with h | h
  · -- near an integer the sweep is constant
    refine (contDiffAt_const (c := (⌊s⌋ : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show s - 1 / 8 < s by linarith)
      (show s < s + 1 / 8 by linarith)] with x hx
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊s⌋ := ⟨_, rfl⟩
    rw [← hn] at h ⊢
    rcases le_or_gt (n : ℝ) x with h1 | h1
    · have e : ⌊x⌋ = n := Int.floor_eq_iff.2 ⟨h1, by linarith [hx.2]⟩
      have hu : |2 * π * (x - n)| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [pi_pos, pi_le_four, hx.2]
      have hc : 1 / 2 ≤ cos (2 * π * (x - n)) := by
        nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * (x - n)),
          sq_abs (2 * π * (x - n)), abs_nonneg (2 * π * (x - n))]
      rw [ringSweep, e, periodSweep_of_le (by linarith [hx.2]),
        middleTurn_of_le (show ringLevel (x - n) ≤ 2 / 5 by simp only [ringLevel]; linarith),
        add_zero]
    · have e : ⌊x⌋ = n - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
      rw [ringSweep, e, periodSweep_of_ge (by push_cast; linarith [hx.1])]
      push_cast
      ring
  · have h0 : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) fun e => h (by linarith)
    refine ((contDiffAt_const (c := (⌊s⌋ : ℝ))).add
      (hG.contDiffAt.comp s (contDiffAt_id.sub (contDiffAt_const (c := (⌊s⌋ : ℝ))))))
        |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one s)] with x hx
    have e : ⌊x⌋ = ⌊s⌋ := Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩
    show ringSweep x = ⌊s⌋ + periodSweep (x - ⌊s⌋)
    rw [ringSweep, e]

/-- On the rising side the sweep is, up to whole turns, the middle step of the height; on the
falling side it is a whole number. -/
theorem exists_ringSweep_eq (s : ℝ) :
    ∃ n : ℤ, (0 ≤ sin (2 * π * s) → ringSweep s = n + middleTurn (ringLevel s)) ∧
      (sin (2 * π * s) < 0 → ringSweep s = n) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊s⌋ := ⟨_, rfl⟩
  have hu0 : 0 ≤ s - n := by rw [hn]; linarith [Int.floor_le s]
  have hu1 : s - n < 1 := by rw [hn]; linarith [Int.lt_floor_add_one s]
  have harg : 2 * π * s = 2 * π * (s - n) + (n : ℤ) * (2 * π) := by ring
  have hs : sin (2 * π * s) = sin (2 * π * (s - n)) := by rw [harg, sin_add_int_mul_two_pi]
  have hl : ringLevel (s - n) = ringLevel s := by
    simp only [ringLevel]
    rw [harg, cos_add_int_mul_two_pi]
  rcases le_or_gt (s - n) (1 / 2) with h | h
  · refine ⟨n, fun _ => by rw [ringSweep, ← hn, periodSweep_of_le h, hl], fun hneg => ?_⟩
    have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * (s - n)) (by positivity)
      (by nlinarith [pi_pos])
    linarith
  · have hneg : sin (2 * π * (s - n)) < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    exact ⟨n + 1, fun h0 => by linarith, fun _ => by
      rw [ringSweep, ← hn, periodSweep_of_ge h.le]
      push_cast
      ring⟩

/-- Outside the middle fifth the sweep is a whole number. -/
theorem exists_ringSweep_eq_intCast {s : ℝ} (h : ringLevel s ≤ 2 / 5 ∨ 3 / 5 ≤ ringLevel s) :
    ∃ n : ℤ, ringSweep s = n := by
  obtain ⟨n, h0, h1⟩ := exists_ringSweep_eq s
  rcases le_or_gt 0 (sin (2 * π * s)) with hs | hs
  · rcases h with h | h
    · exact ⟨n, by rw [h0 hs, middleTurn_of_le h, add_zero]⟩
    · exact ⟨n + 1, by rw [h0 hs, middleTurn_of_ge h]; push_cast; ring⟩
  · exact ⟨n, h1 hs⟩

/-- In the middle third of the height the ring is on one of its legs. -/
theorem ringRadial_of_mem {s : ℝ} (h : ringLevel s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    (0 < sin (2 * π * s) ∧ ringRadial s = -1) ∨ (sin (2 * π * s) < 0 ∧ ringRadial s = 1) := by
  obtain ⟨h1, h2⟩ := h
  simp only [ringLevel] at h1 h2
  have h3 := sin_sq_add_cos_sq (2 * π * s)
  rcases le_or_gt 0 (sin (2 * π * s)) with hs | hs
  · exact Or.inl ⟨by nlinarith, saturation_of_le (by nlinarith)⟩
  · exact Or.inr ⟨hs, saturation_of_ge (by nlinarith)⟩

/-- Every height of the middle third is reached on both legs. -/
theorem exists_ringLevel_eq {x : ℝ} (h : x ∈ Icc (1 / 3 : ℝ) (2 / 3)) (up : Bool) :
    ∃ s, ringLevel s = x ∧ if up then 0 < sin (2 * π * s) else sin (2 * π * s) < 0 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = arccos (2 - 4 * x) / (2 * π) := ⟨_, rfl⟩
  have he : 2 * π * t = arccos (2 - 4 * x) := by rw [ht]; field_simp
  have hc : cos (2 * π * t) = 2 - 4 * x := by
    rw [he, cos_arccos (by linarith) (by linarith)]
  have hl : ringLevel t = x := by rw [ringLevel, hc]; ring
  have hs : 0 ≤ sin (2 * π * t) := by rw [he, sin_arccos]; exact sqrt_nonneg _
  have hpos : 0 < sin (2 * π * t) := by
    rcases ringRadial_of_mem (s := t) (by rw [hl]; exact ⟨h1, h2⟩) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · linarith
  cases up
  · refine ⟨-t, ?_, ?_⟩
    · simp only [ringLevel, mul_neg, cos_neg]
      exact hl
    · simpa using hpos
  · exact ⟨t, hl, hpos⟩

end StatementNotions.BlowDown

end
