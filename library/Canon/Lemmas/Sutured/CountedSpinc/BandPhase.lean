/-
The phase of an arc of a circle on a band about it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Band phases

On a band with coordinates the angle `θ` and the distance `δ` let an arc of the core run from the
angle `s` to the angle `t`.  A complex function of the coordinates is one off the middle half of
the band and has zeros only at the two ends of the arc, of opposite orientation.  Below and above
the core it has continuous arguments, which differ along the core by the passages of the arc.

## Main definitions

* `Sutured.CountedSpinc.stair`: the staircase of phases.
* `Sutured.CountedSpinc.bandFactor`, `Sutured.CountedSpinc.bandArgBelow`,
  `Sutured.CountedSpinc.bandArgAbove`.

## Main results

* `Sutured.CountedSpinc.bandFactor_eq_zero_iff`.
* `Sutured.CountedSpinc.bandArgAbove_sub_bandArgBelow`.
* `Sutured.CountedSpinc.hasFDerivAt_bandFactor_start`,
  `Sutured.CountedSpinc.hasFDerivAt_bandFactor_end`.
-/

open Set Filter Topology Asymptotics FloerAnalysis ComplexConjugate
open scoped Real

noncomputable section

namespace Sutured.CountedSpinc

/-- The ramp from `0` to `1` of width one about `0`. -/
def ramp (x : ℝ) : ℝ :=
  max 0 (min 1 (1 / 2 + x))

theorem ramp_mem (x : ℝ) : ramp x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_ramp : Continuous ramp := by
  unfold ramp; fun_prop

theorem ramp_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : ramp x = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem ramp_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : ramp x = 1 := by
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ramp_of_mem {x : ℝ} (h : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) : ramp x = 1 / 2 + x := by
  rw [ramp, min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]

theorem ramp_eq_half_iff {x : ℝ} : ramp x = 1 / 2 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, ramp_of_mem ⟨by norm_num, by norm_num⟩, add_zero]⟩
  rcases le_or_gt x (-(1 / 2)) with h1 | h1
  · rw [ramp_of_le h1] at h; norm_num at h
  rcases le_or_gt (1 / 2) x with h2 | h2
  · rw [ramp_of_ge h2] at h; norm_num at h
  · rw [ramp_of_mem ⟨h1.le, h2.le⟩] at h; linarith

theorem ramp_le_half {x : ℝ} (h : x ≤ 0) : ramp x ≤ 1 / 2 :=
  max_le (by norm_num) ((min_le_right _ _).trans (by linarith))

theorem half_le_ramp {x : ℝ} (h : 0 ≤ x) : 1 / 2 ≤ ramp x :=
  le_max_of_le_right (le_min (by norm_num) (by linarith))

theorem hasDerivAt_ramp_zero : HasDerivAt ramp 1 0 := by
  refine ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  exact ramp_of_mem ⟨hx.1.le, hx.2.le⟩

/-- The point on the unit circle at the given number of turns. -/
def turns (x : ℝ) : ℂ :=
  Complex.exp (2 * π * x * Complex.I)

theorem turns_add (x y : ℝ) : turns (x + y) = turns x * turns y := by
  rw [turns, turns, turns, ← Complex.exp_add]; push_cast; ring_nf

theorem turns_int (m : ℤ) : turns m = 1 := by
  rw [turns, ← Complex.exp_int_mul_two_pi_mul_I m]; push_cast; ring_nf

theorem norm_turns (x : ℝ) : ‖turns x‖ = 1 := by
  rw [turns, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem turns_ne_zero (x : ℝ) : turns x ≠ 0 :=
  Complex.exp_ne_zero _

theorem continuous_turns : Continuous turns := by
  unfold turns; fun_prop

theorem turns_zero : turns 0 = 1 := by
  simp [turns]

theorem conj_turns (x : ℝ) : conj (turns x) = turns (-x) := by
  rw [turns, ← Complex.exp_conj, turns]; simp [map_ofNat]

theorem turns_re_im (x : ℝ) :
    (turns x).re = Real.cos (2 * π * x) ∧ (turns x).im = Real.sin (2 * π * x) := by
  rw [turns, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

/-- The segment from `1` to the point at `c` turns. -/
def chord (h c : ℝ) : ℂ :=
  ((1 - h : ℝ) : ℂ) + (h : ℂ) * turns c

theorem chord_zero (c : ℝ) : chord 0 c = 1 := by simp [chord]

theorem chord_one (c : ℝ) : chord 1 c = turns c := by simp [chord]

theorem chord_int (h : ℝ) (m : ℤ) : chord h m = 1 := by simp [chord, turns_int]

theorem chord_im (h c : ℝ) : (chord h c).im = h * Real.sin (2 * π * c) := by
  simp [chord, (turns_re_im c).2]

theorem chord_eq_zero_iff {h c : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    chord h c = 0 ↔ h = 1 / 2 ∧ c = 1 / 2 := by
  constructor
  · intro h0
    have hn : turns c * (h : ℂ) = -((1 - h : ℝ) : ℂ) := by
      rw [mul_comm]; exact eq_neg_of_add_eq_zero_right h0
    have h1 : |h| = |1 - h| := by
      have := congrArg norm hn
      rwa [norm_mul, norm_turns, one_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [abs_of_nonneg hh.1, abs_of_nonneg (by linarith [hh.2])] at h1
    have hh2 : h = 1 / 2 := by linarith
    refine ⟨hh2, ?_⟩
    have him := chord_im h c
    rw [h0, Complex.zero_im, hh2] at him
    have hre : (chord h c).re = (1 - h) + h * Real.cos (2 * π * c) := by
      simp [chord, (turns_re_im c).1]
    rw [h0, Complex.zero_re, hh2] at hre
    have hcos : Real.cos (2 * π * c) = -1 := by linarith
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 hcos
    have hk' : c = 1 / 2 + k := by
      have hπ : (2 * π) ≠ 0 := by positivity
      apply mul_left_cancel₀ hπ
      rw [← hk]; ring
    have h3 : (k : ℝ) = 0 := by
      have ha : (k : ℝ) < 1 := by linarith [hc.2]
      have hb : (-1 : ℝ) < k := by linarith [hc.1]
      have ha' : k < 1 := by exact_mod_cast ha
      have hb' : -1 < k := by exact_mod_cast hb
      exact_mod_cast (show k = 0 by omega)
    linarith
  · rintro ⟨rfl, rfl⟩
    rw [chord, turns, show (2 * π * ((1 / 2 : ℝ) : ℂ) * Complex.I) = π * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
    push_cast
    ring

/-- One step of the staircase about the integer `k`. -/
def stairStep (k : ℤ) (p : ℝ × ℝ) : ℂ :=
  turns ((k - 1) * ramp p.2) * chord (ramp (2 * (p.1 - k))) (ramp p.2)

/-- The staircase of phases: about every integer `k` one step. -/
def stair (p : ℝ × ℝ) : ℂ :=
  stairStep ⌊p.1 + 1 / 2⌋ p

/-- The argument of one step at and below the core, in turns. -/
def stepArgBelow (k : ℤ) (p : ℝ × ℝ) : ℝ :=
  (k - 1) * ramp p.2 +
    ((-Complex.I * chord (ramp (2 * (p.1 - k))) (ramp p.2)).arg + π / 2) / (2 * π)

/-- The argument of one step at and above the core, in turns. -/
def stepArgAbove (k : ℤ) (p : ℝ × ℝ) : ℝ :=
  (k - 1) * (ramp p.2 - 1) +
    ((Complex.I * chord (ramp (2 * (p.1 - k))) (ramp p.2)).arg - π / 2) / (2 * π)

/-- The argument of the staircase at and below the core. -/
def stairArgBelow (p : ℝ × ℝ) : ℝ :=
  stepArgBelow ⌊p.1 + 1 / 2⌋ p

/-- The argument of the staircase at and above the core. -/
def stairArgAbove (p : ℝ × ℝ) : ℝ :=
  stepArgAbove ⌊p.1 + 1 / 2⌋ p

/-- A number near `k` is in its step, or in the next where both agree. -/
theorem floor_cases {x : ℝ} {k : ℤ} (h : |x - k| < 3 / 4) :
    ⌊x + 1 / 2⌋ = k ∨ (⌊x + 1 / 2⌋ = k + 1 ∧ 1 / 2 ≤ x - k) ∨
      (⌊x + 1 / 2⌋ = k - 1 ∧ x - k < -(1 / 2)) := by
  rw [abs_lt] at h
  rcases lt_or_ge (x - k) (-(1 / 2)) with h1 | h1
  · refine Or.inr (Or.inr ⟨?_, h1⟩)
    rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
  rcases lt_or_ge (x - k) (1 / 2) with h2 | h2
  · refine Or.inl ?_
    rw [Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
  · refine Or.inr (Or.inl ⟨?_, h2⟩)
    rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩

/-- The step at the top is the step above at the bottom. -/
theorem stairStep_succ {k : ℤ} {p : ℝ × ℝ} (h1 : 1 / 4 ≤ p.1 - k) (h2 : p.1 - k ≤ 3 / 4) :
    stairStep (k + 1) p = stairStep k p ∧
      (p.2 ≤ 0 → stepArgBelow (k + 1) p = stepArgBelow k p) ∧
      (0 ≤ p.2 → stepArgAbove (k + 1) p = stepArgAbove k p) := by
  have e1 : ramp (2 * (p.1 - k)) = 1 := ramp_of_ge (by linarith)
  have e2 : ramp (2 * (p.1 - (k + 1 : ℤ))) = 0 := ramp_of_le (by push_cast; linarith)
  obtain ⟨hσ0, hσ1⟩ := ramp_mem p.2
  refine ⟨?_, fun hp => ?_, fun hp => ?_⟩
  · simp only [stairStep, e1, e2, chord_one, chord_zero, mul_one]
    rw [← turns_add]; push_cast; ring_nf
  · simp only [stepArgBelow, e1, e2, chord_one, chord_zero, mul_one]
    have hs := ramp_le_half hp
    have harg : (-Complex.I * turns (ramp p.2)).arg = 2 * π * ramp p.2 - π / 2 := by
      rw [turns, show (-Complex.I : ℂ) = Complex.exp (-(π / 2 : ℝ) * Complex.I) by
        rw [neg_mul, Complex.exp_neg]; push_cast
        rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I],
        ← Complex.exp_add, show (-(π / 2 : ℝ) : ℂ) * Complex.I +
          2 * π * (ramp p.2 : ℂ) * Complex.I = ((2 * π * ramp p.2 - π / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [harg, Complex.arg_neg_I]
    push_cast
    field_simp
    ring
  · simp only [stepArgAbove, e1, e2, chord_one, chord_zero, mul_one]
    have hs := half_le_ramp hp
    have harg : (Complex.I * turns (ramp p.2)).arg = 2 * π * ramp p.2 + π / 2 - 2 * π := by
      rw [turns, show (Complex.I : ℂ) = Complex.exp ((π / 2 : ℝ) * Complex.I) by
        push_cast; rw [Complex.exp_pi_div_two_mul_I],
        ← Complex.exp_add]
      rw [show ((π / 2 : ℝ) : ℂ) * Complex.I +
          2 * π * (ramp p.2 : ℂ) * Complex.exp ((π / 2 : ℝ) * Complex.I) =
            ((2 * π * ramp p.2 + π / 2 - 2 * π : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by
          push_cast; rw [Complex.exp_pi_div_two_mul_I]; ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    rw [harg, Complex.arg_I]
    push_cast
    field_simp
    ring

/-- Near the integer `k` the staircase is its step there. -/
theorem stair_eq_step {k : ℤ} {p : ℝ × ℝ} (h : |p.1 - k| < 3 / 4) :
    stair p = stairStep k p ∧ (p.2 ≤ 0 → stairArgBelow p = stepArgBelow k p) ∧
      (0 ≤ p.2 → stairArgAbove p = stepArgAbove k p) := by
  have h' := abs_lt.1 h
  simp only [stair, stairArgBelow, stairArgAbove]
  rcases floor_cases h with e | ⟨e, h1⟩ | ⟨e, h1⟩ <;> rw [e]
  · exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · exact stairStep_succ (by linarith) (by linarith)
  · have hs := stairStep_succ (k := k - 1) (p := p) (by push_cast; linarith) (by push_cast; linarith)
    rw [sub_add_cancel] at hs
    exact ⟨hs.1.symm, fun hp => (hs.2.1 hp).symm, fun hp => (hs.2.2 hp).symm⟩

theorem abs_sub_floor_lt (x : ℝ) : |x - ⌊x + 1 / 2⌋| < 3 / 4 := by
  have h1 := Int.floor_le (x + 1 / 2)
  have h2 := Int.lt_floor_add_one (x + 1 / 2)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Near a point the staircase is one step. -/
theorem eventually_step (p : ℝ × ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - (⌊p.1 + 1 / 2⌋ : ℝ)| < 3 / 4 :=
  (continuous_fst.sub continuous_const).abs.continuousAt.eventually
    (eventually_lt_nhds (abs_sub_floor_lt p.1))

theorem continuous_stair : Continuous stair := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine ContinuousAt.congr (f := stairStep ⌊p.1 + 1 / 2⌋) ?_ ?_
  · unfold stairStep chord
    exact Continuous.continuousAt (by
      have := continuous_ramp
      have := continuous_turns
      fun_prop)
  · filter_upwards [eventually_step p] with q hq using (stair_eq_step hq).1.symm

theorem stair_eq_one {p : ℝ × ℝ} (h : 1 / 2 ≤ |p.2|) : stair p = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ramp p.2 = m := by
    rcases le_abs'.1 h with h | h
    exacts [⟨0, by simp [ramp_of_le h]⟩, ⟨1, by simp [ramp_of_ge h]⟩]
  simp only [stair, stairStep, hm, chord_int, mul_one]
  rw [← turns_int ((⌊p.1 + 1 / 2⌋ - 1) * m)]
  push_cast
  rfl

/-- The staircase vanishes at the integers of the core only. -/
theorem stair_eq_zero_iff {p : ℝ × ℝ} : stair p = 0 ↔ p.2 = 0 ∧ ∃ k : ℤ, p.1 = k := by
  constructor
  · intro h
    simp only [stair, stairStep, mul_eq_zero, turns_ne_zero, false_or,
      chord_eq_zero_iff (ramp_mem _) (ramp_mem _), ramp_eq_half_iff, two_ne_zero, false_or] at h
    exact ⟨h.2, ⌊p.1 + 1 / 2⌋, by linarith [h.1]⟩
  · rintro ⟨h, k, hk⟩
    rw [(stair_eq_step (k := k) (by simp [hk])).1]
    simp only [stairStep, mul_eq_zero, turns_ne_zero, false_or,
      chord_eq_zero_iff (ramp_mem _) (ramp_mem _), ramp_eq_half_iff, two_ne_zero, false_or]
    exact ⟨by rw [hk]; ring, h⟩

theorem stair_add_int (m : ℤ) (x δ : ℝ) :
    stair (x + m, δ) = turns (m * ramp δ) * stair (x, δ) := by
  simp only [stair, stairStep]
  rw [show x + m + 1 / 2 = x + 1 / 2 + m by ring, Int.floor_add_intCast, ← mul_assoc, ← turns_add]
  push_cast
  ring_nf

theorem stairArgBelow_add_int (m : ℤ) (x δ : ℝ) :
    stairArgBelow (x + m, δ) = stairArgBelow (x, δ) + m * ramp δ := by
  simp only [stairArgBelow, stepArgBelow]
  rw [show x + m + 1 / 2 = x + 1 / 2 + m by ring, Int.floor_add_intCast]
  push_cast
  rw [show x + (m : ℝ) - ((⌊x + 1 / 2⌋ : ℝ) + m) = x - ⌊x + 1 / 2⌋ by ring]
  ring

theorem stairArgAbove_add_int (m : ℤ) (x δ : ℝ) :
    stairArgAbove (x + m, δ) = stairArgAbove (x, δ) + m * (ramp δ - 1) := by
  simp only [stairArgAbove, stepArgAbove]
  rw [show x + m + 1 / 2 = x + 1 / 2 + m by ring, Int.floor_add_intCast]
  push_cast
  rw [show x + (m : ℝ) - ((⌊x + 1 / 2⌋ : ℝ) + m) = x - ⌊x + 1 / 2⌋ by ring]
  ring

theorem mem_slitPlane_chord {p : ℝ × ℝ} {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (h0 : chord h (ramp p.2) ≠ 0) :
    (p.2 ≤ 0 → -Complex.I * chord h (ramp p.2) ∈ Complex.slitPlane) ∧
      (0 ≤ p.2 → Complex.I * chord h (ramp p.2) ∈ Complex.slitPlane) := by
  obtain ⟨h1, h2⟩ := ramp_mem p.2
  have hkey : ∀ z : ℂ, z ≠ 0 → 0 ≤ z.im → -Complex.I * z ∈ Complex.slitPlane := fun z hz hi => by
    rw [Complex.mem_slitPlane_iff]
    rcases hi.lt_or_eq with hi' | hi'
    · exact Or.inl (by simpa using hi')
    · exact Or.inr (by simpa using fun hr : z.re = 0 => hz (Complex.ext hr hi'.symm))
  refine ⟨fun hp => hkey _ h0 ?_, fun hp => ?_⟩
  · rw [chord_im]
    have := ramp_le_half hp
    exact mul_nonneg hh.1 (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos]))
  · have := hkey (-chord h (ramp p.2)) (neg_ne_zero.2 h0) ?_
    · simpa using this
    rw [Complex.neg_im, chord_im, ← mul_neg, ← Real.sin_sub_pi]
    have := half_le_ramp hp
    exact mul_nonneg hh.1 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]))

theorem continuousWithinAt_stairArgBelow {p : ℝ × ℝ} (hp : p.2 ≤ 0) (h : stair p ≠ 0) :
    ContinuousWithinAt stairArgBelow {q | q.2 ≤ 0} p := by
  set k := ⌊p.1 + 1 / 2⌋
  have h0 : chord (ramp (2 * (p.1 - k))) (ramp p.2) ≠ 0 := fun e => h (by
    simp only [stair, stairStep]; rw [e, mul_zero])
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := stepArgBelow k) ?_ ?_ rfl
  · refine ContinuousAt.continuousWithinAt ?_
    unfold stepArgBelow
    refine ContinuousAt.add (Continuous.continuousAt (by
      have := continuous_ramp; fun_prop)) ?_
    refine ((ContinuousAt.add ?_ continuousAt_const)).div_const _
    refine (Complex.continuousAt_arg ((mem_slitPlane_chord (ramp_mem _) h0).1 hp)).comp
      (f := fun q : ℝ × ℝ => -Complex.I * chord (ramp (2 * (q.1 - k))) (ramp q.2))
      (Continuous.continuousAt ?_)
    have := continuous_ramp
    have := continuous_turns
    unfold chord
    fun_prop
  · filter_upwards [nhdsWithin_le_nhds (eventually_step p), self_mem_nhdsWithin] with q hq hq'
    exact (stair_eq_step hq).2.1 hq'

theorem continuousWithinAt_stairArgAbove {p : ℝ × ℝ} (hp : 0 ≤ p.2) (h : stair p ≠ 0) :
    ContinuousWithinAt stairArgAbove {q | 0 ≤ q.2} p := by
  set k := ⌊p.1 + 1 / 2⌋
  have h0 : chord (ramp (2 * (p.1 - k))) (ramp p.2) ≠ 0 := fun e => h (by
    simp only [stair, stairStep]; rw [e, mul_zero])
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := stepArgAbove k) ?_ ?_ rfl
  · refine ContinuousAt.continuousWithinAt ?_
    unfold stepArgAbove
    refine ContinuousAt.add (Continuous.continuousAt (by
      have := continuous_ramp; fun_prop)) ?_
    refine ((ContinuousAt.sub ?_ continuousAt_const)).div_const _
    refine (Complex.continuousAt_arg ((mem_slitPlane_chord (ramp_mem _) h0).2 hp)).comp
      (f := fun q : ℝ × ℝ => Complex.I * chord (ramp (2 * (q.1 - k))) (ramp q.2))
      (Continuous.continuousAt ?_)
    have := continuous_ramp
    have := continuous_turns
    unfold chord
    fun_prop
  · filter_upwards [nhdsWithin_le_nhds (eventually_step p), self_mem_nhdsWithin] with q hq hq'
    exact (stair_eq_step hq).2.2 hq'

theorem norm_mul_turns_arg (z : ℂ) : (‖z‖ : ℂ) * turns (z.arg / (2 * π)) = z := by
  rw [turns, show (2 * π * ((z.arg / (2 * π) : ℝ) : ℂ) * Complex.I) = z.arg * Complex.I by
    push_cast; field_simp, Complex.norm_mul_exp_arg_mul_I]

/-- The staircase has these arguments, in turns. -/
theorem stair_eq_norm_mul (p : ℝ × ℝ) :
    (‖stair p‖ : ℂ) * turns (stairArgBelow p) = stair p ∧
      (‖stair p‖ : ℂ) * turns (stairArgAbove p) = stair p := by
  set k := ⌊p.1 + 1 / 2⌋
  set c := chord (ramp (2 * (p.1 - k))) (ramp p.2)
  have hn : ‖stair p‖ = ‖c‖ := by
    simp only [stair, stairStep, norm_mul, norm_turns, one_mul]; rfl
  have hI : turns (1 / 4) = Complex.I := by
    rw [turns, show (2 * π * ((1 / 4 : ℝ) : ℂ) * Complex.I) = π / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hs : stair p = turns ((k - 1) * ramp p.2) * c := rfl
  rw [hn]
  constructor
  · show (‖c‖ : ℂ) * turns ((k - 1) * ramp p.2 + ((-Complex.I * c).arg + π / 2) / (2 * π)) = _
    rw [show ((-Complex.I * c).arg + π / 2) / (2 * π) = (-Complex.I * c).arg / (2 * π) + 1 / 4 by
      field_simp; ring, turns_add, turns_add, hI, show ‖c‖ = ‖-Complex.I * c‖ by simp]
    linear_combination (turns ((k - 1) * ramp p.2) * Complex.I) * norm_mul_turns_arg (-Complex.I * c)
      + (-turns ((k - 1) * ramp p.2) * c) * Complex.I_mul_I + hs.symm
  · show (‖c‖ : ℂ) * turns ((k - 1) * (ramp p.2 - 1) + ((Complex.I * c).arg - π / 2) / (2 * π)) = _
    rw [show (k - 1 : ℝ) * (ramp p.2 - 1) + ((Complex.I * c).arg - π / 2) / (2 * π) =
        ((-(k - 1) : ℤ) : ℝ) + ((k - 1) * ramp p.2 + ((Complex.I * c).arg / (2 * π) + -(1 / 4))) by
      push_cast; field_simp; ring, turns_add, turns_add, turns_add, turns_int, one_mul,
      ← conj_turns, hI, Complex.conj_I, show ‖c‖ = ‖Complex.I * c‖ by simp]
    linear_combination (-turns ((k - 1) * ramp p.2) * Complex.I) * norm_mul_turns_arg (Complex.I * c)
      + (-turns ((k - 1) * ramp p.2) * c) * Complex.I_mul_I + hs.symm

theorem stairArg_eq_of_band {p : ℝ × ℝ} :
    (p.2 ≤ -(1 / 2) → stairArgBelow p = 0) ∧ (1 / 2 ≤ p.2 → stairArgAbove p = 0) := by
  constructor <;> intro h
  · simp only [stairArgBelow, stepArgBelow, ramp_of_le h]
    rw [show chord (ramp (2 * (p.1 - ⌊p.1 + 1 / 2⌋))) 0 = 1 by simp [chord, turns_zero]]
    simp [Complex.arg_neg_I]
  · simp only [stairArgAbove, stepArgAbove, ramp_of_ge h]
    rw [show chord (ramp (2 * (p.1 - ⌊p.1 + 1 / 2⌋))) 1 = 1 by
      simpa using chord_int (ramp (2 * (p.1 - ⌊p.1 + 1 / 2⌋))) 1]
    simp [Complex.arg_I]

/-- Along the core the two arguments differ by the integer part. -/
theorem stairArgAbove_sub_stairArgBelow {x : ℝ} (h : ∀ k : ℤ, x ≠ k) :
    stairArgAbove (x, 0) - stairArgBelow (x, 0) = -(⌊x⌋ : ℝ) := by
  set k := ⌊x + 1 / 2⌋ with hk
  set η := ramp (2 * (x - k))
  have hc : chord η (ramp 0) = ((1 - 2 * η : ℝ) : ℂ) := by
    rw [ramp_eq_half_iff.2 rfl, chord, turns, show (2 * π * ((1 / 2 : ℝ) : ℂ) * Complex.I) =
      π * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    push_cast
    ring
  have hk1 := Int.floor_le (x + 1 / 2)
  have hk2 := Int.lt_floor_add_one (x + 1 / 2)
  rw [← hk] at hk1 hk2
  simp only [stairArgAbove, stairArgBelow, stepArgAbove, stepArgBelow, ← hk]
  rw [hc]
  rcases lt_or_gt_of_ne (h k) with hlt | hgt
  · have hfl : ⌊x⌋ = k - 1 := by rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
    have hpos : 0 < 1 - 2 * η := by
      have := ramp_le_half (show 2 * (x - k) ≤ 0 by linarith)
      rcases this.lt_or_eq with e | e
      · linarith
      · exact absurd (ramp_eq_half_iff.1 e) (by intro e'; linarith)
    rw [mul_comm Complex.I, mul_comm (-Complex.I), Complex.arg_real_mul _ hpos,
      Complex.arg_real_mul _ hpos, Complex.arg_I, Complex.arg_neg_I, hfl]
    push_cast; ring
  · have hfl : ⌊x⌋ = k := by rw [Int.floor_eq_iff]; exact ⟨hgt.le, by linarith⟩
    have hpos : 0 < 2 * η - 1 := by
      have := half_le_ramp (show 0 ≤ 2 * (x - k) by linarith)
      rcases this.lt_or_eq with e | e
      · linarith
      · exact absurd (ramp_eq_half_iff.1 e.symm) (by intro e'; linarith)
    rw [show Complex.I * ((1 - 2 * η : ℝ) : ℂ) = ((2 * η - 1 : ℝ) : ℂ) * -Complex.I by
        push_cast; ring,
      show -Complex.I * ((1 - 2 * η : ℝ) : ℂ) = ((2 * η - 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ hpos, Complex.arg_real_mul _ hpos, Complex.arg_I, Complex.arg_neg_I,
      hfl]
    field_simp
    ring

/-- The derivative of the staircase at its zero `k`. -/
theorem hasFDerivAt_stair (k : ℤ) :
    HasFDerivAt stair (turns ((k - 1) * (1 / 2)) •
      ((-4 : ℂ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
        (-(π * Complex.I)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ)))
      ((k : ℝ), (0 : ℝ)) := by
  have hσ : HasFDerivAt (fun q : ℝ × ℝ => ramp q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((k : ℝ), (0 : ℝ)) := by
    have h0 := hasDerivAt_ramp_zero.hasFDerivAt.comp ((k : ℝ), (0 : ℝ))
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((k : ℝ), (0 : ℝ))))
    refine h0.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => by simp
  have hη : HasFDerivAt (fun q : ℝ × ℝ => ramp (2 * (q.1 - k)))
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((k : ℝ), (0 : ℝ)) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => 2 * (q.1 - k))
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((k : ℝ), (0 : ℝ)) :=
      (hasFDerivAt_fst.sub_const _).const_mul 2
    have h2 := (show HasDerivAt ramp 1 (2 * (((k : ℝ), (0 : ℝ)).1 - k)) by
      simpa using hasDerivAt_ramp_zero).hasFDerivAt.comp ((k : ℝ), (0 : ℝ)) h1
    refine h2.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => by simp
  set τ : ℂ := turns ((k - 1) * (1 / 2)) with hτ
  have hturn : ∀ (g : ℝ × ℝ → ℝ) (g' : ℝ × ℝ →L[ℝ] ℝ), HasFDerivAt g g' ((k : ℝ), (0 : ℝ)) →
      HasFDerivAt (fun q => turns (g q)) (g'.smulRight (turns (g (k, 0)) * (2 * π * Complex.I)))
        ((k : ℝ), (0 : ℝ)) := fun g g' hg => by
    have h1 : HasDerivAt turns (turns (g (k, 0)) * (2 * π * Complex.I)) (g (k, 0)) := by
      have h2 := (((Complex.ofRealCLM.hasDerivAt (x := g (k, 0))).const_mul (2 * (π : ℂ))).mul_const
        Complex.I).cexp
      exact h2.congr_deriv (by simp [turns])
    refine (h1.hasFDerivAt.comp ((k : ℝ), (0 : ℝ)) hg).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => by simp
  have hA := hturn _ _ (hσ.const_mul ((k : ℝ) - 1))
  have hC := hturn _ _ hσ
  have hB := (Complex.ofRealCLM.hasFDerivAt.comp ((k : ℝ), (0 : ℝ)) hη)
  have h := hA.mul (((hB.const_sub 1)).add (hB.mul hC))
  have hhalf : turns (1 / 2) = -1 := by
    rw [turns, show (2 * π * ((1 / 2 : ℝ) : ℂ) * Complex.I) = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · refine ContinuousLinearMap.ext fun a => ?_
    simp [ramp_eq_half_iff.2, hτ]
    ring_nf
    rw [hhalf]
    ring
  · filter_upwards [eventually_step ((k : ℝ), (0 : ℝ))] with q hq
    have e : ⌊(k : ℝ) + 1 / 2⌋ = k := by
      rw [Int.floor_eq_iff]; exact ⟨by linarith, by linarith⟩
    rw [(stair_eq_step hq).1, e]
    simp [stairStep, chord]

/-! ### The arc from `s` to `t` -/

open Classical in
/-- The phase of the arc from the angle `s` to the angle `t`. -/
def bandFactor (s t : ℝ) (p : ℝ × ℝ) : ℂ :=
  if ∃ m : ℤ, t = s + m * (2 * π) then turns ((crossCount 0 s t : ℝ) * ramp p.2)
  else stair ((t - p.1) / (2 * π), p.2) * conj (stair ((s - p.1) / (2 * π), p.2))

/-- The argument of the phase at and below the core, in turns. -/
def bandArgBelow (s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  stairArgBelow ((t - p.1) / (2 * π), p.2) - stairArgBelow ((s - p.1) / (2 * π), p.2)

/-- The argument of the phase at and above the core, in turns. -/
def bandArgAbove (s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  stairArgAbove ((t - p.1) / (2 * π), p.2) - stairArgAbove ((s - p.1) / (2 * π), p.2)

theorem crossCount_of_eq {s t θ : ℝ} {m : ℤ} (h : t = s + m * (2 * π)) : crossCount θ s t = m := by
  have h2 : (t - θ) / (2 * π) = (s - θ) / (2 * π) + m := by rw [h]; field_simp; ring
  rw [crossCount, h2, Int.floor_add_intCast]; ring

theorem bandFactor_periodic (s t θ δ : ℝ) :
    bandFactor s t (θ + 2 * π, δ) = bandFactor s t (θ, δ) := by
  by_cases h : ∃ m : ℤ, t = s + m * (2 * π)
  · simp [bandFactor, h]
  · have e : ∀ u : ℝ, (u - (θ + 2 * π)) / (2 * π) = (u - θ) / (2 * π) + (-1 : ℤ) := fun u => by
      field_simp; push_cast; ring
    simp only [bandFactor, if_neg h, e, stair_add_int, map_mul, conj_turns]
    have e2 : turns ((-1 : ℤ) * ramp δ) * turns (-((-1 : ℤ) * ramp δ)) = 1 := by
      rw [← turns_add, add_neg_cancel, turns_zero]
    linear_combination (stair ((t - θ) / (2 * π), δ) * conj (stair ((s - θ) / (2 * π), δ))) * e2

theorem bandArgBelow_periodic (s t θ δ : ℝ) :
    bandArgBelow s t (θ + 2 * π, δ) = bandArgBelow s t (θ, δ) := by
  have e : ∀ u : ℝ, (u - (θ + 2 * π)) / (2 * π) = (u - θ) / (2 * π) + (-1 : ℤ) := fun u => by
    field_simp; push_cast; ring
  simp only [bandArgBelow, e, stairArgBelow_add_int]
  ring

theorem bandArgAbove_periodic (s t θ δ : ℝ) :
    bandArgAbove s t (θ + 2 * π, δ) = bandArgAbove s t (θ, δ) := by
  have e : ∀ u : ℝ, (u - (θ + 2 * π)) / (2 * π) = (u - θ) / (2 * π) + (-1 : ℤ) := fun u => by
    field_simp; push_cast; ring
  simp only [bandArgAbove, e, stairArgAbove_add_int]
  ring

theorem bandArg_of_eq {s t : ℝ} {m : ℤ} (h : t = s + m * (2 * π)) (p : ℝ × ℝ) :
    bandArgBelow s t p = m * ramp p.2 ∧ bandArgAbove s t p = m * (ramp p.2 - 1) := by
  have e : (t - p.1) / (2 * π) = (s - p.1) / (2 * π) + m := by rw [h]; field_simp; ring
  simp only [bandArgBelow, bandArgAbove, e, stairArgBelow_add_int, stairArgAbove_add_int]
  exact ⟨by ring, by ring⟩

theorem continuous_bandFactor (s t : ℝ) : Continuous (bandFactor s t) := by
  by_cases h : ∃ m : ℤ, t = s + m * (2 * π)
  · simp only [funext fun p => show bandFactor s t p = _ from if_pos h]
    exact continuous_turns.comp (continuous_const.mul (continuous_ramp.comp continuous_snd))
  · simp only [funext fun p => show bandFactor s t p = _ from if_neg h]
    exact (continuous_stair.comp (by fun_prop)).mul
      (Complex.continuous_conj.comp (continuous_stair.comp (by fun_prop)))

theorem bandFactor_eq_one {s t : ℝ} {p : ℝ × ℝ} (h : 1 / 2 ≤ |p.2|) : bandFactor s t p = 1 := by
  by_cases hm : ∃ m : ℤ, t = s + m * (2 * π)
  · rw [bandFactor, if_pos hm]
    rcases le_abs'.1 h with h | h
    · simp [ramp_of_le h, turns_zero]
    · rw [ramp_of_ge h, mul_one, turns_int]
  · simp [bandFactor, if_neg hm, stair_eq_one (p := ((t - p.1) / (2 * π), p.2)) h,
      stair_eq_one (p := ((s - p.1) / (2 * π), p.2)) h]

/-- The phase vanishes at the two ends of the arc only, if they differ on the circle. -/
theorem bandFactor_eq_zero_iff {s t : ℝ} {p : ℝ × ℝ} :
    bandFactor s t p = 0 ↔ (∀ m : ℤ, t ≠ s + m * (2 * π)) ∧ p.2 = 0 ∧
      ((∃ m : ℤ, p.1 = s + m * (2 * π)) ∨ ∃ m : ℤ, p.1 = t + m * (2 * π)) := by
  by_cases h : ∃ m : ℤ, t = s + m * (2 * π)
  · simp only [bandFactor, if_pos h, turns_ne_zero, false_iff, not_and]
    exact fun hm => absurd h fun ⟨m, e⟩ => hm m e
  have key : ∀ u : ℝ, (∃ k : ℤ, (u - p.1) / (2 * π) = k) ↔ ∃ m : ℤ, p.1 = u + m * (2 * π) :=
    fun u => ⟨fun ⟨k, hk⟩ => ⟨-k, by rw [div_eq_iff Real.two_pi_pos.ne'] at hk; push_cast; linarith⟩,
      fun ⟨m, hm⟩ => ⟨-m, by rw [hm]; field_simp; push_cast; ring⟩⟩
  simp only [bandFactor, if_neg h, mul_eq_zero, map_eq_zero, stair_eq_zero_iff, key]
  push Not at h
  exact ⟨fun hh => hh.elim (fun e => ⟨h, e.1, Or.inr e.2⟩) fun e => ⟨h, e.1, Or.inl e.2⟩,
    fun ⟨_, h0, hh⟩ => hh.elim (fun e => Or.inr ⟨h0, e⟩) fun e => Or.inl ⟨h0, e⟩⟩

/-- Where the arc does not begin or end, the ends differ or the phase is nowhere zero. -/
theorem stair_ne_zero_of_bandFactor {s t : ℝ} {p : ℝ × ℝ} (h : bandFactor s t p ≠ 0) :
    (∃ m : ℤ, t = s + m * (2 * π)) ∨
      (stair ((t - p.1) / (2 * π), p.2) ≠ 0 ∧ stair ((s - p.1) / (2 * π), p.2) ≠ 0) := by
  by_cases hm : ∃ m : ℤ, t = s + m * (2 * π)
  · exact Or.inl hm
  · simp only [bandFactor, if_neg hm, ne_eq, mul_eq_zero, map_eq_zero, not_or] at h
    exact Or.inr h

theorem continuousWithinAt_bandArgBelow {s t : ℝ} {p : ℝ × ℝ} (hp : p.2 ≤ 0)
    (h : bandFactor s t p ≠ 0) :
    ContinuousWithinAt (bandArgBelow s t) {q | q.2 ≤ 0} p := by
  rcases stair_ne_zero_of_bandFactor h with ⟨m, hm⟩ | ⟨ht, hs⟩
  · simp only [funext fun q => (bandArg_of_eq hm q).1]
    exact (continuous_const.mul (continuous_ramp.comp continuous_snd)).continuousWithinAt
  · exact ((continuousWithinAt_stairArgBelow (p := ((t - p.1) / (2 * π), p.2)) hp ht).comp
      (f := fun q : ℝ × ℝ => ((t - q.1) / (2 * π), q.2)) (by fun_prop) fun q hq => hq).sub
      ((continuousWithinAt_stairArgBelow (p := ((s - p.1) / (2 * π), p.2)) hp hs).comp
      (f := fun q : ℝ × ℝ => ((s - q.1) / (2 * π), q.2)) (by fun_prop) fun q hq => hq)

theorem continuousWithinAt_bandArgAbove {s t : ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.2)
    (h : bandFactor s t p ≠ 0) :
    ContinuousWithinAt (bandArgAbove s t) {q | 0 ≤ q.2} p := by
  rcases stair_ne_zero_of_bandFactor h with ⟨m, hm⟩ | ⟨ht, hs⟩
  · simp only [funext fun q => (bandArg_of_eq hm q).2]
    exact (continuous_const.mul
      ((continuous_ramp.comp continuous_snd).sub continuous_const)).continuousWithinAt
  · exact ((continuousWithinAt_stairArgAbove (p := ((t - p.1) / (2 * π), p.2)) hp ht).comp
      (f := fun q : ℝ × ℝ => ((t - q.1) / (2 * π), q.2)) (by fun_prop) fun q hq => hq).sub
      ((continuousWithinAt_stairArgAbove (p := ((s - p.1) / (2 * π), p.2)) hp hs).comp
      (f := fun q : ℝ × ℝ => ((s - q.1) / (2 * π), q.2)) (by fun_prop) fun q hq => hq)

/-- The phase has these arguments, in turns. -/
theorem bandFactor_eq_norm_mul (s t : ℝ) (p : ℝ × ℝ) :
    (‖bandFactor s t p‖ : ℂ) * turns (bandArgBelow s t p) = bandFactor s t p ∧
      (‖bandFactor s t p‖ : ℂ) * turns (bandArgAbove s t p) = bandFactor s t p := by
  by_cases h : ∃ m : ℤ, t = s + m * (2 * π)
  · obtain ⟨m, hm⟩ := h
    simp only [(bandArg_of_eq hm p).1, (bandArg_of_eq hm p).2, bandFactor,
      if_pos (⟨m, hm⟩ : ∃ m : ℤ, t = s + m * (2 * π)), crossCount_of_eq hm, norm_turns,
      Complex.ofReal_one, one_mul, true_and]
    rw [mul_sub, mul_one, sub_eq_add_neg, turns_add, ← Int.cast_neg, turns_int, mul_one]
  · simp only [bandFactor, if_neg h, bandArgBelow, bandArgAbove, norm_mul, RCLike.norm_conj,
      Complex.ofReal_mul]
    obtain ⟨a1, a2⟩ := stair_eq_norm_mul ((t - p.1) / (2 * π), p.2)
    obtain ⟨b1, b2⟩ := stair_eq_norm_mul ((s - p.1) / (2 * π), p.2)
    constructor
    · rw [sub_eq_add_neg (stairArgBelow _), turns_add, ← conj_turns]
      conv_rhs => rw [← a1, ← b1, map_mul, Complex.conj_ofReal]
      ring
    · rw [sub_eq_add_neg (stairArgAbove _), turns_add, ← conj_turns]
      conv_rhs => rw [← a2, ← b2, map_mul, Complex.conj_ofReal]
      ring

theorem bandArgBelow_eq_zero {s t : ℝ} {p : ℝ × ℝ} (h : p.2 ≤ -(1 / 2)) :
    bandArgBelow s t p = 0 := by
  rw [bandArgBelow, (stairArg_eq_of_band (p := ((t - p.1) / (2 * π), p.2))).1 h,
    (stairArg_eq_of_band (p := ((s - p.1) / (2 * π), p.2))).1 h, sub_zero]

theorem bandArgAbove_eq_zero {s t : ℝ} {p : ℝ × ℝ} (h : 1 / 2 ≤ p.2) :
    bandArgAbove s t p = 0 := by
  rw [bandArgAbove, (stairArg_eq_of_band (p := ((t - p.1) / (2 * π), p.2))).2 h,
    (stairArg_eq_of_band (p := ((s - p.1) / (2 * π), p.2))).2 h, sub_zero]

/-- Along the core the two arguments differ by the passages of the arc. -/
theorem bandArgAbove_sub_bandArgBelow {s t θ : ℝ} (h : bandFactor s t (θ, 0) ≠ 0) :
    bandArgAbove s t (θ, 0) - bandArgBelow s t (θ, 0) = -(crossCount θ s t : ℝ) := by
  rcases stair_ne_zero_of_bandFactor h with ⟨m, hm⟩ | ⟨ht, hs⟩
  · rw [(bandArg_of_eq hm _).1, (bandArg_of_eq hm _).2, crossCount_of_eq hm]; ring
  · have ht' : ∀ k : ℤ, (t - θ) / (2 * π) ≠ k := fun k e => ht (stair_eq_zero_iff.2 ⟨rfl, k, e⟩)
    have hs' : ∀ k : ℤ, (s - θ) / (2 * π) ≠ k := fun k e => hs (stair_eq_zero_iff.2 ⟨rfl, k, e⟩)
    simp only [bandArgAbove, bandArgBelow, crossCount]
    push_cast
    linarith [stairArgAbove_sub_stairArgBelow ht', stairArgAbove_sub_stairArgBelow hs']

/-- A continuous factor times a differentiable function is differentiable at its zeros. -/
theorem hasFDerivAt_mul_zero {F G : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ} {x₀ : ℝ × ℝ}
    (hF : ContinuousAt F x₀) (hG : HasFDerivAt G L x₀) (h0 : G x₀ = 0) :
    HasFDerivAt (fun x => F x * G x) (F x₀ • L) x₀ := by
  have h1 : G =O[𝓝 x₀] fun x => x - x₀ := by simpa [h0] using hG.isBigO_sub
  have h2 : (fun x => (F x - F x₀) * G x) =o[𝓝 x₀] fun x => x - x₀ := by
    have h3 : (fun x => F x - F x₀) =o[𝓝 x₀] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hF.tendsto)
    have h4 := h3.mul_isBigO h1.norm_right
    simpa [isLittleO_norm_right] using h4
  have h5 := hasFDerivAt_iff_isLittleO.1 (hG.const_mul (F x₀))
  refine hasFDerivAt_iff_isLittleO.2 ((h2.add h5).congr_left fun x => ?_)
  simp [h0]
  ring

/-- The model of a positive zero in band coordinates. -/
def positiveModel : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 / π : ℝ) : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((π : ℂ) * Complex.I)

/-- At the start of the arc the phase has a positive zero. -/
theorem hasFDerivAt_bandFactor_start {s t : ℝ} (h : ∀ m : ℤ, t ≠ s + m * (2 * π)) (m : ℤ) :
    ∃ C : ℂ, C ≠ 0 ∧
      HasFDerivAt (bandFactor s t) (C • positiveModel) (s + m * (2 * π), 0) := by
  set p₀ : ℝ × ℝ := (s + m * (2 * π), 0) with hp₀
  have hne : ¬ ∃ k : ℤ, t = s + k * (2 * π) := fun ⟨k, e⟩ => h k e
  set A : ℂ := stair ((t - p₀.1) / (2 * π), 0) with hAdef
  have hA : A ≠ 0 := fun e => by
    obtain ⟨-, k, hk⟩ := stair_eq_zero_iff.1 e
    have hk' : (t - p₀.1) / (2 * π) = k := hk
    rw [div_eq_iff Real.two_pi_pos.ne'] at hk'
    refine h (k + m) ?_
    simp only [hp₀] at hk'
    push_cast; linarith
  have hd : HasFDerivAt (fun q : ℝ × ℝ => ((s - q.1) / (2 * π), q.2))
      (((-(2 * π)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀ := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    simp only [div_eq_mul_inv]
    refine ((hasFDerivAt_fst.const_sub s).mul_const (2 * π)⁻¹).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => by simp
  have hk : ((s - p₀.1) / (2 * π), p₀.2) = (((-m : ℤ) : ℝ), (0 : ℝ)) := by
    simp only [hp₀]; refine Prod.ext ?_ rfl; field_simp; push_cast; ring
  have h1 := HasFDerivAt.comp (g := stair) p₀ (hk ▸ hasFDerivAt_stair (-m)) hd
  have h2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp p₀ h1
  -- a continuous factor times a zero
  have h3 := (hasFDerivAt_mul_zero (F := fun q : ℝ × ℝ => stair ((t - q.1) / (2 * π), q.2))
    (continuous_stair.comp (by fun_prop)).continuousAt h2 (by
      simp only [Function.comp_apply]
      rw [show stair ((s - p₀.1) / (2 * π), p₀.2) = 0 by
        rw [hk]; exact stair_eq_zero_iff.2 ⟨rfl, -m, rfl⟩, map_zero]))
  refine ⟨A * conj (turns (((-m : ℤ) - 1) * (1 / 2))), mul_ne_zero hA (by simp [turns_ne_zero]),
    (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)⟩
  · refine ContinuousLinearMap.ext fun a => ?_
    simp [positiveModel, hAdef, hp₀, map_ofNat]
    field_simp
    ring
  · simp [bandFactor, if_neg hne]

/-- At the end of the arc the phase has a negative zero. -/
theorem hasFDerivAt_bandFactor_end {s t : ℝ} (h : ∀ m : ℤ, t ≠ s + m * (2 * π)) (m : ℤ) :
    ∃ C : ℂ, C ≠ 0 ∧ HasFDerivAt (bandFactor s t)
      (C • (Complex.conjCLE.toContinuousLinearMap.comp positiveModel)) (t + m * (2 * π), 0) := by
  set p₀ : ℝ × ℝ := (t + m * (2 * π), 0) with hp₀
  have hne : ¬ ∃ k : ℤ, t = s + k * (2 * π) := fun ⟨k, e⟩ => h k e
  set B : ℂ := stair ((s - p₀.1) / (2 * π), 0) with hBdef
  have hB : B ≠ 0 := fun e => by
    obtain ⟨-, k, hk⟩ := stair_eq_zero_iff.1 e
    have hk' : (s - p₀.1) / (2 * π) = k := hk
    rw [div_eq_iff Real.two_pi_pos.ne'] at hk'
    refine h (-(k + m)) ?_
    simp only [hp₀] at hk'
    push_cast; linarith
  have hd : HasFDerivAt (fun q : ℝ × ℝ => ((t - q.1) / (2 * π), q.2))
      (((-(2 * π)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p₀ := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    simp only [div_eq_mul_inv]
    refine ((hasFDerivAt_fst.const_sub t).mul_const (2 * π)⁻¹).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => by simp
  have hk : ((t - p₀.1) / (2 * π), p₀.2) = (((-m : ℤ) : ℝ), (0 : ℝ)) := by
    simp only [hp₀]; refine Prod.ext ?_ rfl; field_simp; push_cast; ring
  have h1 := HasFDerivAt.comp (g := stair) p₀ (hk ▸ hasFDerivAt_stair (-m)) hd
  have h3 := hasFDerivAt_mul_zero
    (F := fun q : ℝ × ℝ => conj (stair ((s - q.1) / (2 * π), q.2)))
    (Complex.continuous_conj.comp (continuous_stair.comp (by fun_prop))).continuousAt h1 (by
      simp only [Function.comp_apply]
      rw [show ((t - p₀.1) / (2 * π), p₀.2) = (((-m : ℤ) : ℝ), (0 : ℝ)) from hk]
      exact stair_eq_zero_iff.2 ⟨rfl, -m, rfl⟩)
  refine ⟨conj B * turns (((-m : ℤ) - 1) * (1 / 2)), mul_ne_zero (by simp [hB]) (turns_ne_zero _),
    (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)⟩
  · refine ContinuousLinearMap.ext fun a => ?_
    simp [positiveModel, hBdef, hp₀, map_ofNat]
    field_simp
    ring
  · simp [bandFactor, if_neg hne, mul_comm]

end Sutured.CountedSpinc
