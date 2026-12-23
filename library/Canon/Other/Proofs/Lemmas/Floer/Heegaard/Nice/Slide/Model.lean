import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Site
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band

/-!
# The model of a band sum in the plane

In the domain of a slide site the new circle is a closed loop which runs along `y = 0` and
`y = 5/2` and crosses from one line to the other inside the bridges. Over each point between its
two extreme values of `x` it has two points, at the heights `loopLow` and `loopHigh`.

## Main results

* `Canon.Floer.Heegaard.Slide.loop_mem_bridgeDomain`: the loop lies in the domain;
* `Canon.Floer.Heegaard.Slide.loop_injective_mod`, `Canon.Floer.Heegaard.Slide.loop_velocity`: it
  is a regular simple loop, also up to integer translations;
* `Canon.Floer.Heegaard.Slide.exists_loop_eq_iff`: its points are the two graphs.
-/

open Set Filter Function
open scoped ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

variable {r : ℝ}

/-- The amplitude of the loop along the lines. -/
def amplitude (r : ℝ) : ℝ := 1 / 2 - r / 4

/-- The first coordinate of the loop. -/
def loopX (r s : ℝ) : ℝ := 1 / 2 - amplitude r * Real.cos s

/-- The second coordinate of the loop: it is `0` or `5/2` off the two bridges. -/
def loopY (r s : ℝ) : ℝ := 5 / 2 * Band.step (2 * Real.sin s / r)

/-- The loop. -/
def loop (r s : ℝ) : ℝ × ℝ := (loopX r s, loopY r s)

/-- The amplitude is positive. -/
theorem amplitude_pos (hr : r ≤ 1 / 8) : 0 < amplitude r := by
  rw [amplitude]; linarith

/-- The loop is smooth. -/
theorem contDiff_loop (r : ℝ) : ContDiff ℝ ∞ (loop r) :=
  (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).prodMk
    (contDiff_const.mul
      (Band.contDiff_step.comp ((contDiff_const.mul Real.contDiff_sin).div_const r)))

/-- The loop has period `2 * π`. -/
theorem loop_periodic (r : ℝ) : Periodic (loop r) (2 * π) := fun s => by
  simp [loop, loopX, loopY]

/-- The step has values between zero and one. -/
theorem step_mem_Icc (u : ℝ) : Band.step u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The step is one from one half on. -/
theorem step_eq_one {u : ℝ} (hu : 1 / 2 ≤ u) : Band.step u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is zero up to minus one half. -/
theorem step_eq_zero {u : ℝ} (hu : u ≤ -(1 / 2)) : Band.step u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step takes the value one half at zero. -/
theorem step_zero : Band.step 0 = 1 / 2 := by
  have := Band.step_neg 0
  rw [neg_zero] at this
  linarith

/-- The step has slope two at zero. -/
theorem hasDerivAt_step_zero : HasDerivAt Band.step 2 0 := by
  refine HasDerivAt.comp_add_const 0 (1 / 2) ?_
  rw [zero_add]
  exact smoothTransition_hasDerivAt_half

/-- The step exceeds one half at positive arguments. -/
theorem half_lt_step {u : ℝ} (hu : 0 < u) : 1 / 2 < Band.step u := by
  have h : Band.step (-u) < 1 / 2 := smoothTransition_lt_half (by linarith)
  rw [Band.step_neg] at h
  linarith

/-- The loop runs at heights between zero and five halves. -/
theorem loopY_mem_Icc (r s : ℝ) : loopY r s ∈ Icc (0 : ℝ) (5 / 2) := by
  obtain ⟨h1, h2⟩ := step_mem_Icc (2 * Real.sin s / r)
  constructor <;> rw [loopY] <;> linarith

/-- The horizontal coordinate of the loop stays in the period it slides over. -/
theorem loopX_mem_Icc (hr : r ≤ 1 / 8) (s : ℝ) :
    loopX r s ∈ Icc (r / 4) (1 - r / 4) := by
  have := amplitude_pos hr
  constructor <;> simp only [loopX, amplitude] <;>
    nlinarith [Real.neg_one_le_cos s, Real.cos_le_one s]

/-- Where the loop is at neither of the two lines its first coordinate is near an integer. -/
theorem exists_abs_loopX_sub_lt (hr : 0 < r) (hr' : r ≤ 1 / 8) {s : ℝ}
    (h0 : loopY r s ≠ 0) (h1 : loopY r s ≠ 5 / 2) : ∃ n : ℤ, |loopX r s - n| < r / 2 := by
  have hs : |2 * Real.sin s / r| < 1 / 2 := by
    by_contra! h
    rcases le_abs.1 h with h | h
    · exact h1 (by rw [loopY, step_eq_one h, mul_one])
    · exact h0 (by rw [loopY, step_eq_zero (by linarith), mul_zero])
  rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr, abs_mul, abs_two] at hs
  have hsq : Real.sin s ^ 2 < (r / 4) ^ 2 := by
    rw [← sq_abs (Real.sin s)]
    exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
  have key := Real.sin_sq_add_cos_sq s
  have ha := amplitude_pos hr'
  rcases le_total 0 (Real.cos s) with hc | hc
  · refine ⟨0, ?_⟩
    have h3 : 1 - Real.cos s ≤ (r / 4) ^ 2 := by nlinarith [Real.cos_le_one s]
    rw [Int.cast_zero, sub_zero, abs_lt]
    constructor <;> simp only [loopX, amplitude] at ha ⊢ <;> nlinarith [Real.cos_le_one s]
  · refine ⟨1, ?_⟩
    have h3 : 1 + Real.cos s ≤ (r / 4) ^ 2 := by nlinarith [Real.neg_one_le_cos s]
    rw [Int.cast_one, abs_lt]
    constructor <;> simp only [loopX, amplitude] at ha ⊢ <;> nlinarith [Real.neg_one_le_cos s]

/-- The loop runs in the domain of a site. -/
theorem loop_mem_bridgeDomain (hr : 0 < r) (hr' : r ≤ 1 / 8) (s : ℝ) :
    loop r s ∈ bridgeDomain r := by
  by_cases h0 : loopY r s = 0
  · exact Or.inl (by show loopY r s < 1; linarith)
  by_cases h1 : loopY r s = 5 / 2
  · exact Or.inr (Or.inl (by show 2 < loopY r s; linarith))
  obtain ⟨n, hn⟩ := exists_abs_loopX_sub_lt hr hr' h0 h1
  exact Or.inr (Or.inr ⟨n, by show |loopX r s - n| < r; linarith⟩)

/-- The loop is simple, also up to integer translations along the lines. -/
theorem loop_injective_mod (hr : 0 < r) (hr' : r ≤ 1 / 8) {s t : ℝ} {n : ℤ}
    (hx : loopX r t = loopX r s + n) (hy : loopY r t = loopY r s) :
    n = 0 ∧ ∃ l : ℤ, t = s + l * (2 * π) := by
  obtain ⟨h1, h2⟩ := loopX_mem_Icc hr' s
  obtain ⟨h3, h4⟩ := loopX_mem_Icc hr' t
  obtain rfl := int_eq_zero_of_abs_lt (m := n) (abs_lt.2 ⟨by linarith, by linarith⟩)
  refine ⟨rfl, ?_⟩
  rw [Int.cast_zero, add_zero] at hx
  have hc : Real.cos t = Real.cos s := by
    have := (amplitude_pos hr').ne'
    simp only [loopX, sub_right_inj] at hx
    exact mul_left_cancel₀ this hx
  obtain ⟨l, hl | hl⟩ := Real.cos_eq_cos_iff.1 hc.symm
  · exact ⟨l, by rw [hl]; ring⟩
  have hsin : Real.sin t = -Real.sin s := by
    rw [hl, show (2 * (l : ℝ) * π - s) = -s + (l : ℤ) * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
  have h0 : Real.sin s = 0 := by
    have h5 : Band.step (2 * Real.sin s / r) = 1 / 2 := by
      have hy' := hy
      rw [loopY, loopY, hsin, mul_neg, neg_div, Band.step_neg] at hy'
      linarith
    rcases lt_trichotomy 0 (2 * Real.sin s / r) with h | h | h
    · linarith [half_lt_step h]
    · have := h.symm
      field_simp at this
      linarith
    · have := half_lt_step (neg_pos.2 h)
      rw [Band.step_neg] at this
      linarith
  obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.1 h0
  exact ⟨l - q, by rw [hl, ← hq]; push_cast; ring⟩

/-- The velocity of the loop. -/
theorem loop_velocity (hr : 0 < r) (hr' : r ≤ 1 / 8) (s : ℝ) :
    ∃ v : ℝ × ℝ, v ≠ 0 ∧ HasDerivAt (loop r) v s := by
  have hX : HasDerivAt (loopX r) (amplitude r * Real.sin s) s :=
    (((Real.hasDerivAt_cos s).const_mul (amplitude r)).const_sub (1 / 2)).congr_deriv (by ring)
  have hY : DifferentiableAt ℝ (loopY r) s :=
    ((contDiff_loop r).snd.differentiable (by simp)) s
  refine ⟨_, fun hv => ?_, hX.prodMk hY.hasDerivAt⟩
  obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
  have hs : Real.sin s = 0 :=
    (mul_eq_zero.1 hv1).resolve_left (amplitude_pos hr').ne'
  have hin : HasDerivAt (fun x => 2 * Real.sin x / r) (2 * Real.cos s / r) s :=
    ((Real.hasDerivAt_sin s).const_mul 2).div_const r
  have hY' : HasDerivAt (loopY r) (5 / 2 * (2 * (2 * Real.cos s / r))) s :=
    ((hasDerivAt_step_zero.comp_of_eq s hin (by simp [hs])).const_mul (5 / 2))
  have hc : Real.cos s ≠ 0 := fun hc => by simpa [hs, hc] using Real.sin_sq_add_cos_sq s
  rw [show (_ : ℝ × ℝ).2 = deriv (loopY r) s from rfl, hY'.deriv] at hv2
  simp [hc, hr.ne'] at hv2

/-- The positive value of the sine over a point of the plane. -/
def loopSine (r x : ℝ) : ℝ := Real.sqrt (1 - ((1 / 2 - x) / amplitude r) ^ 2)

/-- The upper height of the loop over `x`. -/
def loopHigh (r x : ℝ) : ℝ := 5 / 2 * Band.step (2 * loopSine r (Int.fract x) / r)

/-- The lower height of the loop over `x`. -/
def loopLow (r x : ℝ) : ℝ := 5 / 2 - loopHigh r x

/-- The low branch of the loop in closed form. -/
theorem loopLow_eq (r x : ℝ) :
    loopLow r x = 5 / 2 * Band.step (-(2 * loopSine r (Int.fract x) / r)) := by
  rw [loopLow, loopHigh, Band.step_neg]; ring

/-- The points of the loop over the first coordinates between its extreme values. -/
theorem exists_loop_eq_iff (hr : r ≤ 1 / 8) (x y : ℝ) :
    (∃ s, loop r s = (x, y)) ↔ x ∈ Icc (r / 4) (1 - r / 4) ∧
      (y = 5 / 2 * Band.step (2 * loopSine r x / r) ∨
        y = 5 / 2 * Band.step (-(2 * loopSine r x / r))) := by
  have ha := amplitude_pos hr
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hs
    refine ⟨loopX_mem_Icc hr s, ?_⟩
    have hc : (1 / 2 - (loop r s).1) / amplitude r = Real.cos s := by
      simp [loop, loopX, ha.ne']
    rw [loopSine, hc, show 1 - Real.cos s ^ 2 = Real.sin s ^ 2 by
      linarith [Real.sin_sq_add_cos_sq s], Real.sqrt_sq_eq_abs]
    rcases le_total 0 (Real.sin s) with h | h
    · left; rw [abs_of_nonneg h]; rfl
    · right; rw [abs_of_nonpos h, mul_neg, neg_div, neg_neg]; rfl
  · rintro ⟨⟨h1, h2⟩, hy⟩
    set c := (1 / 2 - x) / amplitude r with hc
    have hc1 : -1 ≤ c ∧ c ≤ 1 := by
      rw [hc, le_div_iff₀ ha, div_le_iff₀ ha, amplitude]
      constructor <;> linarith
    have hX : ∀ s, Real.cos s = c → loopX r s = x := fun s hs => by
      rw [loopX, hs, hc]; field_simp; ring
    have hsin : Real.sin (Real.arccos c) = loopSine r x := by
      rw [Real.sin_arccos]; rfl
    rcases hy with rfl | rfl
    · exact ⟨Real.arccos c, Prod.ext (hX _ (Real.cos_arccos hc1.1 hc1.2))
        (by simp [loop, loopY, hsin])⟩
    · refine ⟨-Real.arccos c, Prod.ext (hX _ (by
        rw [Real.cos_neg, Real.cos_arccos hc1.1 hc1.2])) ?_⟩
      simp [loop, loopY, hsin, neg_div]

/-- Over each point between its extreme values the loop has the two heights. -/
theorem exists_loop_eq_sub_int_iff (hr : 0 < r) (hr' : r ≤ 1 / 8) {x y : ℝ} {n : ℤ}
    (h : x - n ∈ Icc (r / 4) (1 - r / 4)) :
    (∃ s, loop r s = (x - n, y)) ↔ y = loopHigh r x ∨ y = loopLow r x := by
  have hf : Int.fract x = x - n :=
    Int.fract_eq_iff.2 ⟨by linarith [h.1], by linarith [h.2], n, by ring⟩
  rw [exists_loop_eq_iff hr', loopLow_eq, loopHigh, hf]
  exact and_iff_right h

/-- Off the half bridges the loop is at the two lines. -/
theorem loopHigh_eq_of_forall (hr : 0 < r) (hr' : r ≤ 1 / 8) {x : ℝ}
    (h : ∀ n : ℤ, r / 2 ≤ |x - n|) : loopHigh r x = 5 / 2 ∧ loopLow r x = 0 := by
  have h1 : r / 2 ≤ Int.fract x := by
    have := h ⌊x⌋
    rwa [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg x)] at this
  have h2 : Int.fract x ≤ 1 - r / 2 := by
    have := h (⌊x⌋ + 1)
    push_cast at this
    rw [← sub_sub, Int.self_sub_floor, abs_sub_comm, abs_of_pos
      (sub_pos.2 (Int.fract_lt_one x))] at this
    linarith
  have ha := amplitude_pos hr'
  have hsq : r / 4 ≤ loopSine r (Int.fract x) := by
    refine Real.le_sqrt_of_sq_le ?_
    set c := (1 / 2 - Int.fract x) / amplitude r with hc
    have hc' : |c| ≤ 1 - r / 2 := by
      rw [hc, abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le, amplitude]
      constructor <;> nlinarith
    nlinarith [abs_nonneg c, sq_abs c]
  have hhigh : loopHigh r x = 5 / 2 := by
    rw [loopHigh, step_eq_one (by rw [le_div_iff₀ hr]; linarith), mul_one]
  exact ⟨hhigh, by rw [loopLow, hhigh, sub_self]⟩

end Canon.Floer.Heegaard.Slide

end
