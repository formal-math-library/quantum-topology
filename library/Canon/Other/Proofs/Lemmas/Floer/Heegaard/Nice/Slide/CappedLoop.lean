import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Model
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchDisc

/-!
# The model loop in the capped plane

Seen in polar coordinates about the centre of the disc which caps `y = 3`, with `3 - y` as radius,
the model loop is deformed to one whose part above the bridges is the parabola
`radius = d / (1 - cos angle)`. Along this loop, outside a middle piece of the circle of radius
three, the ordinate decreases strictly.

## Main definitions

* `Canon.Floer.Heegaard.Slide.capLoop`: the loop in the plane.

## Main results

* `Canon.Floer.Heegaard.Slide.strictAntiOn_capLoop`: its ordinate decreases;
* `Canon.Floer.Heegaard.Slide.capLoop_pi_div_two`: its point on the axis.
-/

open Set Filter Function
open scoped ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

/-- The angle of the loop. -/
def loopAngle (r s : ℝ) : ℝ := 2 * π * loopX r s

/-- The height of the step of the loop. -/
def loopStep (r s : ℝ) : ℝ := Band.step (2 * Real.sin s / r)

/-- The radius of the parabola. -/
def parabola (r d s : ℝ) : ℝ := d / (1 - Real.cos (loopAngle r s))

/-- The radius of the capped loop. -/
def capRadius (r d s : ℝ) : ℝ := 3 * (1 - loopStep r s) + loopStep r s * parabola r d s

/-- The capped loop. -/
def capLoop (r d s : ℝ) : EuclideanSpace ℝ (Fin 2) := turnPolar (loopX r s, capRadius r d s)

variable {r d : ℝ}

theorem capLoop_eq (r d s : ℝ) :
    capLoop r d s = !₂[capRadius r d s * Real.cos (loopAngle r s),
      capRadius r d s * Real.sin (loopAngle r s)] :=
  turnPolar_eq_cos_sin _

theorem loopStep_mem (r s : ℝ) : loopStep r s ∈ Icc (0 : ℝ) 1 := step_mem_Icc _

theorem loopY_eq (r s : ℝ) : loopY r s = 5 / 2 * loopStep r s := rfl

theorem loopStep_eq_one (hr : 0 < r) {s : ℝ} (h : r / 4 ≤ Real.sin s) : loopStep r s = 1 :=
  step_eq_one (by rw [le_div_iff₀ hr]; linarith)

theorem loopStep_eq_zero (hr : 0 < r) {s : ℝ} (h : Real.sin s ≤ -(r / 4)) : loopStep r s = 0 :=
  step_eq_zero (by rw [div_le_iff₀ hr]; linarith)

theorem loopAngle_mem (hr : r ≤ 1 / 8) (s : ℝ) :
    loopAngle r s ∈ Icc (π * r / 2) (2 * π - π * r / 2) := by
  obtain ⟨h1, h2⟩ := loopX_mem_Icc hr s
  have := Real.pi_pos
  constructor <;> rw [loopAngle] <;> nlinarith

theorem loopAngle_eq (r s : ℝ) : loopAngle r s = π - 2 * π * amplitude r * Real.cos s := by
  rw [loopAngle, loopX]; ring

theorem loopAngle_pi_sub (r s : ℝ) : loopAngle r (π - s) = 2 * π - loopAngle r s := by
  rw [loopAngle_eq, loopAngle_eq, Real.cos_pi_sub]; ring

theorem amplitude_le (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    15 / 32 ≤ amplitude r ∧ amplitude r ≤ 1 / 2 := by
  constructor <;> rw [amplitude] <;> linarith

/-- The smallest value of one less the cosine of the angle. -/
def cosGap (r : ℝ) : ℝ := 1 - Real.cos (π * r / 2)

theorem cosGap_pos (hr : 0 < r) (hr' : r ≤ 1 / 8) : 0 < cosGap r := by
  have := Real.pi_pos
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (show π * r / 2 ≤ π by nlinarith)
    (show 0 < π * r / 2 by positivity)
  rw [Real.cos_zero] at h
  rw [cosGap]
  linarith

theorem cosGap_le (hr : 0 < r) (hr' : r ≤ 1 / 8) (s : ℝ) :
    cosGap r ≤ 1 - Real.cos (loopAngle r s) := by
  obtain ⟨h1, h2⟩ := loopAngle_mem hr' s
  have hp := Real.pi_pos
  have h0 : 0 ≤ π * r / 2 := by positivity
  rw [cosGap, sub_le_sub_iff_left]
  rcases le_total (loopAngle r s) π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h h1
  · rw [← Real.cos_two_pi_sub (loopAngle r s)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

theorem one_sub_cos_pos (hr : 0 < r) (hr' : r ≤ 1 / 8) (s : ℝ) :
    0 < 1 - Real.cos (loopAngle r s) :=
  (cosGap_pos hr hr').trans_le (cosGap_le hr hr' s)

theorem parabola_pos (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : 0 < d) (s : ℝ) : 0 < parabola r d s :=
  div_pos hd (one_sub_cos_pos hr hr' s)

/-- The parameter of the parabola is small. -/
structure IsCapParameter (r d : ℝ) : Prop where
  pos : 0 < d
  le : d ≤ r / 4 * cosGap r

theorem parabola_le (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d) (s : ℝ) :
    parabola r d s ≤ r / 4 := by
  rw [parabola, div_le_iff₀ (one_sub_cos_pos hr hr' s)]
  exact hd.le.trans (mul_le_mul_of_nonneg_left (cosGap_le hr hr' s) (by linarith))

theorem capRadius_mem (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d) (s : ℝ) :
    capRadius r d s ∈ Ioc (0 : ℝ) 3 := by
  obtain ⟨h0, h1⟩ := loopStep_mem r s
  have hp := parabola_pos hr hr' hd.pos s
  have hq := parabola_le hr hr' hd s
  rw [capRadius]
  exact ⟨by nlinarith, by nlinarith⟩

theorem contDiff_loopAngle (r : ℝ) : ContDiff ℝ ∞ (loopAngle r) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))

theorem contDiff_loopStep (r : ℝ) : ContDiff ℝ ∞ (loopStep r) :=
  Band.contDiff_step.comp ((contDiff_const.mul Real.contDiff_sin).div_const r)

theorem contDiff_capRadius (hr : 0 < r) (hr' : r ≤ 1 / 8) (d : ℝ) :
    ContDiff ℝ ∞ (capRadius r d) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_loopStep r))).add
    ((contDiff_loopStep r).mul (contDiff_const.div
      (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_loopAngle r)))
      fun s => (one_sub_cos_pos hr hr' s).ne'))

theorem contDiff_capLoop (hr : 0 < r) (hr' : r ≤ 1 / 8) (d : ℝ) : ContDiff ℝ ∞ (capLoop r d) :=
  contDiff_turnPolar.comp
    ((contDiff_loop r).fst.prodMk (contDiff_capRadius hr hr' d))

theorem capLoop_periodic (r d : ℝ) : Periodic (capLoop r d) (2 * π) := fun s => by
  simp [capLoop, capRadius, parabola, loopStep, loopAngle, loopX]

theorem norm_capLoop (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d) (s : ℝ) :
    ‖capLoop r d s‖ = capRadius r d s := by
  rw [capLoop, norm_turnPolar, abs_of_pos (capRadius_mem hr hr' hd s).1]

theorem capLoop_ne_zero (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d) (s : ℝ) :
    capLoop r d s ≠ 0 := fun h => by
  have := norm_capLoop hr hr' hd s
  rw [h, norm_zero] at this
  exact (capRadius_mem hr hr' hd s).1.ne this

/-- Below the bridges the loop is on the circle of radius three. -/
theorem capRadius_eq_three (hr : 0 < r) {s : ℝ} (h : Real.sin s ≤ -(r / 4)) :
    capRadius r d s = 3 := by
  rw [capRadius, loopStep_eq_zero hr h]; ring

/-- The point of the loop on the negative axis. -/
theorem capLoop_pi_div_two (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    capLoop r d (π / 2) = !₂[-(d / 2), 0] := by
  have hθ : loopAngle r (π / 2) = π := by rw [loopAngle_eq, Real.cos_pi_div_two]; ring
  rw [capLoop_eq, capRadius, parabola, hθ, loopStep_eq_one hr
    (show r / 4 ≤ Real.sin (π / 2) by rw [Real.sin_pi_div_two]; linarith), Real.cos_pi,
    Real.sin_pi]
  ext l; fin_cases l <;> (simp; try ring)

/-- The loop is symmetric in the axis. -/
theorem capLoop_pi_sub (r d s : ℝ) :
    capLoop r d (π - s) 0 = capLoop r d s 0 ∧ capLoop r d (π - s) 1 = -capLoop r d s 1 := by
  simp [capLoop_eq, capRadius, parabola, loopStep, loopAngle_pi_sub, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub]

/-- Within the bridges the angle is small. -/
theorem loopAngle_lt_of_abs_sin_lt (hr : 0 < r) (hr' : r ≤ 1 / 8) {s : ℝ}
    (hs : |Real.sin s| < r / 4) (hc : 0 ≤ Real.cos s) : loopAngle r s < π * r := by
  have hsq : Real.sin s ^ 2 < (r / 4) ^ 2 := by
    rw [← sq_abs (Real.sin s)]
    exact pow_lt_pow_left₀ hs (abs_nonneg _) two_ne_zero
  have h1 : 1 - Real.cos s ≤ (r / 4) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq s, Real.cos_le_one s]
  obtain ⟨hA, hA'⟩ := amplitude_le hr hr'
  have h2 : amplitude r * (1 - Real.cos s) ≤ 1 / 2 * (r / 4) ^ 2 :=
    mul_le_mul hA' h1 (by linarith [Real.cos_le_one s]) (by norm_num)
  have hX : loopX r s < r / 2 := by
    rw [loopX, show 1 / 2 - amplitude r * Real.cos s =
      amplitude r * (1 - Real.cos s) + r / 4 by rw [amplitude]; ring]
    nlinarith
  rw [loopAngle]
  nlinarith [Real.pi_pos]

/-- Below the bridges, next to them, the angle is acute. -/
theorem loopAngle_lt_pi_div_two (hr : 0 < r) (hr' : r ≤ 1 / 8) {s : ℝ}
    (hc : 4 / 5 ≤ Real.cos s) : loopAngle r s < π / 2 := by
  obtain ⟨hA, -⟩ := amplitude_le hr hr'
  have h : 3 / 8 ≤ amplitude r * Real.cos s := by nlinarith
  rw [loopAngle_eq]
  nlinarith [Real.pi_pos]

theorem hasDerivAt_loopAngle (r s : ℝ) :
    HasDerivAt (loopAngle r) (2 * π * amplitude r * Real.sin s) s := by
  have h := ((((Real.hasDerivAt_cos s).const_mul (amplitude r)).const_sub (1 / 2)).const_mul
    (2 * π))
  exact h.congr_deriv (by ring)

theorem hasDerivAt_loopStep (r s : ℝ) :
    HasDerivAt (loopStep r) (deriv Real.smoothTransition (2 * Real.sin s / r + 1 / 2) *
      (2 * Real.cos s / r)) s := by
  have h1 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 * Real.sin s / r + 1 / 2)) (2 * Real.sin s / r + 1 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  exact h1.comp (h₂ := Real.smoothTransition) (h := fun x => 2 * Real.sin x / r + 1 / 2) s
    ((((Real.hasDerivAt_sin s).const_mul 2).div_const r).add_const _)

/-- The velocity of the ordinate of the loop. -/
theorem hasDerivAt_capLoop_one (hr : 0 < r) (hr' : r ≤ 1 / 8) (d s : ℝ) :
    HasDerivAt (fun x => capLoop r d x 1)
      (-(deriv Real.smoothTransition (2 * Real.sin s / r + 1 / 2) * (2 * Real.cos s / r) *
          (3 * Real.sin (loopAngle r s) - parabola r d s * Real.sin (loopAngle r s))) +
        2 * π * amplitude r * Real.sin s * ((1 - loopStep r s) * 3 * Real.cos (loopAngle r s) -
          loopStep r s * parabola r d s)) s := by
  have hθ := hasDerivAt_loopAngle r s
  have hS := hasDerivAt_loopStep r s
  have hne := (one_sub_cos_pos hr hr' s).ne'
  have hP : HasDerivAt (parabola r d) _ s :=
    (hasDerivAt_const s d).div (hθ.cos.const_sub 1) hne
  have hR : HasDerivAt (capRadius r d) _ s := ((hS.const_sub 1).const_mul 3).add (hS.mul hP)
  have h := hR.mul hθ.sin
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    simp [capLoop_eq])).congr_deriv ?_
  simp only [capRadius, parabola]
  field_simp
  have := Real.sin_sq_add_cos_sq (loopAngle r s)
  linear_combination (2 * π * amplitude r * Real.sin s * loopStep r s * d * r) * -this

/-- Before the middle of the upper part the ordinate of the loop decreases. -/
theorem deriv_capLoop_one_neg_of_le (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d)
    {s : ℝ} (h0 : -(π / 6) ≤ s) (h1 : s ≤ π / 2) : deriv (fun x => capLoop r d x 1) s < 0 := by
  rw [(hasDerivAt_capLoop_one hr hr' d s).deriv]
  have hp := Real.pi_pos
  obtain ⟨hA, hA'⟩ := amplitude_le hr hr'
  have hc0 : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have hS := loopStep_mem r s
  have hq0 := parabola_pos hr hr' hd.pos s
  have hq := parabola_le hr hr' hd s
  set θ := loopAngle r s
  set δ := deriv Real.smoothTransition (2 * Real.sin s / r + 1 / 2) with hδ
  have hδ0 : 0 ≤ δ := Real.smoothTransition.monotone.deriv_nonneg
  have hsin : -(1 / 2) ≤ Real.sin s := by
    rw [← Real.sin_pi_div_six, ← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h1 h0
  rcases le_or_gt (r / 4) (Real.sin s) with hH | hH
  · have hz : δ = 0 := deriv_smoothTransition_eq_zero (Or.inr (by
      have : 1 / 2 ≤ 2 * Real.sin s / r := by rw [le_div_iff₀ hr]; linarith
      linarith))
    rw [hz, loopStep_eq_one hr hH]
    have : 0 < 2 * π * amplitude r * Real.sin s := by
      have : 0 < Real.sin s := by linarith
      positivity
    nlinarith [mul_pos this hq0]
  rcases le_or_gt (Real.sin s) (-(r / 4)) with hL | hL
  · have hz : δ = 0 := deriv_smoothTransition_eq_zero (Or.inl (by
      have : 2 * Real.sin s / r ≤ -(1 / 2) := by rw [div_le_iff₀ hr]; linarith
      linarith))
    rw [hz, loopStep_eq_zero hr hL]
    have hc : 4 / 5 ≤ Real.cos s := by nlinarith [Real.sin_sq_add_cos_sq s]
    have hθ := loopAngle_lt_pi_div_two hr hr' hc
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [(loopAngle_mem hr' s).1], hθ⟩
    have : 2 * π * amplitude r * Real.sin s < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    nlinarith [mul_neg_of_neg_of_pos this hcos]
  -- within the bridges
  have habs : |Real.sin s| < r / 4 := abs_lt.2 ⟨hL, hH⟩
  have hθr := loopAngle_lt_of_abs_sin_lt hr hr' habs hc0
  have hθ0 := (loopAngle_mem hr' s).1
  have hc : 99 / 100 ≤ Real.cos s := by
    have : Real.sin s ^ 2 ≤ (r / 4) ^ 2 := by
      rw [← sq_abs (Real.sin s)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs.le 2
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hπ4 : π ≤ 4 := Real.pi_le_four
  have hθ' : θ ≤ π / 2 := by nlinarith
  have hsθ : r ≤ Real.sin θ := by
    refine le_trans ?_ (Real.mul_le_sin (by nlinarith) hθ')
    calc r = 2 / π * (π * r / 2) := by field_simp
      _ ≤ 2 / π * θ := by gcongr
  have hcθ : 4 / 5 ≤ Real.cos θ := by
    have h := Real.one_sub_sq_div_two_le_cos (x := θ)
    have h2 : θ ≤ 1 / 2 := by nlinarith
    nlinarith [mul_le_mul h2 h2 (by nlinarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hC : parabola r d s * Real.sin θ ≤ r / 4 :=
    (mul_le_of_le_one_right hq0.le (Real.sin_le_one θ)).trans hq
  have hD : 2 * r ≤ 3 * Real.sin θ - parabola r d s * Real.sin θ := by linarith
  have hk : 1 / r ≤ 2 * Real.cos s / r := by gcongr; linarith
  rcases lt_trichotomy (Real.sin s) 0 with hn | hz | hpo
  · have hS2 : loopStep r s ≤ 1 / 2 := by
      have h := half_lt_step (neg_pos.2 (show 2 * Real.sin s / r < 0 from
        div_neg_of_neg_of_pos (by linarith) hr))
      rw [Band.step_neg] at h
      simp only [loopStep]
      linarith
    have h2 : 0 < (1 - loopStep r s) * 3 * Real.cos θ - loopStep r s * parabola r d s := by
      nlinarith
    have h3 : 2 * π * amplitude r * Real.sin s < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hn
    have h4 : 0 ≤ δ * (2 * Real.cos s / r) *
        (3 * Real.sin θ - parabola r d s * Real.sin θ) :=
      mul_nonneg (mul_nonneg hδ0 (le_trans (by positivity) hk)) (le_trans (by positivity) hD)
    nlinarith [mul_neg_of_neg_of_pos h3 h2]
  · rw [hz, mul_zero (2 * π * amplitude r), zero_mul, add_zero]
    have h2 : δ = 2 := by
      rw [hδ, hz, show (2 : ℝ) * 0 / r + 1 / 2 = 1 / 2 by simp]
      exact smoothTransition_hasDerivAt_half.deriv
    rw [h2, neg_neg_iff_pos]
    exact mul_pos (mul_pos two_pos (lt_of_lt_of_le (by positivity) hk))
      (lt_of_lt_of_le (by positivity) hD)
  · have hσ : 2 * Real.sin s / r + 1 / 2 < 1 := by
      have : 2 * Real.sin s / r < 1 / 2 := by rw [div_lt_iff₀ hr]; linarith
      linarith
    have hσ0 : 1 / 2 ≤ 2 * Real.sin s / r + 1 / 2 := le_add_of_nonneg_left (by positivity)
    have hT := two_mul_one_sub_le_deriv_smoothTransition hσ0 hσ
    have h1S : 0 < 1 - loopStep r s := sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one hσ)
    change 2 * (1 - loopStep r s) ≤ δ at hT
    have h4 : 2 * (1 - loopStep r s) * (1 / r) * (2 * r) ≤ δ * (2 * Real.cos s / r) *
        (3 * Real.sin θ - parabola r d s * Real.sin θ) :=
      mul_le_mul (mul_le_mul hT hk (by positivity) hδ0) hD (by positivity)
        (mul_nonneg hδ0 (le_trans (by positivity) hk))
    rw [show 2 * (1 - loopStep r s) * (1 / r) * (2 * r) = 4 * (1 - loopStep r s) by
      field_simp; ring] at h4
    have h5 : 2 * π * amplitude r * Real.sin s ≤ r := by
      have h8 : 2 * π * amplitude r ≤ 4 := by nlinarith only [hπ4, hA', hp]
      calc 2 * π * amplitude r * Real.sin s ≤ 4 * (r / 4) :=
            mul_le_mul h8 hH.le hpo.le (by norm_num)
        _ = r := by ring
    have h6 : 0 ≤ 2 * π * amplitude r * Real.sin s := by positivity
    have h7 : (1 - loopStep r s) * 3 * Real.cos θ - loopStep r s * parabola r d s ≤
        3 * (1 - loopStep r s) := by
      nlinarith only [mul_nonneg hS.1 hq0.le,
        mul_le_mul_of_nonneg_left (Real.cos_le_one θ) h1S.le]
    have h9 : r * (3 * (1 - loopStep r s)) < 4 * (1 - loopStep r s) := by
      nlinarith only [h1S, hr', mul_le_mul_of_nonneg_left hr' h1S.le]
    nlinarith only [h4, h9, mul_le_mul_of_nonneg_left h7 h6,
      mul_le_mul_of_nonneg_right h5 (mul_nonneg three_pos.le h1S.le)]

/-- Outside a middle piece of the lower line the ordinate of the loop decreases. -/
theorem deriv_capLoop_one_neg (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d) {s : ℝ}
    (h0 : -(π / 6) ≤ s) (h1 : s ≤ 7 * π / 6) : deriv (fun x => capLoop r d x 1) s < 0 := by
  rcases le_total s (π / 2) with h | h
  · exact deriv_capLoop_one_neg_of_le hr hr' hd h0 h
  have e : (fun x => capLoop r d x 1) = fun x => -capLoop r d (π - x) 1 := funext fun x => by
    rw [(capLoop_pi_sub r d x).2, neg_neg]
  have hd' := (((hasDerivAt_capLoop_one hr hr' d (π - s)).comp s
    ((hasDerivAt_id' s).const_sub π)).neg)
  rw [show (-((fun x => capLoop r d x 1) ∘ fun x => π - x)) = fun x => capLoop r d x 1 from
    e.symm] at hd'
  rw [hd'.deriv, mul_neg_one, neg_neg]
  have hneg := deriv_capLoop_one_neg_of_le hr hr' hd (s := π - s) (by linarith) (by linarith)
  rwa [(hasDerivAt_capLoop_one hr hr' d (π - s)).deriv] at hneg

theorem strictAntiOn_capLoop (hr : 0 < r) (hr' : r ≤ 1 / 8) (hd : IsCapParameter r d) :
    StrictAntiOn (fun s => capLoop r d s 1) (Icc (-(π / 6)) (7 * π / 6)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ fun s hs => ?_
  · exact fun s _ => (hasDerivAt_capLoop_one hr hr' d s).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hs
    exact deriv_capLoop_one_neg hr hr' hd hs.1.le hs.2.le

end Canon.Floer.Heegaard.Slide

end
