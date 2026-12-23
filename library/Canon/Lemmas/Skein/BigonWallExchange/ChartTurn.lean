/-
The turns of the chart of an exchange of states which move the cap to the wall.
-/
import Canon.Lemmas.Skein.Wall.StandardRibbon

/-!
# The cap of an exchange of states, moved to the wall of its chart

In the coordinates `((x₀, x₁), h)` of a chart at the boundary the cap of an exchange of states
is the ribbon over the curve `p ↦ (3/2 + p², capCoord p)` at the height `0`
(`Skein.KRel.capCurve`); beyond `p² = 1/2` it runs on the two lines `x₁ = -1` and `x₁ = 1` of
the strands.  This file has an explicit family of such ribbons, the *turns*
`Skein.KRel.chartTurn ξ m u`, `0 ≤ u ≤ 1`, from the cap (`u = 0`) to a turn whose tip is close
to the wall `x₀ = 0` of the chart (`u = 1`):

* the plan view of the turn is the curve `p ↦ (turnDepth ξ m u p, capCoord p)`, where the depth
  `turnDepth ξ m u p` goes from `3/2 + p²` at the time `0` to a function which is `ξ + m p²`
  for `|p| ≤ 3/4`, on the whole turn between the two lines; for `|p| ≥ 7/8` it is `3/2 + p²` at
  all times, so that the turns are the cap beyond the points over `x₀ = 3/2 + 49/64`;
* the height of the middle line is ruled between the heights of the two strands over the same
  depth: `smoothTransition (1 - x₀)` on the line `x₁ = -1` of the upper strand and `0` on the
  line `x₁ = 1` of the lower strand.

The turns are immersed and embedded, they stay in the part of the chart between the two lines,
and on the two lines they are the two strands.

## Main definitions

* `Skein.KRel.turnDepth ξ m u p`: the depth of the point of parameter `p` of the turn.
* `Skein.KRel.chartTurn ξ m u`: the turn at the time `u`, in the coordinates of the chart.

## Main statements

* `Skein.KRel.chartTurn_zero`, `Skein.KRel.chartTurn_of_le`: the turn at the time `0`, and the
  turns beyond `|p| = 7/8`, are the cap.
* `Skein.KRel.contDiff_chartTurn`: the turns are jointly smooth.
* `Skein.KRel.injective_fderiv_chartTurn`, `Skein.KRel.injective_chartTurn_core`: the turns are
  immersed and embedded.
* `Skein.KRel.chartTurn_eq_upperStrandCurve`, `Skein.KRel.chartTurn_eq_lowerStrandCurve`: on the
  two lines the turns are the strands.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The cut-off -/

/-- The cut-off of the turns: `1` for `|p| ≤ 3/4` and `0` for `|p| ≥ 7/8`. -/
def turnCut (p : ℝ) : ℝ :=
  Real.smoothTransition ((49 - 64 * p ^ 2) / 13)

theorem contDiff_turnCut : ContDiff ℝ ∞ turnCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem turnCut_nonneg (p : ℝ) : 0 ≤ turnCut p :=
  Real.smoothTransition.nonneg _

theorem turnCut_le_one (p : ℝ) : turnCut p ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off is `1` for `|p| ≤ 3/4`. -/
theorem turnCut_of_le {p : ℝ} (h : p ^ 2 ≤ 9 / 16) : turnCut p = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The cut-off is `0` for `|p| ≥ 7/8`. -/
theorem turnCut_of_ge {p : ℝ} (h : 49 / 64 ≤ p ^ 2) : turnCut p = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem turnCut_neg (p : ℝ) : turnCut (-p) = turnCut p := by
  rw [turnCut, turnCut, neg_sq]

/-- The derivative of the cut-off. -/
theorem hasDerivAt_turnCut (p : ℝ) :
    HasDerivAt turnCut
      (-(p * (128 / 13 * deriv Real.smoothTransition ((49 - 64 * p ^ 2) / 13)))) p := by
  have hv : HasDerivAt (fun p : ℝ => (49 - 64 * p ^ 2) / 13) (-(128 / 13 * p)) p :=
    ((((hasDerivAt_pow 2 p).const_mul (64 : ℝ)).const_sub 49).div_const 13).congr_deriv (by
      norm_num
      ring)
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((49 - 64 * p ^ 2) / 13)) ((49 - 64 * p ^ 2) / 13) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  exact (hs.comp p hv).congr_deriv (by ring)

/-! ### The depth -/

/-- The depth `x₀` of the point of parameter `p` of the turn at the time `u`: it is `3/2 + p²`
at the time `0` and for `|p| ≥ 7/8`, and `ξ + m p²` at the time `1` for `|p| ≤ 3/4`. -/
def turnDepth (ξ m u p : ℝ) : ℝ :=
  3 / 2 + p ^ 2 - u * turnCut p * (3 / 2 - ξ + (1 - m) * p ^ 2)

/-- The factor of `p` in the derivative of the depth. -/
def turnSlope (ξ m u p : ℝ) : ℝ :=
  2 * (1 - u * turnCut p * (1 - m)) +
    u * (128 / 13 * deriv Real.smoothTransition ((49 - 64 * p ^ 2) / 13)) *
      (3 / 2 - ξ + (1 - m) * p ^ 2)

variable {ξ m u p : ℝ}

theorem turnDepth_zero (ξ m p : ℝ) : turnDepth ξ m 0 p = 3 / 2 + p ^ 2 := by
  simp [turnDepth]

/-- Beyond `|p| = 7/8` the depth is that of the cap. -/
theorem turnDepth_of_ge (ξ m u : ℝ) (h : 49 / 64 ≤ p ^ 2) : turnDepth ξ m u p = 3 / 2 + p ^ 2 := by
  simp [turnDepth, turnCut_of_ge h]

/-- At the time `1` the depth is `ξ + m p²` for `|p| ≤ 3/4`. -/
theorem turnDepth_one_of_le (ξ m : ℝ) (h : p ^ 2 ≤ 9 / 16) : turnDepth ξ m 1 p = ξ + m * p ^ 2 := by
  rw [turnDepth, turnCut_of_le h]
  ring

theorem turnDepth_neg (ξ m u p : ℝ) : turnDepth ξ m u (-p) = turnDepth ξ m u p := by
  rw [turnDepth, turnDepth, turnCut_neg, neg_sq]

/-- The depth is a convex combination of `3/2 + p²` and `ξ + m p²`. -/
theorem turnDepth_eq (ξ m u p : ℝ) :
    turnDepth ξ m u p =
      (1 - u * turnCut p) * (3 / 2 + p ^ 2) + u * turnCut p * (ξ + m * p ^ 2) := by
  rw [turnDepth]
  ring

/-- The depth is at least `ξ + m p²`. -/
theorem le_turnDepth (hu : u ∈ Icc (0 : ℝ) 1) (hξ : ξ ≤ 3 / 2) (hm : m ≤ 1) (p : ℝ) :
    ξ + m * p ^ 2 ≤ turnDepth ξ m u p := by
  have h1 : 0 ≤ 1 - u * turnCut p := by
    have := mul_le_one₀ hu.2 (turnCut_nonneg p) (turnCut_le_one p)
    linarith
  have h2 : ξ + m * p ^ 2 ≤ 3 / 2 + p ^ 2 := by nlinarith [sq_nonneg p]
  rw [turnDepth_eq]
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

/-- The depth is positive. -/
theorem turnDepth_pos (hu : u ∈ Icc (0 : ℝ) 1) (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hm : 0 < m)
    (hm' : m ≤ 1) (p : ℝ) : 0 < turnDepth ξ m u p :=
  lt_of_lt_of_le (by positivity) (le_turnDepth hu hξ' hm' p)

/-- The depth is at most that of the cap. -/
theorem turnDepth_le (hu : 0 ≤ u) (hξ : ξ ≤ 3 / 2) (hm : m ≤ 1) (p : ℝ) :
    turnDepth ξ m u p ≤ 3 / 2 + p ^ 2 := by
  have h1 : 0 ≤ u * turnCut p := mul_nonneg hu (turnCut_nonneg p)
  have h2 : 0 ≤ 3 / 2 - ξ + (1 - m) * p ^ 2 := by nlinarith [sq_nonneg p]
  rw [turnDepth]
  nlinarith [mul_nonneg h1 h2]

/-- The depths are jointly smooth in the time and the parameter. -/
theorem contDiff_turnDepth (ξ m : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => turnDepth ξ m q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => turnCut q.2 := contDiff_turnCut.comp contDiff_snd
  unfold turnDepth
  fun_prop

/-- The derivative of the depth along the turn. -/
theorem hasDerivAt_turnDepth (ξ m u p : ℝ) :
    HasDerivAt (turnDepth ξ m u) (p * turnSlope ξ m u p) p := by
  have h1 : HasDerivAt (fun p : ℝ => 3 / 2 + p ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).const_add (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun p : ℝ => 3 / 2 - ξ + (1 - m) * p ^ 2) ((1 - m) * (2 * p)) p := by
    simpa using ((hasDerivAt_pow 2 p).const_mul (1 - m)).const_add (3 / 2 - ξ)
  have h3 : HasDerivAt (turnDepth ξ m u)
      (2 * p - (u * -(p * (128 / 13 * deriv Real.smoothTransition ((49 - 64 * p ^ 2) / 13))) *
        (3 / 2 - ξ + (1 - m) * p ^ 2) + u * turnCut p * ((1 - m) * (2 * p)))) p :=
    h1.sub (((hasDerivAt_turnCut p).const_mul u).mul h2)
  exact h3.congr_deriv (by
    unfold turnSlope
    ring)

/-- The factor of `p` in the derivative of the depth is positive. -/
theorem turnSlope_pos (hu : u ∈ Icc (0 : ℝ) 1) (hξ : ξ ≤ 3 / 2) (hm : 0 < m) (hm' : m ≤ 1)
    (p : ℝ) : 0 < turnSlope ξ m u p := by
  have h1 : u * turnCut p ≤ 1 := mul_le_one₀ hu.2 (turnCut_nonneg p) (turnCut_le_one p)
  have h2 : 0 ≤ u * turnCut p := mul_nonneg hu.1 (turnCut_nonneg p)
  have h3 : 0 ≤ deriv Real.smoothTransition ((49 - 64 * p ^ 2) / 13) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h4 : 0 ≤ 3 / 2 - ξ + (1 - m) * p ^ 2 := by nlinarith [sq_nonneg p]
  have h5 : 0 ≤ u * (128 / 13 * deriv Real.smoothTransition ((49 - 64 * p ^ 2) / 13)) *
      (3 / 2 - ξ + (1 - m) * p ^ 2) :=
    mul_nonneg (mul_nonneg hu.1 (mul_nonneg (by norm_num) h3)) h4
  have h6 : u * turnCut p * (1 - m) ≤ 1 - m := by nlinarith
  rw [turnSlope]
  linarith

/-- The depth increases with `|p|`. -/
theorem strictMonoOn_turnDepth (hu : u ∈ Icc (0 : ℝ) 1) (hξ : ξ ≤ 3 / 2) (hm : 0 < m)
    (hm' : m ≤ 1) : StrictMonoOn (turnDepth ξ m u) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun p _ => (hasDerivAt_turnDepth ξ m u p).continuousAt.continuousWithinAt) fun p hp => ?_
  rw [interior_Ici] at hp
  rw [(hasDerivAt_turnDepth ξ m u p).deriv]
  exact mul_pos hp (turnSlope_pos hu hξ hm hm' p)

/-- Two parameters of the same depth differ at most by their sign. -/
theorem sq_eq_sq_of_turnDepth_eq (hu : u ∈ Icc (0 : ℝ) 1) (hξ : ξ ≤ 3 / 2) (hm : 0 < m)
    (hm' : m ≤ 1) {p p' : ℝ} (h : turnDepth ξ m u p = turnDepth ξ m u p') : p ^ 2 = p' ^ 2 := by
  have habs : ∀ p : ℝ, turnDepth ξ m u |p| = turnDepth ξ m u p := fun p => by
    rcases abs_choice p with h | h
    · rw [h]
    · rw [h, turnDepth_neg]
  have := (strictMonoOn_turnDepth hu hξ hm hm').injOn (abs_nonneg p) (abs_nonneg p')
    ((habs p).trans (h.trans (habs p').symm))
  rw [← sq_abs p, ← sq_abs p', this]

/-- **Every depth of a leg of the final turn occurs.**  At the time `1` the depth of the turn
takes every value between the depth `ξ + m / 2` of its feet and the depth `231/100` of the
parameters `± 9/10` at a parameter `p > 0` of the lower leg (`1/2 ≤ p² ≤ 81/100`); by
`turnDepth_neg` also at the parameter `-p` of the upper leg. -/
theorem exists_turnDepth_one_eq (ξ : ℝ) {m d : ℝ} (hd : ξ + m / 2 ≤ d) (hd' : d ≤ 231 / 100) :
    ∃ p : ℝ, 0 < p ∧ 1 / 2 ≤ p ^ 2 ∧ p ^ 2 ≤ 81 / 100 ∧ turnDepth ξ m 1 p = d := by
  have h0 : (0 : ℝ) < √(1 / 2) := Real.sqrt_pos.2 (by norm_num)
  have hsq : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hle : √(1 / 2 : ℝ) ≤ 9 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hcont : ContinuousOn (turnDepth ξ m 1) (Icc (√(1 / 2)) (9 / 10)) := fun p _ =>
    (hasDerivAt_turnDepth ξ m 1 p).continuousAt.continuousWithinAt
  have ha : turnDepth ξ m 1 (√(1 / 2)) = ξ + m / 2 := by
    rw [turnDepth_one_of_le ξ m (by rw [hsq]; norm_num), hsq]
    ring
  have hb : turnDepth ξ m 1 (9 / 10) = 231 / 100 := by
    rw [turnDepth_of_ge ξ m 1 (by norm_num)]
    norm_num
  obtain ⟨p, hp, hpd⟩ := intermediate_value_Icc hle hcont (show d ∈ Icc _ _ by
    rw [ha, hb]
    exact ⟨hd, hd'⟩)
  refine ⟨p, h0.trans_le hp.1, ?_, ?_, hpd⟩
  · rw [← hsq]
    exact pow_le_pow_left₀ h0.le hp.1 2
  · have := pow_le_pow_left₀ (h0.le.trans hp.1) hp.2 2
    norm_num at this
    linarith

/-! ### The turns -/

/-- The height of the middle line of the turn at the time `u`: ruled between the height
`smoothTransition (1 - x₀)` of the upper strand, on the line `x₁ = -1`, and the height `0` of
the lower strand, on the line `x₁ = 1`, over the same depth. -/
def turnHeight (ξ m u p : ℝ) : ℝ :=
  Real.smoothTransition (1 - turnDepth ξ m u p) * ((1 - capCoord p) / 2)

/-- The turn at the time `u` in the coordinates `((x₀, x₁), h)`: the ribbon over the curve
`p ↦ (turnDepth ξ m u p, capCoord p)` with its middle line at the height `turnHeight ξ m u p`. -/
def chartTurn (ξ m u : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((turnDepth ξ m u p.1, capCoord p.1), turnHeight ξ m u p.1 + p.2 / 4)

theorem turnHeight_zero (ξ m p : ℝ) : turnHeight ξ m 0 p = 0 := by
  rw [turnHeight, turnDepth_zero,
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg p]), zero_mul]

theorem turnHeight_of_ge (ξ m u : ℝ) (h : 49 / 64 ≤ p ^ 2) : turnHeight ξ m u p = 0 := by
  rw [turnHeight, turnDepth_of_ge ξ m u h,
    Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_nonneg p]), zero_mul]

/-- The height of the middle line of a turn lies in `[0, 1]`. -/
theorem turnHeight_mem_Icc (ξ m u p : ℝ) : turnHeight ξ m u p ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg (1 - turnDepth ξ m u p)
  have h2 := Real.smoothTransition.le_one (1 - turnDepth ξ m u p)
  have hc : |capCoord p| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
    exact capProfile_le_one _
  obtain ⟨h3, h4⟩ := abs_le.1 hc
  have h5 : 0 ≤ (1 - capCoord p) / 2 := by linarith
  have h6 : (1 - capCoord p) / 2 ≤ 1 := by linarith
  exact ⟨mul_nonneg h1 h5, mul_le_one₀ h2 h5 h6⟩

/-- The turn at the time `0` is the cap. -/
theorem chartTurn_zero (ξ m : ℝ) : chartTurn ξ m 0 = capCurve := by
  funext p
  rw [chartTurn, turnDepth_zero, turnHeight_zero, zero_add]
  rfl

/-- Beyond `|p| = 7/8` the turns are the cap. -/
theorem chartTurn_of_le (ξ m u : ℝ) {p : ℝ × ℝ} (h : 49 / 64 ≤ p.1 ^ 2) :
    chartTurn ξ m u p = capCurve p := by
  rw [chartTurn, turnDepth_of_ge ξ m u h, turnHeight_of_ge ξ m u h, zero_add]
  rfl

/-- The turns are jointly smooth in the time and the two parameters. -/
theorem contDiff_chartTurn (ξ m : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => chartTurn ξ m q.1 q.2 := by
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => turnDepth ξ m q.1 q.2.1 :=
    (contDiff_turnDepth ξ m).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => capCoord q.2.1 :=
    contDiff_capCoord.comp (contDiff_fst.comp contDiff_snd)
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      Real.smoothTransition (1 - turnDepth ξ m q.1 q.2.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub hd)
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 / 4 :=
    (contDiff_snd.comp contDiff_snd).div_const 4
  exact (hd.prodMk hc).prodMk ((hs.mul ((contDiff_const.sub hc).div_const 2)).add ht)

/-- The core of a turn lies between the two lines, at a positive depth which is at most that of
the cap, and at a height in `[0, 1]`. -/
theorem chartTurn_core_mem (hu : u ∈ Icc (0 : ℝ) 1) (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hm : 0 < m)
    (hm' : m ≤ 1) (p : ℝ) :
    0 < (chartTurn ξ m u (p, 0)).1.1 ∧ (chartTurn ξ m u (p, 0)).1.1 ≤ 3 / 2 + p ^ 2 ∧
      |(chartTurn ξ m u (p, 0)).1.2| ≤ 1 ∧ (chartTurn ξ m u (p, 0)).2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨turnDepth_pos hu hξ hξ' hm hm' p, turnDepth_le hu.1 hξ' hm' p, ?_, ?_⟩
  · change |capCoord p| ≤ 1
    rw [← sq_le_one_iff_abs_le_one, capCoord_sq]
    exact capProfile_le_one _
  change turnHeight ξ m u p + 0 / 4 ∈ Icc (0 : ℝ) 1
  rw [zero_div, add_zero]
  exact turnHeight_mem_Icc ξ m u p

/-- The cores of the turns are injective. -/
theorem injective_chartTurn_core (hu : u ∈ Icc (0 : ℝ) 1) (hξ : ξ ≤ 3 / 2) (hm : 0 < m)
    (hm' : m ≤ 1) : Injective fun p : ℝ => chartTurn ξ m u (p, 0) := by
  intro p p' h
  have h1 : turnDepth ξ m u p = turnDepth ξ m u p' := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) h
  have h2 : capCoord p = capCoord p' := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_sq_of_turnDepth_eq hu hξ hm hm' h1) with h3 | h3
  · exact h3
  · rw [h3, capCoord_neg] at h2
    have h4 : p' = 0 := capCoord_eq_zero_iff.1 (by linarith)
    rw [h3, h4, neg_zero]

/-- The derivative of a turn is injective. -/
theorem injective_fderiv_chartTurn (hu : u ∈ Icc (0 : ℝ) 1) (hξ : ξ ≤ 3 / 2) (hm : 0 < m)
    (hm' : m ≤ 1) (p : ℝ × ℝ) : Injective (fderiv ℝ (chartTurn ξ m u) p) := by
  have hc : HasDerivAt capCoord (deriv capCoord p.1) p.1 :=
    (contDiff_capCoord.differentiable (by simp)).differentiableAt.hasDerivAt
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => turnDepth ξ m u p.1)
      ((p.1 * turnSlope ξ m u p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasDerivAt_turnDepth ξ m u p.1).comp_hasFDerivAt p hfst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => capCoord p.1)
      (deriv capCoord p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hc.comp_hasFDerivAt p hfst
  have hH : HasDerivAt (turnHeight ξ m u) (deriv (turnHeight ξ m u) p.1) p.1 := by
    have hsm : ContDiff ℝ ∞ (turnHeight ξ m u) := by
      have hd : ContDiff ℝ ∞ (turnDepth ξ m u) :=
        (contDiff_turnDepth ξ m).comp (contDiff_const.prodMk contDiff_id)
      exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hd)).mul
        ((contDiff_const.sub contDiff_capCoord).div_const 2)
    exact (hsm.differentiable (by simp)).differentiableAt.hasDerivAt
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => turnHeight ξ m u p.1 + p.2 / 4)
      (deriv (turnHeight ξ m u) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h4 : HasFDerivAt (fun p : ℝ × ℝ => p.2 / 4)
        ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have := (hasFDerivAt_snd (p := p) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_smul ((4 : ℝ)⁻¹)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      simp [div_eq_inv_mul]
    exact (hH.comp_hasFDerivAt p hfst).add h4
  have h5 : HasFDerivAt (chartTurn ξ m u)
      ((((p.1 * turnSlope ξ m u p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv capCoord p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          (deriv (turnHeight ξ m u) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (h1.prodMk h2).prodMk h3
  rw [h5.fderiv]
  intro v w hvw
  have e1 : p.1 * turnSlope ξ m u p.1 * v.1 = p.1 * turnSlope ξ m u p.1 * w.1 :=
    congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) hvw
  have e2 : deriv capCoord p.1 * v.1 = deriv capCoord p.1 * w.1 :=
    congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.2) hvw
  have e3 : deriv (turnHeight ξ m u) p.1 * v.1 + (4 : ℝ)⁻¹ * v.2 =
      deriv (turnHeight ξ m u) p.1 * w.1 + (4 : ℝ)⁻¹ * w.2 :=
    congrArg (fun z : (ℝ × ℝ) × ℝ => z.2) hvw
  have hfst' : v.1 = w.1 := by
    by_cases hp : p.1 = 0
    · rw [hp, deriv_capCoord_zero] at e2
      exact mul_left_cancel₀ (by norm_num) e2
    · exact mul_left_cancel₀ (mul_ne_zero hp (turnSlope_pos hu hξ hm hm' p.1).ne') e1
  refine Prod.ext hfst' ?_
  rw [hfst'] at e3
  exact mul_left_cancel₀ (by norm_num : (4 : ℝ)⁻¹ ≠ 0) (add_left_cancel e3)

/-- On the line `x₁ = -1` the turn is the upper strand. -/
theorem chartTurn_eq_upperStrandCurve (ξ m u : ℝ) {p : ℝ × ℝ} (hp : p.1 < 0)
    (h : 1 / 2 ≤ p.1 ^ 2) :
    chartTurn ξ m u p = upperStrandCurve (turnDepth ξ m u p.1, p.2) := by
  rw [chartTurn, turnHeight, capCoord_eq_neg_one hp h, upperStrandCurve]
  norm_num

/-- On the line `x₁ = 1` the turn is the lower strand. -/
theorem chartTurn_eq_lowerStrandCurve (ξ m u : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1)
    (h : 1 / 2 ≤ p.1 ^ 2) :
    chartTurn ξ m u p = lowerStrandCurve (turnDepth ξ m u p.1, p.2) := by
  rw [chartTurn, turnHeight, capCoord_eq_one hp h, lowerStrandCurve]
  norm_num

end Skein.KRel
