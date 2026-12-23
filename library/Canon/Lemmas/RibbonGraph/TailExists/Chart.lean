/-
The chart of a tail: the band ruled by horizontal vectors along the core, blended into the plaque.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Core

/-!
# The chart of a tail

Let `κ` be a map of the plane into space, `x₀` a column and `m > 0` a scale, as in
`RibbonGraphB.TailExists.core`. The band is ruled along the core by the horizontal vectors
`coreRuling t`: the horizontal tangent vector of the surface for `t ≥ -2m`, which is then turned,
through the value at `t = 0` and a coordinate vector, to the vector `(0, 1, 0)` for `t ≤ -5m`.
The chart `tailChart` is `κ` for `q₂ ≥ -m` and the ruled band for `q₂ ≤ -2m`.

## Main results

* `tailChart_of_ge`, `tailChart_of_le`, `tailChart_foot`: the three forms of the chart.
* `tailChart_core`, `fderiv_tailChart_core_snd`: along the column `x₀` the chart follows the core.
* `fderiv_tailChart_core_height_pos`: the height grows along the column.
* `injective_fderiv_tailChart_core`: the chart is an immersion at the points of the column.
* `fderiv_tailChart_fst_height`: the rows of the chart are horizontal for `q₂ ≤ -2m`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.TailExists

variable (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ m : ℝ)

/-! ### The rulings -/

/-- The coordinate vector through which the rulings are turned: `(1, 0, 0)` or `(-1, 0, 0)`, on
the side of the horizontal tangent vector of the surface at `(x₀, 0)`. -/
def coreTurn : ℝ × ℝ × ℝ :=
  if 0 ≤ (horRuling κ x₀ 0).1 then (1, 0, 0) else (-1, 0, 0)

/-- The rulings of the band: the horizontal tangent vector of the surface for `t ≥ -2m`, which
is turned to its value at `0` between `-2m` and `-3m`, to the vector `coreTurn` between `-3m` and
`-4m`, and to the vector `(0, 1, 0)` between `-4m` and `-5m`. -/
def coreRuling (t : ℝ) : ℝ × ℝ × ℝ :=
  horRuling κ x₀ t +
      stepDown (-(3 * m)) (-(2 * m)) t • (horRuling κ x₀ 0 - horRuling κ x₀ t) +
    stepDown (-(4 * m)) (-(3 * m)) t • (coreTurn κ x₀ - horRuling κ x₀ 0) +
    stepDown (-(5 * m)) (-(4 * m)) t • ((0, 1, 0) - coreTurn κ x₀)

variable {κ x₀ m}

theorem coreTurn_height : (coreTurn κ x₀).2.2 = 0 := by
  unfold coreTurn
  split_ifs <;> rfl

theorem contDiff_coreRuling (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (coreRuling κ x₀ m) :=
  (((contDiff_horRuling hκ).add ((contDiff_stepDown _ _).smul
    (contDiff_const.sub (contDiff_horRuling hκ)))).add
      ((contDiff_stepDown _ _).smul contDiff_const)).add
        ((contDiff_stepDown _ _).smul contDiff_const)

/-- The rulings are horizontal. -/
theorem coreRuling_height (t : ℝ) : (coreRuling κ x₀ m t).2.2 = 0 := by
  simp [coreRuling, horRuling_height, coreTurn_height]

theorem coreRuling_of_ge (hm : 0 < m) {t : ℝ} (ht : -(2 * m) ≤ t) :
    coreRuling κ x₀ m t = horRuling κ x₀ t := by
  rw [coreRuling, stepDown_of_ge (a := -(3 * m)) (b := -(2 * m)) (by linarith) ht,
    stepDown_of_ge (a := -(4 * m)) (b := -(3 * m)) (by linarith) (by linarith),
    stepDown_of_ge (a := -(5 * m)) (b := -(4 * m)) (by linarith) (by linarith)]
  simp

theorem coreRuling_of_le (hm : 0 < m) {t : ℝ} (ht : t ≤ -(5 * m)) :
    coreRuling κ x₀ m t = (0, 1, 0) := by
  rw [coreRuling, stepDown_of_le (a := -(5 * m)) (b := -(4 * m)) (by linarith) ht,
    stepDown_of_le (a := -(4 * m)) (b := -(3 * m)) (by linarith) (by linarith),
    stepDown_of_le (a := -(3 * m)) (b := -(2 * m)) (by linarith) (by linarith)]
  simp

/-- The rulings do not vanish for `t ≤ 0`, if above `-6m` the horizontal tangent vector of the
surface along the column does not vanish and makes an acute angle with its value at `0`. -/
theorem coreRuling_ne_zero (hm : 0 < m)
    (hne : ∀ s ∈ Icc (-(6 * m)) 0, horRuling κ x₀ s ≠ 0)
    (hacute : ∀ s ∈ Icc (-(6 * m)) 0,
      0 < (horRuling κ x₀ s).1 * (horRuling κ x₀ 0).1 +
        (horRuling κ x₀ s).2.1 * (horRuling κ x₀ 0).2.1) {t : ℝ} (ht : t ≤ 0) :
    coreRuling κ x₀ m t ≠ 0 := by
  have h0 : horRuling κ x₀ 0 ≠ 0 := hne 0 ⟨by linarith, le_rfl⟩
  rcases le_or_gt (-(2 * m)) t with h1 | h1
  · rw [coreRuling_of_ge hm h1]
    exact hne t ⟨by linarith, ht⟩
  rcases le_or_gt (-(3 * m)) t with h2 | h2
  · -- between the horizontal tangent vector and its value at `0`
    have hs0 := stepDown_nonneg (-(3 * m)) (-(2 * m)) t
    have hs1 := stepDown_le_one (-(3 * m)) (-(2 * m)) t
    have hac := hacute t ⟨by linarith, ht⟩
    have hac0 := hacute 0 ⟨by linarith, le_rfl⟩
    intro h
    rw [coreRuling, stepDown_of_ge (a := -(4 * m)) (b := -(3 * m)) (by linarith) h2,
      stepDown_of_ge (a := -(5 * m)) (b := -(4 * m)) (by linarith) (by linarith),
      zero_smul, zero_smul, add_zero, add_zero] at h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero] at e1 e2
    have key : (1 - stepDown (-(3 * m)) (-(2 * m)) t) *
        ((horRuling κ x₀ t).1 * (horRuling κ x₀ 0).1 +
          (horRuling κ x₀ t).2.1 * (horRuling κ x₀ 0).2.1) +
        stepDown (-(3 * m)) (-(2 * m)) t *
          ((horRuling κ x₀ 0).1 * (horRuling κ x₀ 0).1 +
            (horRuling κ x₀ 0).2.1 * (horRuling κ x₀ 0).2.1) = 0 := by
      linear_combination (horRuling κ x₀ 0).1 * e1 + (horRuling κ x₀ 0).2.1 * e2
    rcases le_or_gt (stepDown (-(3 * m)) (-(2 * m)) t) (1 / 2) with hh | hh
    · have k1 := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) / 2 ≤ 1 - stepDown (-(3 * m)) (-(2 * m)) t by linarith) hac.le
      have k2 := mul_nonneg hs0 hac0.le
      linarith
    · have k1 := mul_lt_mul_of_pos_right hh hac0
      have k2 := mul_nonneg (sub_nonneg.2 hs1) hac.le
      linarith
  rcases le_or_gt (-(4 * m)) t with h3 | h3
  · -- between the value at `0` and the coordinate vector
    have hs0 := stepDown_nonneg (-(4 * m)) (-(3 * m)) t
    have hs1 := stepDown_le_one (-(4 * m)) (-(3 * m)) t
    intro h
    rw [coreRuling, stepDown_of_le (a := -(3 * m)) (b := -(2 * m)) (by linarith) h2.le,
      stepDown_of_ge (a := -(5 * m)) (b := -(4 * m)) (by linarith) h3, one_smul, zero_smul,
      add_zero, add_sub_cancel] at h
    have e1 := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero] at e1
    have hzero : stepDown (-(4 * m)) (-(3 * m)) t = 0 := by
      unfold coreTurn at e1
      split_ifs at e1 with hc
      · simp only at e1
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) hc]
      · push Not at hc
        simp only at e1
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hc.le)]
    rw [hzero, zero_smul, add_zero] at h
    exact h0 h
  rcases le_or_gt (-(5 * m)) t with h4 | h4
  · -- between the coordinate vector and `(0, 1, 0)`
    have hs0 := stepDown_nonneg (-(5 * m)) (-(4 * m)) t
    intro h
    rw [coreRuling,
      stepDown_of_le (a := -(3 * m)) (b := -(2 * m)) (by linarith) (by linarith : t ≤ -(3 * m)),
      stepDown_of_le (a := -(4 * m)) (b := -(3 * m)) (by linarith) h3.le, one_smul, one_smul,
      add_sub_cancel, add_sub_cancel] at h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero,
      Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Prod.snd_zero] at e1 e2
    unfold coreTurn at e1 e2
    split_ifs at e1 e2 <;> simp only at e1 e2 <;> nlinarith
  · rw [coreRuling_of_le hm h4.le]
    intro h
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simp at this

/-! ### The chart -/

variable (κ x₀ m)

/-- The chart of a tail: the surface `κ` for `q₂ ≥ -m`, and for `q₂ ≤ -2m` the band ruled by the
rulings `coreRuling` along the core with the path of positions `Q`. -/
def tailChart (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  bandChart κ (stepDown (-(2 * m)) (-m)) x₀ (core κ x₀ m Q v) (coreRuling κ x₀ m)

variable {κ x₀ m}

theorem contDiff_tailChart (hκ : ContDiff ℝ ∞ κ) {Q : ℝ → ℝ × ℝ} (hQ : ContDiff ℝ ∞ Q)
    (v : ℝ × ℝ) : ContDiff ℝ ∞ (tailChart κ x₀ m Q v) :=
  contDiff_bandChart hκ (contDiff_stepDown _ _) (contDiff_core hκ hQ v) (contDiff_coreRuling hκ)

/-- Above `-m` the chart is the surface. -/
theorem tailChart_of_ge (hm : 0 < m) (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) {q : ℝ × ℝ} (hq : -m ≤ q.2) :
    tailChart κ x₀ m Q v q = κ q :=
  bandChart_of_eq_zero (stepDown_of_ge (by linarith) hq)

/-- Below `-2m` the chart is the ruled band. -/
theorem tailChart_of_le (hm : 0 < m) (Q : ℝ → ℝ × ℝ) (v : ℝ × ℝ) {q : ℝ × ℝ}
    (hq : q.2 ≤ -(2 * m)) :
    tailChart κ x₀ m Q v q = core κ x₀ m Q v q.2 + (q.1 - x₀) • coreRuling κ x₀ m q.2 :=
  bandChart_of_eq_one (stepDown_of_le (by linarith) hq)

/-- Below `m - Λ` the chart is the vertical band over the line through the point `f` at which
the path of the core stays. -/
theorem tailChart_foot (hm : 0 < m) (hΛ : 7 * m ≤ coreDepth κ x₀ m) {Q : ℝ → ℝ × ℝ} {f : ℝ × ℝ}
    (v : ℝ × ℝ) {q : ℝ × ℝ} (hq : q.2 ≤ m - coreDepth κ x₀ m) (hQ : Q q.2 = f) :
    tailChart κ x₀ m Q v q = (f.1, f.2 - x₀ + q.1, q.2 + coreDepth κ x₀ m) := by
  rw [tailChart_of_le hm Q v (by linarith), core_foot hm hΛ v hq hQ,
    coreRuling_of_le hm (by linarith)]
  ext
  · simp
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
    ring
  · simp

/-- Along the column the chart follows the core, if the path of the core is the position of the
column above `-(5 / 2) m`. -/
theorem tailChart_core (hm : 0 < m) {Q : ℝ → ℝ × ℝ}
    (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q t = colPos κ x₀ t) (v : ℝ × ℝ) (t : ℝ) :
    tailChart κ x₀ m Q v (x₀, t) = core κ x₀ m Q v t := by
  rcases le_or_gt (-(5 / 2 * m)) t with h | h
  · exact bandChart_core (Or.inl (core_of_ge' hm v (by linarith) (hQ t h)))
  · exact bandChart_core (Or.inr (stepDown_of_le (by linarith) (by linarith)))

/-- Along the column the derivative of the chart in the direction of the column is the velocity of
the core. -/
theorem fderiv_tailChart_core_snd (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ) {Q : ℝ → ℝ × ℝ}
    (hQc : ContDiff ℝ ∞ Q) (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q t = colPos κ x₀ t) (v : ℝ × ℝ)
    (t : ℝ) :
    fderiv ℝ (tailChart κ x₀ m Q v) (x₀, t) (0, 1) = deriv (core κ x₀ m Q v) t := by
  have hκd : DifferentiableAt ℝ κ (x₀, t) := hκ.differentiable (by simp) _
  refine fderiv_bandChart_core_snd_eq_deriv hκd
    ((contDiff_stepDown _ _).differentiable (by simp) t)
    ((contDiff_core hκ hQc v).differentiable (by simp) t)
    ((contDiff_coreRuling hκ).differentiable (by simp) t) ?_
  rcases lt_or_ge (-(5 / 2 * m)) t with h | h
  · left
    refine ⟨core_of_ge' hm v (by linarith) (hQ t h.le), ?_⟩
    have : core κ x₀ m Q v =ᶠ[nhds t] fun s => κ (x₀, s) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact core_of_ge' hm v (by linarith [mem_Ioi.1 hs]) (hQ s (le_of_lt hs))
    rw [this.deriv_eq, (hasDerivAt_col hκd).deriv]
  · right
    have h2 : t < -(2 * m) := by linarith
    refine ⟨stepDown_of_le (by linarith) h2.le, ?_⟩
    have : stepDown (-(2 * m)) (-m) =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h2] with s hs
      exact stepDown_of_le (by linarith) (le_of_lt hs)
    rw [this.deriv_eq]
    simp

/-- Along the column the height of the chart grows in the direction of the column. -/
theorem fderiv_tailChart_core_height_pos (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s) {Q : ℝ → ℝ × ℝ}
    (hQc : ContDiff ℝ ∞ Q) (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q t = colPos κ x₀ t) (v : ℝ × ℝ)
    {t : ℝ} (ht : t ≤ 0) : 0 < (fderiv ℝ (tailChart κ x₀ m Q v) (x₀, t) (0, 1)).2.2 := by
  rw [fderiv_tailChart_core_snd hm hκ hQc hQ, deriv_core_height hκ hQc]
  exact deriv_coreHeight_pos hm hκ hup ht

/-- The chart is an immersion at the points of the column below the surface. -/
theorem injective_fderiv_tailChart_core (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ)
    (hup : ∀ s ∈ Icc (-(6 * m)) 0, 0 < deriv (colHeight κ x₀) s)
    (hinj : ∀ s ∈ Icc (-(6 * m)) 0, Function.Injective (fderiv ℝ κ (x₀, s)))
    (hacute : ∀ s ∈ Icc (-(6 * m)) 0,
      0 < (horRuling κ x₀ s).1 * (horRuling κ x₀ 0).1 +
        (horRuling κ x₀ s).2.1 * (horRuling κ x₀ 0).2.1) {Q : ℝ → ℝ × ℝ}
    (hQc : ContDiff ℝ ∞ Q) (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q t = colPos κ x₀ t) (v : ℝ × ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    Function.Injective (fderiv ℝ (tailChart κ x₀ m Q v) (x₀, t)) := by
  have hκd : DifferentiableAt ℝ κ (x₀, t) := hκ.differentiable (by simp) _
  have hne : ∀ s ∈ Icc (-(6 * m)) 0, horRuling κ x₀ s ≠ 0 := fun s hs =>
    horRuling_ne_zero (hinj s hs) (by rw [← deriv_colHeight (hκ.differentiable (by simp) _)]
                                      exact (hup s hs).ne')
  have hfst := fderiv_bandChart_core_fst (κ := κ) (χ := stepDown (-(2 * m)) (-m)) (x₀ := x₀)
    (c := core κ x₀ m Q v) (w := coreRuling κ x₀ m) (t := t) hκd
    ((contDiff_stepDown _ _).differentiable (by simp) t)
    ((contDiff_core hκ hQc v).differentiable (by simp) t)
    ((contDiff_coreRuling hκ).differentiable (by simp) t)
  have hpos := fderiv_tailChart_core_height_pos hm hκ hup hQc hQ v ht
  rcases lt_or_ge t (-(2 * m)) with h | h
  · -- the ruled band
    refine injective_of_horizontal _ ?_ ?_ hpos.ne'
    · rw [tailChart, hfst, stepDown_of_le (by linarith) h.le]
      simp [coreRuling_height]
    · rw [tailChart, hfst, stepDown_of_le (by linarith) h.le, sub_self, zero_smul, zero_add,
        one_smul]
      exact coreRuling_ne_zero hm hne hacute ht
  · -- the blend with the surface
    have hzone : t ∈ Icc (-(6 * m)) 0 := ⟨by linarith, ht⟩
    have hsnd : fderiv ℝ (tailChart κ x₀ m Q v) (x₀, t) (0, 1) = fderiv ℝ κ (x₀, t) (0, 1) := by
      rw [fderiv_tailChart_core_snd hm hκ hQc hQ]
      have : core κ x₀ m Q v =ᶠ[nhds t] fun s => κ (x₀, s) := by
        filter_upwards [Ioi_mem_nhds (show -(5 / 2 * m) < t by linarith)] with s hs
        exact core_of_ge' hm v (by linarith [mem_Ioi.1 hs]) (hQ s (le_of_lt hs))
      rw [this.deriv_eq, (hasDerivAt_col hκd).deriv]
    set χ := stepDown (-(2 * m)) (-m) t with hχ
    have hχ0 : 0 ≤ χ := stepDown_nonneg _ _ _
    have hχ1 : χ ≤ 1 := stepDown_le_one _ _ _
    have hh : 0 < (fderiv ℝ κ (x₀, t) (0, 1)).2.2 := by
      rw [← deriv_colHeight hκd]
      exact hup t hzone
    have hcoef : 0 < 1 - χ + χ * (fderiv ℝ κ (x₀, t) (0, 1)).2.2 := by
      rcases hχ0.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 hh)
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [clm_apply_eq, hsnd] at hab
    rw [tailChart, hfst, coreRuling_of_ge hm h, horRuling_eq] at hab
    have key : fderiv ℝ κ (x₀, t)
        (a * (1 - χ + χ * (fderiv ℝ κ (x₀, t) (0, 1)).2.2),
          b - a * χ * (fderiv ℝ κ (x₀, t) (1, 0)).2.2) = 0 := by
      rw [clm_apply_eq, ← hab]
      module
    have hz := (injective_iff_map_eq_zero (fderiv ℝ κ (x₀, t))).1 (hinj t hzone) _ key
    have ha : a = 0 := by
      have := congrArg Prod.fst hz
      simp only [Prod.fst_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hcoef.ne'
    have hb : b = 0 := by
      have := congrArg Prod.snd hz
      simp only [Prod.snd_zero, ha, zero_mul, sub_zero] at this
      exact this
    rw [ha, hb]
    rfl

/-- Below `-2m` the rows of the chart are horizontal. -/
theorem fderiv_tailChart_fst_height (hm : 0 < m) (hκ : ContDiff ℝ ∞ κ) {Q : ℝ → ℝ × ℝ}
    (hQc : ContDiff ℝ ∞ Q) (v : ℝ × ℝ) {q : ℝ × ℝ} (hq : q.2 ≤ -(2 * m)) :
    (fderiv ℝ (tailChart κ x₀ m Q v) q (1, 0)).2.2 = 0 := by
  have hd : HasFDerivAt (tailChart κ x₀ m Q v) (fderiv ℝ (tailChart κ x₀ m Q v) q) q :=
    ((contDiff_tailChart hκ hQc v).differentiable (by simp) q).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (q.1 + s, q.2)) ((1 : ℝ), (0 : ℝ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add q.1).prodMk (hasDerivAt_const (0 : ℝ) q.2)
  have hd' : HasFDerivAt (tailChart κ x₀ m Q v) (fderiv ℝ (tailChart κ x₀ m Q v) q)
      ((fun s : ℝ => (q.1 + s, q.2)) 0) := by
    simpa using hd
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      ((tailChart κ x₀ m Q v ∘ fun s : ℝ => (q.1 + s, q.2)) 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have hconst : ((fun p : ℝ × ℝ × ℝ => p.2.2) ∘ tailChart κ x₀ m Q v ∘
      fun s : ℝ => (q.1 + s, q.2)) = fun _ => coreHeight κ x₀ m q.2 := by
    funext s
    simp only [Function.comp_apply]
    rw [tailChart_of_le hm Q v (q := (q.1 + s, q.2)) hq]
    simp [coreRuling_height]
  rw [hconst] at h3
  exact h3.unique (hasDerivAt_const (0 : ℝ) _)

end RibbonGraphB.TailExists

end
