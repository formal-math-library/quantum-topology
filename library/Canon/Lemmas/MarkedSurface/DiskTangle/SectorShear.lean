/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.PolarShear
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A polar shear that turns one radius of the unit disc

For a direction `u` and a scale `c ≥ 4` this file constructs a continuous family `G t`,
`0 ≤ t ≤ 1`, of homeomorphisms of the plane which preserve the circles about the origin, start at
the identity, move only points of a narrow sector about the ray of `u` inside the circle of
radius `exp (1 / c)`, and at time `1` turn the radius of the unit disc in the direction `u` by
the angle `1 / c`.  In the logarithmic polar coordinate `w ↦ u * exp (w / c)` the map `G 1` sends
the real axis to the graph of `x ↦ max 0 (min 1 (1 - x))`: the horizontal line at height `1` over
the negative axis, a side of the square `|re w| + |im w| = 1` over `[0, 1]`, and the axis itself
beyond.

## Main results

* `Complex.abs_arg_le_of_norm_eq_one`: the argument of a point of the unit circle is at most
  `π / 2` times its distance from `1`.
* `Complex.exists_sectorShear`: the family of shears.
-/

open Set Metric Topology

namespace Complex

/-- The logarithmic polar coordinate of the plane with direction `u` and scale `c`: the point
with the coordinate `w` is `u * exp (w / c)`.  Horizontal lines go to the rays from the origin,
the real axis to the ray of `u`, and vertical lines to the circles about the origin. -/
noncomputable def logPolar (c : ℝ) (u w : ℂ) : ℂ := u * exp (w / c)

section LogPolar

variable {c : ℝ} {u w w' : ℂ}

theorem logPolar_ne_zero (hu : u ≠ 0) : logPolar c u w ≠ 0 :=
  mul_ne_zero hu (exp_ne_zero _)

theorem continuous_logPolar : Continuous (logPolar c u) :=
  continuous_const.mul (continuous_exp.comp (continuous_id.div_const _))

theorem norm_logPolar (hu : ‖u‖ = 1) : ‖logPolar c u w‖ = Real.exp (w.re / c) := by
  rw [logPolar, norm_mul, hu, one_mul, norm_exp, div_ofReal_re]

theorem logPolar_add : logPolar c u (w + w') = logPolar c u w * exp (w' / c) := by
  rw [logPolar, logPolar, add_div, exp_add, mul_assoc]

/-- The point with the real coordinate `c * log s` is the point `s * u` of the ray of `u`. -/
theorem logPolar_log (hc : c ≠ 0) {s : ℝ} (hs : 0 < s) :
    logPolar c u ((c * Real.log s : ℝ) : ℂ) = s * u := by
  rw [logPolar, ofReal_mul, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hc), ← ofReal_exp,
    Real.exp_log hs, mul_comm]

/-- On the strip `|im w| ≤ 8` the logarithmic polar coordinate with a scale `c ≥ 4` is inverted
by the principal branch of the logarithm. -/
theorem log_logPolar_div (hc : 4 ≤ c) (hu : u ≠ 0) (hw : |w.im| ≤ 8) :
    logPolar c u w / u ∈ slitPlane ∧ c * log (logPolar c u w / u) = w := by
  have hc0 : 0 < c := by linarith
  have h1 : logPolar c u w / u = exp (w / c) := by rw [logPolar, mul_div_cancel_left₀ _ hu]
  have h2 : |(w / c).im| < Real.pi := by
    rw [div_ofReal_im, abs_div, abs_of_pos hc0, div_lt_iff₀ hc0]
    nlinarith [Real.pi_gt_three]
  have h3 : log (exp (w / c)) = w / c :=
    log_exp (abs_lt.1 h2).1 (abs_lt.1 h2).2.le
  rw [h1]
  refine ⟨?_, ?_⟩
  · rw [mem_slitPlane_iff_arg]
    refine ⟨?_, exp_ne_zero _⟩
    rw [← log_im, h3]
    exact (abs_lt.1 h2).2.ne
  · rw [h3, mul_div_cancel₀ _ (ofReal_ne_zero.2 hc0.ne')]

/-- On the strip `|im w| ≤ 8` the logarithmic polar coordinate with a scale `c ≥ 4` is
injective. -/
theorem logPolar_inj (hc : 4 ≤ c) (hu : u ≠ 0) (hw : |w.im| ≤ 8) (hw' : |w'.im| ≤ 8)
    (h : logPolar c u w = logPolar c u w') : w = w' := by
  rw [← (log_logPolar_div hc hu hw).2, h, (log_logPolar_div hc hu hw').2]

end LogPolar

/-- The argument of a point of the unit circle is at most `π / 2` times its distance
from `1`. -/
theorem abs_arg_le_of_norm_eq_one {ξ : ℂ} (hξ : ‖ξ‖ = 1) : |arg ξ| ≤ Real.pi / 2 * ‖ξ - 1‖ := by
  have h1 : exp (I * (arg ξ : ℂ)) = ξ := by
    have h := norm_mul_exp_arg_mul_I ξ
    rwa [hξ, ofReal_one, one_mul, mul_comm] at h
  have h2 : ‖ξ - 1‖ = 2 * |Real.sin (arg ξ / 2)| := by
    have h := norm_exp_I_mul_ofReal_sub_one (arg ξ)
    rw [h1] at h
    rw [h, Real.norm_eq_abs, abs_mul, abs_two]
  have hpi := Real.pi_pos
  have h3 : |arg ξ| / Real.pi ≤ |Real.sin (arg ξ / 2)| := by
    rcases le_total 0 (arg ξ) with h0 | h0
    · have h4 := Real.mul_le_sin (x := arg ξ / 2) (by linarith)
        (by linarith [arg_le_pi ξ])
      rw [abs_of_nonneg h0]
      refine le_trans (le_of_eq ?_) (h4.trans (le_abs_self _))
      field_simp
    · have h4 := Real.mul_le_sin (x := -(arg ξ / 2)) (by linarith)
        (by linarith [neg_pi_lt_arg ξ])
      rw [Real.sin_neg] at h4
      rw [abs_of_nonpos h0]
      refine le_trans (le_of_eq ?_) (h4.trans (neg_le_abs _))
      field_simp
  rw [h2]
  have h5 : |arg ξ| = Real.pi * (|arg ξ| / Real.pi) := by field_simp
  rw [h5]
  nlinarith

private theorem abs_max_zero_sub_le (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rw [max_comm 0 x, max_comm 0 y]
  exact abs_max_sub_max_le_abs x y 0

/-- **A polar shear that turns one radius.**  For a direction `u` and `c ≥ 4` there is a
continuous family `G t`, `0 ≤ t ≤ 1`, of bijections of the plane with continuous inverses
`G' t`, starting at the identity and preserving the norm, which move only points of the disc of
radius `exp (-1 / c)` and of the image of the rectangle `[-1, 1] × [-π, π]` under the logarithmic
polar coordinate `w ↦ u * exp (w / c)`; `G 1` fixes the rays in the directions at distance at
least `2 / c` from `u`, turns the radius of the unit disc in the direction `u` by the angle
`1 / c`, and sends the point with the real coordinate `x` to the point with the coordinate
`x + i max 0 (min 1 (1 - x))`. -/
theorem exists_sectorShear {c : ℝ} (hc : 4 ≤ c) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ G G' : unitInterval → ℂ → ℂ,
      Continuous (fun x : unitInterval × ℂ => G x.1 x.2) ∧ (∀ t, Continuous (G' t)) ∧
      (∀ t z, G' t (G t z) = z) ∧ (∀ t z, G t (G' t z) = z) ∧ (∀ z, G 0 z = z) ∧
      (∀ t z, ‖G t z‖ = ‖z‖) ∧
      (∀ t z, z ∉ closedBall (0 : ℂ) (Real.exp (-1 / c)) ∪
          logPolar c u '' (Icc (-1) 1 ×ℂ Icc (-Real.pi) Real.pi) → G t z = z) ∧
      (∀ v : ℂ, ‖v‖ = 1 → 2 / c ≤ ‖v - u‖ → ∀ s : ℝ, 0 ≤ s → G 1 (s * v) = s * v) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 1 → G 1 (s * u) = s * logPolar c u I) ∧
      ∀ x : ℝ, G 1 (logPolar c u x) =
        logPolar c u (x + (max 0 (min 1 (1 - x)) : ℝ) * I) := by
  have hc0 : 0 < c := by linarith
  have hcne : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc0.ne'
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  -- the amplitude and the angle
  set a : ℝ → ℝ := fun r => max 0 (min 1 (1 - c * Real.log r)) / c with ha
  set Θ : ℂ → ℝ := fun z => a ‖z‖ * max 0 (1 - c / 2 * ‖z / (‖z‖ : ℂ) - u‖) with hΘ
  have ha0 : ∀ r, 0 ≤ a r := fun r => div_nonneg (le_max_left _ _) hc0.le
  have ha1 : ∀ r, a r ≤ 1 / c := fun r =>
    div_le_div_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) hc0.le
  have hac : Continuous fun x : ℝ => max 0 (min 1 (1 - c * x)) / c := by fun_prop
  have hΘc : ContinuousOn Θ {0}ᶜ := by
    have h1 : ContinuousOn (fun z : ℂ => Real.log ‖z‖) {0}ᶜ :=
      continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz
    have h2 : ContinuousOn (fun z : ℂ => z / (‖z‖ : ℂ)) {0}ᶜ :=
      continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz => ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have h3 : ContinuousOn (fun z : ℂ => max 0 (1 - c / 2 * ‖z / (‖z‖ : ℂ) - u‖)) {0}ᶜ := by
      have h4 : Continuous fun w : ℂ => max 0 (1 - c / 2 * ‖w - u‖) := by fun_prop
      exact h4.comp_continuousOn h2
    exact (hac.comp_continuousOn h1).mul h3
  have hΘ0 : ∀ z : ℂ, 1 ≤ c / 2 * ‖z / (‖z‖ : ℂ) - u‖ → Θ z = 0 := fun z hz => by
    simp only [hΘ]
    rw [max_eq_left (by linarith), mul_zero]
  have hΘu : ∀ r : ℝ, 0 < r → Θ (r * u) = a r := fun r hr => by
    simp only [hΘ]
    have h1 : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have h2 : (r : ℂ) * u / (r : ℂ) = u := by
      field_simp [ofReal_ne_zero.2 hr.ne']
    rw [h1, h2, sub_self, norm_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one]
  have hlip : ∀ t : unitInterval, ∀ z z' : ℂ, ‖z‖ = ‖z'‖ →
      |(t : ℝ) * Θ z - (t : ℝ) * Θ z'| * ‖z‖ ≤ 1 / 2 * ‖z - z'‖ := by
    intro t z z' hn
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
    · rw [← h0, mul_zero]
      positivity
    · set r := ‖z‖ with hr
      simp only [hΘ]
      rw [← hn, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg t.2.1,
        abs_of_nonneg (ha0 r)]
      have h1 : |max 0 (1 - c / 2 * ‖z / (r : ℂ) - u‖) - max 0 (1 - c / 2 * ‖z' / (r : ℂ) - u‖)|
          ≤ c / 2 * (‖z - z'‖ / r) := by
        refine (abs_max_zero_sub_le _ _).trans ?_
        have h2 : (1 - c / 2 * ‖z / (r : ℂ) - u‖) - (1 - c / 2 * ‖z' / (r : ℂ) - u‖) =
            c / 2 * (‖z' / (r : ℂ) - u‖ - ‖z / (r : ℂ) - u‖) := by ring
        rw [h2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
        have h3 : z' / (r : ℂ) - u - (z / (r : ℂ) - u) = (z' - z) / (r : ℂ) := by ring
        rw [h3, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos h0, norm_sub_rev]
      have h4 : (t : ℝ) * (a r * (c / 2 * (‖z - z'‖ / r))) * r ≤ 1 / 2 * ‖z - z'‖ := by
        have h5 : a r * (c / 2 * (‖z - z'‖ / r)) * r = a r * c / 2 * ‖z - z'‖ := by
          field_simp
        have h6 : a r * c ≤ 1 := by
          have := ha1 r
          rw [le_div_iff₀ hc0] at this
          exact this
        have h7 : 0 ≤ a r * c / 2 * ‖z - z'‖ := by
          have := ha0 r
          positivity
        have h8 : a r * c / 2 * ‖z - z'‖ ≤ 1 / 2 * ‖z - z'‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        calc (t : ℝ) * (a r * (c / 2 * (‖z - z'‖ / r))) * r
            = (t : ℝ) * (a r * c / 2 * ‖z - z'‖) := by rw [← h5]; ring
          _ ≤ 1 * (a r * c / 2 * ‖z - z'‖) := mul_le_mul_of_nonneg_right t.2.2 h7
          _ ≤ 1 / 2 * ‖z - z'‖ := by rw [one_mul]; exact h8
      refine le_trans ?_ h4
      refine mul_le_mul_of_nonneg_right ?_ h0.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (ha0 r)) t.2.1
  -- the shears
  have hex : ∀ t : unitInterval, ∃ Ψ : ℂ ≃ₜ ℂ,
      ∀ z, Ψ z = z * exp (I * (((t : ℝ) * Θ z : ℝ) : ℂ)) := fun t =>
    exists_homeomorph_polarShear (Θ := fun z => (t : ℝ) * Θ z)
      (continuousOn_const.mul hΘc) (by norm_num : (1 / 2 : ℝ) < 1) (hlip t)
  choose Ψ hΨ using hex
  have hfix : ∀ (t : unitInterval) (z : ℂ), Θ z = 0 →
      z * exp (I * (((t : ℝ) * Θ z : ℝ) : ℂ)) = z := fun t z h => by
    rw [h, mul_zero, ofReal_zero, mul_zero, exp_zero, mul_one]
  have hone : ∀ z : ℂ, z * exp (I * ((((1 : unitInterval) : ℝ) * Θ z : ℝ) : ℂ)) =
      z * exp (I * (Θ z : ℂ)) := fun z => by
    rw [Set.Icc.coe_one, one_mul]
  have hlog : ∀ x : ℝ, a (Real.exp (x / c)) = max 0 (min 1 (1 - x)) / c := fun x => by
    simp only [ha]
    rw [Real.log_exp, mul_div_cancel₀ _ hc0.ne']
  refine ⟨fun t z => z * exp (I * (((t : ℝ) * Θ z : ℝ) : ℂ)), fun t => (Ψ t).symm, ?_,
    fun t => (Ψ t).symm.continuous, fun t z => ?_, fun t z => ?_, fun z => ?_, fun t z => ?_,
    fun t z hz => ?_, fun v hv hvu s hs => ?_, fun s hs hs1 => ?_, fun x => ?_⟩
  · exact (continuous_polarShear hΘc).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · change (Ψ t).symm (z * exp (I * (((t : ℝ) * Θ z : ℝ) : ℂ))) = z
    rw [← hΨ t z, Homeomorph.symm_apply_apply]
  · change (Ψ t).symm z * exp (I * (((t : ℝ) * Θ ((Ψ t).symm z) : ℝ) : ℂ)) = z
    rw [← hΨ t, Homeomorph.apply_symm_apply]
  · change z * exp (I * ((((0 : unitInterval) : ℝ) * Θ z : ℝ) : ℂ)) = z
    rw [Set.Icc.coe_zero, zero_mul, ofReal_zero, mul_zero, exp_zero, mul_one]
  · exact norm_mul_exp_I_mul z _
  · -- the support
    refine hfix t z ?_
    have hz1 : z ∉ closedBall (0 : ℂ) (Real.exp (-1 / c)) := fun h => hz (Or.inl h)
    rw [mem_closedBall_zero_iff, not_le] at hz1
    have hr : 0 < ‖z‖ := (Real.exp_pos _).trans hz1
    by_cases hsec : 1 ≤ c / 2 * ‖z / (‖z‖ : ℂ) - u‖
    · exact hΘ0 z hsec
    rw [not_le] at hsec
    have hlog1 : -1 < c * Real.log ‖z‖ := by
      have h1 : -1 / c < Real.log ‖z‖ := by
        rwa [← Real.lt_log_iff_exp_lt hr] at hz1
      rw [div_lt_iff₀ hc0] at h1
      linarith
    by_cases hlog2 : 1 ≤ c * Real.log ‖z‖
    · simp only [hΘ, ha]
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), zero_div, zero_mul]
    rw [not_le] at hlog2
    exfalso
    refine hz (Or.inr ?_)
    set ξ : ℂ := z / (‖z‖ : ℂ) / u with hξ
    have hrne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have hξn : ‖ξ‖ = 1 := by
      rw [hξ, norm_div, norm_div, hu, div_one, norm_real, Real.norm_eq_abs, abs_norm,
        div_self hr.ne']
    have hξ1 : ‖ξ - 1‖ = ‖z / (‖z‖ : ℂ) - u‖ := by
      have h1 : ξ - 1 = (z / (‖z‖ : ℂ) - u) / u := by
        rw [hξ]
        field_simp
      rw [h1, norm_div, hu, div_one]
    have harg := abs_arg_le_of_norm_eq_one hξn
    rw [hξ1] at harg
    have hpi := Real.pi_pos
    have harg' : c * |arg ξ| < Real.pi := by
      have h1 : c * |arg ξ| ≤ Real.pi * (c / 2 * ‖z / (‖z‖ : ℂ) - u‖) := by
        have := mul_le_mul_of_nonneg_left harg hc0.le
        linarith
      have h2 : Real.pi * (c / 2 * ‖z / (‖z‖ : ℂ) - u‖) < Real.pi * 1 :=
        mul_lt_mul_of_pos_left hsec hpi
      linarith
    have harg'' := abs_lt.1 (by rwa [← abs_of_pos hc0, ← abs_mul] at harg' :
      |c * arg ξ| < Real.pi)
    refine ⟨((c * Real.log ‖z‖ : ℝ) : ℂ) + ((c * arg ξ : ℝ) : ℂ) * I, ?_, ?_⟩
    · rw [mem_reProdIm]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add, mem_Icc]
      exact ⟨⟨hlog1.le, hlog2.le⟩, harg''.1.le, harg''.2.le⟩
    · change u * exp ((((c * Real.log ‖z‖ : ℝ) : ℂ) + ((c * arg ξ : ℝ) : ℂ) * I) / c) = z
      have h1 : (((c * Real.log ‖z‖ : ℝ) : ℂ) + ((c * arg ξ : ℝ) : ℂ) * I) / c =
          ((Real.log ‖z‖ : ℝ) : ℂ) + (arg ξ : ℂ) * I := by
        push_cast
        field_simp
      have h2 : exp ((arg ξ : ℂ) * I) = ξ := by
        have h := norm_mul_exp_arg_mul_I ξ
        rwa [hξn, ofReal_one, one_mul] at h
      rw [h1, exp_add, ← ofReal_exp, Real.exp_log hr, h2, hξ]
      field_simp
  · -- the rays in the other directions
    change (s : ℂ) * v * exp (I * ((((1 : unitInterval) : ℝ) * Θ (s * v) : ℝ) : ℂ)) = s * v
    rcases eq_or_lt_of_le hs with h0 | h0
    · rw [← h0, ofReal_zero, zero_mul, zero_mul]
    · refine hfix 1 _ (hΘ0 _ ?_)
      have h1 : ‖(s : ℂ) * v‖ = s := by
        rw [norm_mul, hv, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos h0]
      have h2 : (s : ℂ) * v / (s : ℂ) = v := by
        field_simp [ofReal_ne_zero.2 h0.ne']
      rw [h1, h2]
      have h3 := mul_le_mul_of_nonneg_left hvu (by positivity : (0 : ℝ) ≤ c / 2)
      have h4 : c / 2 * (2 / c) = 1 := by field_simp
      linarith
  · -- the radius in the direction `u`
    change (s : ℂ) * u * exp (I * ((((1 : unitInterval) : ℝ) * Θ (s * u) : ℝ) : ℂ)) =
      s * (u * exp (I / c))
    rcases eq_or_lt_of_le hs with h0 | h0
    · rw [← h0, ofReal_zero, zero_mul, zero_mul, zero_mul]
    · have h1 : Θ (s * u) = 1 / c := by
        rw [hΘu s h0]
        simp only [ha]
        have h2 : Real.log s ≤ 0 := Real.log_nonpos hs hs1
        have h3 : 0 ≤ -(c * Real.log s) := by
          have := mul_nonneg hc0.le (neg_nonneg.2 h2)
          linarith
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [hone, h1, mul_assoc]
      congr 2
      push_cast
      field_simp
  · -- the real axis of the logarithmic coordinate
    change u * exp (x / c) * exp (I * ((((1 : unitInterval) : ℝ) * Θ (u * exp (x / c)) : ℝ) : ℂ))
      = u * exp ((x + (max 0 (min 1 (1 - x)) : ℝ) * I) / c)
    have h1 : u * exp ((x : ℂ) / c) = ((Real.exp (x / c) : ℝ) : ℂ) * u := by
      rw [ofReal_exp, ofReal_div, mul_comm]
    have h2 : Θ (u * exp ((x : ℂ) / c)) = max 0 (min 1 (1 - x)) / c := by
      rw [h1, hΘu _ (Real.exp_pos _), hlog]
    rw [hone, h2, mul_assoc, ← exp_add]
    congr 2
    push_cast
    field_simp

end Complex
