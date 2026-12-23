/-
Curves spliced by a smooth step: the derivative and two estimates.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Curves spliced by a smooth step

Two curves `g` and `c` with `g 0 = c 0` are spliced by the smooth step between the times `δ` and
`2 * δ`: the spliced curve is `t ↦ g t + smoothStep δ (2 * δ) t • (c t - g t)`. Its velocity is a
mean of the velocities of `g` and `c`, up to an error that is controlled by the difference of
the two velocities, uniformly in `δ`.

## Main results

* `RibbonGraphB.exists_deriv_smoothStep_le`: the derivative of the smooth step between `a` and
  `b` is at most `M / (b - a)` for a universal constant `M`.
* `RibbonGraphB.hasDerivAt_spliced`: the velocity of a spliced curve.
* `RibbonGraphB.abs_form_deriv_spliced_sub_le`: a continuous linear form of the velocity of the
  spliced curve differs from the mean of its values on the two velocities by at most `2 * M * ε`,
  if its values on the two velocities differ by at most `ε` up to the time `2 * δ`.
* `RibbonGraphB.norm_spliced_sub_le`: a point of the spliced curve is as near to a given point
  as the farther of the two points of the curves.
-/

open Set
open scoped ContDiff Topology

namespace RibbonGraphB

/-- A mean of two numbers that are at least `L` is at least `L`. -/
theorem le_mean {ρ x y L : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hx : L ≤ x) (hy : L ≤ y) :
    L ≤ (1 - ρ) * x + ρ * y := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx), mul_nonneg h0 (sub_nonneg.2 hy)]

/-- A mean of two numbers of absolute value at most `U` has absolute value at most `U`. -/
theorem abs_mean_le {ρ x y U : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hx : |x| ≤ U) (hy : |y| ≤ U) :
    |(1 - ρ) * x + ρ * y| ≤ U := by
  rw [abs_le] at hx hy ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.1),
      mul_nonneg h0 (sub_nonneg.2 hy.1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx.2),
      mul_nonneg h0 (sub_nonneg.2 hy.2)]

/-- The derivative of the smooth step between `a` and `b` is at most `M / (b - a)`, for one
constant `M` and all `a < b`. -/
theorem exists_deriv_smoothStep_le :
    ∃ M : ℝ, 0 < M ∧ ∀ a b t : ℝ, a < b → |deriv (smoothStep a b) t| ≤ M / (b - a) := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) := hsm.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  have h0 : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    rcases lt_or_ge x 0 with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq]
      simp
    · have h1 : 1 < x := by
        by_contra h1
        exact hx ⟨h, not_lt.1 h1⟩
      have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq]
      simp
  have hb : ∀ x, |deriv Real.smoothTransition x| ≤ max C 1 := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hC x hx).trans (le_max_left _ _)
    · rw [h0 x hx, abs_zero]
      positivity
  refine ⟨max C 1, by positivity, fun a b t hab => ?_⟩
  have hd : HasDerivAt (smoothStep a b)
      (deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) t := by
    have h1 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((t - a) / (b - a))) ((t - a) / (b - a)) :=
      (hsm.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
    exact h1.comp t h2
  rw [hd.deriv, abs_mul, abs_of_pos (one_div_pos.2 (sub_pos.2 hab)), mul_one_div]
  exact div_le_div_of_nonneg_right (hb _) (sub_pos.2 hab).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity of two curves spliced by a smooth step. -/
theorem hasDerivAt_spliced {g c : ℝ → E} {g' c' : E} {δ t : ℝ} (hg : HasDerivAt g g' t)
    (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => g t + smoothStep δ (2 * δ) t • (c t - g t))
      (g' + (smoothStep δ (2 * δ) t • (c' - g') +
        deriv (smoothStep δ (2 * δ)) t • (c t - g t))) t := by
  have hρ : HasDerivAt (smoothStep δ (2 * δ)) (deriv (smoothStep δ (2 * δ)) t) t :=
    ((contDiff_smoothStep _ _).differentiable (by simp) t).hasDerivAt
  exact hg.add (hρ.smul (hc.sub hg))

/-- A continuous linear form of the velocity of two curves spliced between the times `δ` and
`2 * δ` differs from the mean of its values on the two velocities by at most `2 * M * ε`, if the
curves start at one point and the values of the form on their velocities differ by at most `ε`
up to the time `2 * δ`. Here `M` bounds the derivatives of the smooth steps. -/
theorem abs_form_deriv_spliced_sub_le {M : ℝ}
    (hM : ∀ a b t : ℝ, a < b → |deriv (smoothStep a b) t| ≤ M / (b - a))
    {g c : ℝ → E} (hg : Differentiable ℝ g) (hc : Differentiable ℝ c) (h0 : g 0 = c 0)
    (χ : E →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : ∀ s ∈ Icc 0 (2 * δ), |χ (deriv c s) - χ (deriv g s)| ≤ ε) (t : ℝ) :
    |χ (deriv (fun t => g t + smoothStep δ (2 * δ) t • (c t - g t)) t) -
      ((1 - smoothStep δ (2 * δ) t) * χ (deriv g t) +
        smoothStep δ (2 * δ) t * χ (deriv c t))| ≤ 2 * M * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 ⟨le_rfl, by linarith⟩)
  have hM0 : 0 ≤ M := by
    have := hM 0 1 0 one_pos
    rw [sub_zero, div_one] at this
    exact (abs_nonneg _).trans this
  rw [(hasDerivAt_spliced (hg t).hasDerivAt (hc t).hasDerivAt (δ := δ)).deriv]
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  have e : χ (deriv g t) + (smoothStep δ (2 * δ) t * (χ (deriv c t) - χ (deriv g t)) +
      deriv (smoothStep δ (2 * δ)) t * (χ (c t) - χ (g t))) -
      ((1 - smoothStep δ (2 * δ) t) * χ (deriv g t) + smoothStep δ (2 * δ) t * χ (deriv c t)) =
      deriv (smoothStep δ (2 * δ)) t * (χ (c t) - χ (g t)) := by ring
  rw [e, abs_mul]
  by_cases ht : t ∈ Icc δ (2 * δ)
  · have hdiff : ∀ s, HasDerivAt (fun s => χ (c s) - χ (g s))
        (χ (deriv c s) - χ (deriv g s)) s := fun s =>
      (χ.hasFDerivAt.comp_hasDerivAt s (hc s).hasDerivAt).sub
        (χ.hasFDerivAt.comp_hasDerivAt s (hg s).hasDerivAt)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => χ (c s) - χ (g s))
      (s := Icc 0 (2 * δ)) (C := ε) (fun s _ => (hdiff s).differentiableAt)
      (fun s hs => by rw [(hdiff s).deriv]; exact hε s hs) (convex_Icc _ _)
      (x := 0) (y := t) ⟨le_rfl, by linarith⟩ ⟨by linarith [ht.1], ht.2⟩
    rw [h0, sub_self, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t)] at hmv
    have hρ := hM δ (2 * δ) t (by linarith)
    have hw : 2 * δ - δ = δ := by ring
    rw [hw] at hρ
    calc |deriv (smoothStep δ (2 * δ)) t| * |χ (c t) - χ (g t)|
        ≤ M / δ * (ε * (2 * δ)) :=
          mul_le_mul hρ (hmv.trans (mul_le_mul_of_nonneg_left ht.2 hε0)) (abs_nonneg _)
            (div_nonneg hM0 hδ.le)
      _ = 2 * M * ε := by
          field_simp
  · have hz : deriv (smoothStep δ (2 * δ)) t = 0 := by
      rcases lt_or_ge t δ with h | h
      · exact deriv_smoothStep_of_lt (by linarith) h
      · have h2 : 2 * δ < t := by
          by_contra h2
          exact ht ⟨h, not_lt.1 h2⟩
        exact deriv_smoothStep_of_gt (by linarith) h2
    rw [hz, abs_zero, zero_mul]
    positivity

/-- A point between two points `g` and `c` is as near to a point `p` as the farther of the
two. -/
theorem norm_spliced_sub_le (g c p : E) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ‖g + ρ • (c - g) - p‖ ≤ max ‖g - p‖ ‖c - p‖ := by
  have e : g + ρ • (c - g) - p = (1 - ρ) • (g - p) + ρ • (c - p) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  calc ‖(1 - ρ) • (g - p) + ρ • (c - p)‖
      ≤ ‖(1 - ρ) • (g - p)‖ + ‖ρ • (c - p)‖ := norm_add_le _ _
    _ = (1 - ρ) * ‖g - p‖ + ρ * ‖c - p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
    _ ≤ (1 - ρ) * max ‖g - p‖ ‖c - p‖ + ρ * max ‖g - p‖ ‖c - p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 h1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
    _ = max ‖g - p‖ ‖c - p‖ := by ring

end RibbonGraphB
