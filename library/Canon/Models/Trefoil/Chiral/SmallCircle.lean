import Mathlib.Analysis.Calculus.FDeriv.Comp
import Canon.Models.Winding

namespace SmallCircle

open unitInterval Real Winding Filter Topology

section Loop

/-- The loop `t ↦ ℓ t / ‖ℓ t‖` in the circle, for a closed loop `ℓ` in `ℂ` that never
vanishes. -/
noncomputable def loopOf (ℓ : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1) :
    Path (normC ℓ h0 0) (normC ℓ h0 0) where
  toContinuousMap := normC ℓ h0
  source' := rfl
  target' := by
    change normC ℓ h0 1 = normC ℓ h0 0
    exact Circle.ext (by rw [coe_normC, coe_normC, hc])

/-- The winding number of a closed loop in `ℂ` that never vanishes: the winding number of
`t ↦ ℓ t / ‖ℓ t‖` in the circle. -/
noncomputable def windL (ℓ : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1) : ℤ :=
  wind (loopOf ℓ h0 hc)

/-- Any continuous lift `Γ` of `t ↦ ℓ t / ‖ℓ t‖` through `s ↦ exp (s i)` increases by
`2 * π * windL ℓ`. -/
theorem windL_spec (ℓ : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1) {Γ : C(I, ℝ)}
    (hΓ : ∀ s, Complex.exp (Γ s * Complex.I) = ℓ s / (‖ℓ s‖ : ℂ)) :
    Γ 1 - Γ 0 = 2 * π * windL ℓ h0 hc :=
  Winding.sub_eq_of_lift (loopOf ℓ h0 hc) fun s =>
    Circle.ext (by rw [Circle.coe_exp, hΓ]; exact (coe_normC ℓ h0 s).symm)

/-- The lift formula: `windL ℓ = (Γ 1 - Γ 0) / (2 * π)` for any continuous lift `Γ` of
`t ↦ ℓ t / ‖ℓ t‖` through `s ↦ exp (s i)`. -/
theorem windL_eq_lift (ℓ : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1) {Γ : C(I, ℝ)}
    (hΓ : ∀ s, Complex.exp (Γ s * Complex.I) = ℓ s / (‖ℓ s‖ : ℂ)) :
    (windL ℓ h0 hc : ℝ) = (Γ 1 - Γ 0) / (2 * π) := by
  rw [windL_spec ℓ h0 hc hΓ]
  field_simp

/-- Every map of the interval into `ℂ` that never vanishes has a continuous lift of its
direction `t ↦ ℓ t / ‖ℓ t‖` through `s ↦ exp (s i)`. -/
theorem exists_lift (ℓ : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) :
    ∃ Γ : C(I, ℝ), ∀ s, Complex.exp (Γ s * Complex.I) = ℓ s / (‖ℓ s‖ : ℂ) := by
  obtain ⟨Γ, hΓ⟩ := Winding.exists_lift (normC ℓ h0)
  exact ⟨Γ, fun s => by rw [← Circle.coe_exp, hΓ s, coe_normC]⟩

/-- Two closed loops in `ℂ` with the same directions at every time have the same winding
number. -/
theorem windL_congr (ℓ ℓ' : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1)
    (h0' : ∀ t, ℓ' t ≠ 0) (hc' : ℓ' 0 = ℓ' 1)
    (h : ∀ t, ℓ t / (‖ℓ t‖ : ℂ) = ℓ' t / (‖ℓ' t‖ : ℂ)) :
    windL ℓ h0 hc = windL ℓ' h0' hc' := by
  obtain ⟨Γ, hΓ⟩ := exists_lift ℓ h0
  have e := windL_spec ℓ h0 hc hΓ
  have e' := windL_spec ℓ' h0' hc' (Γ := Γ) fun s => (hΓ s).trans (h s)
  exact int_eq_of_two_pi_mul (e.symm.trans e')

/-- Multiplying a closed loop in `ℂ` by a positive real number does not change its winding
number. -/
theorem windL_smul (ℓ ℓ' : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1)
    (h0' : ∀ t, ℓ' t ≠ 0) (hc' : ℓ' 0 = ℓ' 1) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, ℓ' t = ε • ℓ t) :
    windL ℓ' h0' hc' = windL ℓ h0 hc := by
  refine windL_congr ℓ' ℓ h0' hc' h0 hc fun t => ?_
  have hn : (‖ℓ t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h0 t)
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [h t, norm_smul, Real.norm_eq_abs, abs_of_pos hε, Complex.real_smul, Complex.ofReal_mul]
  field_simp

/-- CLOSENESS: two closed loops in `ℂ` such that the first is everywhere closer to the second
than the second is to the origin have the same winding number. -/
theorem windL_eq_of_norm_sub_lt (ℓ ℓ' : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1)
    (h0' : ∀ t, ℓ' t ≠ 0) (hc' : ℓ' 0 = ℓ' 1) (h : ∀ t, ‖ℓ t - ℓ' t‖ < ‖ℓ' t‖) :
    windL ℓ h0 hc = windL ℓ' h0' hc' := by
  have hslit : ∀ s, ℓ s / ℓ' s ∈ Complex.slitPlane := by
    intro s
    have hq : ℓ s / ℓ' s = 1 + (ℓ s - ℓ' s) / ℓ' s := by
      field_simp [h0' s]
      ring
    rw [hq]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (h0' s))]
    exact h s
  obtain ⟨Γ', hΓ'⟩ := exists_lift ℓ' h0'
  have hq : Continuous fun s => ℓ s / ℓ' s := ℓ.continuous.div ℓ'.continuous h0'
  have hcarg : Continuous fun s => Complex.arg (ℓ s / ℓ' s) :=
    continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := Complex.arg) (f := fun s => ℓ s / ℓ' s)
        (Complex.continuousAt_arg (hslit s)) hq.continuousAt
  let Γ : C(I, ℝ) := ⟨fun s => Complex.arg (ℓ s / ℓ' s) + Γ' s, by fun_prop⟩
  have hΓ : ∀ s, Complex.exp (Γ s * Complex.I) = ℓ s / (‖ℓ s‖ : ℂ) := by
    intro s
    have hn : (‖ℓ s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h0 s)
    have hn' : (‖ℓ' s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (h0' s)
    have hq0 : ℓ s / ℓ' s ≠ 0 := div_ne_zero (h0 s) (h0' s)
    have ha := Complex.norm_mul_exp_arg_mul_I (ℓ s / ℓ' s)
    have hqn : (‖ℓ s / ℓ' s‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hq0
    have hexp : Complex.exp (Complex.arg (ℓ s / ℓ' s) * Complex.I) =
        (ℓ s / ℓ' s) / (‖ℓ s / ℓ' s‖ : ℂ) := by
      rw [eq_div_iff hqn, mul_comm]
      exact ha
    simp only [Γ, ContinuousMap.coe_mk, Complex.ofReal_add, add_mul, Complex.exp_add, hexp,
      hΓ' s, norm_div, Complex.ofReal_div]
    field_simp [h0' s]
  have e := windL_spec ℓ h0 hc hΓ
  have e' := windL_spec ℓ' h0' hc' hΓ'
  simp only [Γ, ContinuousMap.coe_mk, hc, hc'] at e
  apply int_eq_of_two_pi_mul
  linarith

/-- The loop `t ↦ c * exp (2 * π * n * t * i)` winds `n` times, for `c ≠ 0`. -/
theorem windL_of_eq_mul_exp (ℓ : C(I, ℂ)) (h0 : ∀ t, ℓ t ≠ 0) (hc : ℓ 0 = ℓ 1) {c : ℂ}
    (hc0 : c ≠ 0) (n : ℤ) (h : ∀ t : I, ℓ t = c * Complex.exp (2 * π * n * (t : ℝ) * Complex.I)) :
    windL ℓ h0 hc = n := by
  let Γ : C(I, ℝ) := ⟨fun t => Complex.arg c + 2 * π * n * (t : ℝ), by fun_prop⟩
  have hΓ : ∀ s, Complex.exp (Γ s * Complex.I) = ℓ s / (‖ℓ s‖ : ℂ) := by
    intro s
    have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc0
    have ha := Complex.norm_mul_exp_arg_mul_I c
    have hexp : Complex.exp (Complex.arg c * Complex.I) = c / (‖c‖ : ℂ) := by
      rw [eq_div_iff hn, mul_comm]
      exact ha
    have hnorm : ‖Complex.exp (2 * π * n * (s : ℝ) * Complex.I)‖ = 1 := by
      exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * π * n * (s : ℝ))
    simp only [Γ, ContinuousMap.coe_mk, Complex.ofReal_add, add_mul, Complex.exp_add, hexp,
      h s, norm_mul, hnorm, mul_one]
    push_cast
    ring
  have e := windL_spec ℓ h0 hc hΓ
  simp only [Γ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero] at e
  apply int_eq_of_two_pi_mul
  linarith

/-- The loop `t ↦ c * exp (2 * π * n * t * i)` is closed. -/
theorem mul_exp_closed (c : ℂ) (n : ℤ) :
    c * Complex.exp (2 * π * n * ((0 : I) : ℝ) * Complex.I) =
      c * Complex.exp (2 * π * n * ((1 : I) : ℝ) * Complex.I) := by
  have e := Complex.exp_int_mul_two_pi_mul_I n
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
    mul_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [show (2 * π * n * Complex.I : ℂ) = n * (2 * π * Complex.I) by ring, e, mul_one]

/-- The loop `t ↦ c * exp (2 * π * n * t * i)` has norm `‖c‖` at every time. -/
theorem norm_mul_exp (c : ℂ) (n : ℤ) (t : I) :
    ‖c * Complex.exp (2 * π * n * (t : ℝ) * Complex.I)‖ = ‖c‖ := by
  have hnorm : ‖Complex.exp (2 * π * n * (t : ℝ) * Complex.I)‖ = 1 := by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * π * n * (t : ℝ))
  rw [norm_mul, hnorm, mul_one]

end Loop

section Ellipse

/-- The ellipse `t ↦ cos (2 π t) • α + sin (2 π t) • β` as a map of the interval into `ℂ`. -/
noncomputable def ellipse (α β : ℂ) : C(I, ℂ) :=
  ⟨fun t => Real.cos (2 * π * t) • α + Real.sin (2 * π * t) • β, by fun_prop⟩

/-- The values of `ellipse α β`. -/
theorem ellipse_apply (α β : ℂ) (t : I) :
    ellipse α β t = Real.cos (2 * π * t) • α + Real.sin (2 * π * t) • β := rfl

/-- The ellipse is closed. -/
theorem ellipse_closed (α β : ℂ) : ellipse α β 0 = ellipse α β 1 := by
  simp [ellipse_apply]

/-- The ellipse of two numbers `α, β` that are linearly independent over `ℝ` (nonzero
determinant) never passes through the origin. -/
theorem ellipse_ne_zero {α β : ℂ} (hD : α.re * β.im - α.im * β.re ≠ 0) (t : I) :
    ellipse α β t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [ellipse_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at hre him
  have hp := Real.sin_sq_add_cos_sq (2 * π * t)
  apply hD
  set c := Real.cos (2 * π * t)
  set s := Real.sin (2 * π * t)
  linear_combination (c * β.im - s * α.im) * hre + (s * α.re - c * β.re) * him
    - (α.re * β.im - α.im * β.re) * hp

/-- The ellipse as the sum of a loop running forwards and a loop running backwards:
`cos θ • α + sin θ • β = c₊ e^{iθ} + c₋ e^{-iθ}` with `c₊ = (α - iβ)/2`, `c₋ = (α + iβ)/2`. -/
theorem ellipse_eq (α β : ℂ) (t : I) :
    ellipse α β t = (α - Complex.I * β) / 2 * Complex.exp (2 * π * (1 : ℤ) * (t : ℝ) * Complex.I)
      + (α + Complex.I * β) / 2 * Complex.exp (2 * π * (-1 : ℤ) * (t : ℝ) * Complex.I) := by
  have e1 : (2 * π * (1 : ℤ) * (t : ℝ) * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (2 * π * (-1 : ℤ) * (t : ℝ) * Complex.I : ℂ) =
      ((-(2 * π * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, ellipse_apply, Complex.real_smul,
    Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The squared norms of the two halves of the ellipse differ by the determinant. -/
theorem norm_sq_sub_norm_sq (α β : ℂ) :
    ‖(α - Complex.I * β) / 2‖ ^ 2 - ‖(α + Complex.I * β) / 2‖ ^ 2 =
      α.re * β.im - α.im * β.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  norm_num
  ring

/-- THE ELLIPSE: for `α, β` with determinant `D ≠ 0`, the ellipse
`t ↦ cos (2 π t) • α + sin (2 π t) • β` winds once, in the direction of the sign of `D`. -/
theorem windL_ellipse {α β : ℂ} (hD : α.re * β.im - α.im * β.re ≠ 0) :
    windL (ellipse α β) (ellipse_ne_zero hD) (ellipse_closed α β) =
      if 0 < α.re * β.im - α.im * β.re then 1 else -1 := by
  have hN := norm_sq_sub_norm_sq α β
  split_ifs with hpos
  · have hlt : ‖(α + Complex.I * β) / 2‖ < ‖(α - Complex.I * β) / 2‖ := by
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      linarith
    have hc0 : (α - Complex.I * β) / 2 ≠ 0 :=
      norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt)
    let ℓ' : C(I, ℂ) :=
      ⟨fun t => (α - Complex.I * β) / 2 * Complex.exp (2 * π * (1 : ℤ) * (t : ℝ) * Complex.I),
        by fun_prop⟩
    have h0' : ∀ t, ℓ' t ≠ 0 := fun t =>
      mul_ne_zero hc0 (Complex.exp_ne_zero _)
    rw [windL_eq_of_norm_sub_lt (ellipse α β) ℓ' _ _ h0' (mul_exp_closed _ _) fun t => ?_,
      windL_of_eq_mul_exp ℓ' h0' _ hc0 1 fun t => rfl]
    change ‖ellipse α β t - (α - Complex.I * β) / 2 *
      Complex.exp (2 * π * (1 : ℤ) * (t : ℝ) * Complex.I)‖ <
      ‖(α - Complex.I * β) / 2 * Complex.exp (2 * π * (1 : ℤ) * (t : ℝ) * Complex.I)‖
    rw [ellipse_eq, add_sub_cancel_left, norm_mul_exp, norm_mul_exp]
    exact hlt
  · have hneg : α.re * β.im - α.im * β.re < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD
    have hlt : ‖(α - Complex.I * β) / 2‖ < ‖(α + Complex.I * β) / 2‖ := by
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      linarith
    have hc0 : (α + Complex.I * β) / 2 ≠ 0 :=
      norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt)
    let ℓ' : C(I, ℂ) :=
      ⟨fun t => (α + Complex.I * β) / 2 * Complex.exp (2 * π * (-1 : ℤ) * (t : ℝ) * Complex.I),
        by fun_prop⟩
    have h0' : ∀ t, ℓ' t ≠ 0 := fun t =>
      mul_ne_zero hc0 (Complex.exp_ne_zero _)
    rw [windL_eq_of_norm_sub_lt (ellipse α β) ℓ' _ _ h0' (mul_exp_closed _ _) fun t => ?_,
      windL_of_eq_mul_exp ℓ' h0' _ hc0 (-1) fun t => rfl]
    change ‖ellipse α β t - (α + Complex.I * β) / 2 *
      Complex.exp (2 * π * (-1 : ℤ) * (t : ℝ) * Complex.I)‖ <
      ‖(α + Complex.I * β) / 2 * Complex.exp (2 * π * (-1 : ℤ) * (t : ℝ) * Complex.I)‖
    rw [ellipse_eq, add_sub_cancel_right, norm_mul_exp, norm_mul_exp]
    exact hlt

end Ellipse

section Tool

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real-linear map sends the ellipse spanned by `u, v` to the ellipse spanned by their
images. -/
theorem map_ellipse (A : V →L[ℝ] ℂ) (u v : V) (t : I) :
    A (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v) = ellipse (A u) (A v) t := by
  rw [ellipse_apply, map_add, map_smul, map_smul]

/-- The points `cos (2 π t) • u + sin (2 π t) • v` lie within `‖u‖ + ‖v‖` of the origin. -/
theorem norm_ellipse_le (u v : V) (t : I) :
    ‖Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v‖ ≤ ‖u‖ + ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

/-- THE TOOL: let `G` have derivative `A` at a zero `p`, be continuous near `p`, and let
`A u, A v` have nonzero determinant `D`. Then every small enough circle
`t ↦ p + ε • (cos (2 π t) • u + sin (2 π t) • v)` avoids the zeros of `G`, and `G` winds along
it once, in the direction of the sign of `D`. -/
theorem windL_small_circle {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℂ}
    {A : V →L[ℝ] ℂ} {p u v : V} (hG : HasFDerivAt G A p) (hp : G p = 0)
    (hcont : ∀ᶠ x in 𝓝 p, ContinuousAt G x)
    (hD : (A u).re * (A v).im - (A u).im * (A v).re ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (h0 : ∀ t : I, G (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)) ≠ 0)
        (hc' : Continuous fun t : I =>
          G (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v))),
        windL ⟨_, hc'⟩ h0 (by simp) =
          if 0 < (A u).re * (A v).im - (A u).im * (A v).re then 1 else -1 := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp (ellipse (A u) (A v)).continuous).continuousOn
  set m := ‖ellipse (A u) (A v) t₀‖ with hm_def
  have hm : 0 < m := norm_pos_iff.mpr (ellipse_ne_zero hD t₀)
  have hmle : ∀ t, m ≤ ‖ellipse (A u) (A v) t‖ := fun t => ht₀ (Set.mem_univ t)
  set M := ‖u‖ + ‖v‖ + 1 with hM_def
  have hM : 0 < M := by positivity
  have hwM : ∀ t : I, ‖Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v‖ ≤ M := fun t =>
    (norm_ellipse_le u v t).trans (by linarith)
  have hη : 0 < m / (2 * M) := by positivity
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hG).def hη
  have ht : Tendsto (fun h : V => p + h) (𝓝 0) (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add (tendsto_id (x := 𝓝 (0 : V)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (ho.and (ht.eventually hcont))
  refine ⟨ρ / M, by positivity, fun ε hε hερ => ?_⟩
  have hsmall : ∀ t : I,
      ‖ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)‖ < ρ := by
    intro t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc ε * _ ≤ ε * M := mul_le_mul_of_nonneg_left (hwM t) hε.le
      _ < ρ / M * M := mul_lt_mul_of_pos_right hερ hM
      _ = ρ := div_mul_cancel₀ ρ hM.ne'
  have hclose : ∀ t : I,
      ‖G (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)) -
        ε • ellipse (A u) (A v) t‖ < ‖ε • ellipse (A u) (A v) t‖ := by
    intro t
    have hy := (hball (y := ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v))
      (by rw [dist_zero_right]; exact hsmall t)).1
    rw [hp, sub_zero, map_smul, map_ellipse] at hy
    rw [norm_smul ε (ellipse _ _ t), Real.norm_eq_abs, abs_of_pos hε]
    refine lt_of_le_of_lt hy ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc m / (2 * M) * (ε * _) ≤ m / (2 * M) * (ε * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwM t) hε.le) hη.le
      _ = ε * (m / 2) := by field_simp
      _ < ε * m := mul_lt_mul_of_pos_left (by linarith) hε
      _ ≤ ε * ‖ellipse (A u) (A v) t‖ := mul_le_mul_of_nonneg_left (hmle t) hε.le
  have hne : ∀ t : I, ε • ellipse (A u) (A v) t ≠ 0 := fun t =>
    smul_ne_zero hε.ne' (ellipse_ne_zero hD t)
  have h0 : ∀ t : I,
      G (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)) ≠ 0 := by
    intro t h
    have := hclose t
    rw [h, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  have hc' : Continuous fun t : I =>
      G (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hG' := (hball (y := ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v))
      (by rw [dist_zero_right]; exact hsmall t)).2
    exact ContinuousAt.comp (g := G) hG' (by fun_prop : Continuous fun t : I =>
      p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)).continuousAt
  refine ⟨h0, hc', ?_⟩
  let ℓ' : C(I, ℂ) := ⟨fun t => ε • ellipse (A u) (A v) t, by fun_prop⟩
  have hc'' : ℓ' 0 = ℓ' 1 := by
    change ε • ellipse (A u) (A v) 0 = ε • ellipse (A u) (A v) 1
    rw [ellipse_closed]
  rw [windL_eq_of_norm_sub_lt _ ℓ' _ _ hne hc'' hclose,
    windL_smul (ellipse (A u) (A v)) ℓ' (ellipse_ne_zero hD) (ellipse_closed _ _) hne hc'' hε
      fun t => rfl, windL_ellipse hD]

/-- THE TOOL FOR A COMPOSITE: the same as `windL_small_circle` for `G ∘ h`, where `h` has
derivative `B` at `p` and `G` has derivative `A` at the zero `h p`; the determinant is that of
`A (B u), A (B v)`. -/
theorem windL_small_circle_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → ℂ} {h : V → V} {A : V →L[ℝ] ℂ} {B : V →L[ℝ] V} {p u v : V}
    (hh : HasFDerivAt h B p) (hG : HasFDerivAt G A (h p)) (hp : G (h p) = 0)
    (hcont : ∀ᶠ x in 𝓝 p, ContinuousAt (G ∘ h) x)
    (hD : (A (B u)).re * (A (B v)).im - (A (B u)).im * (A (B v)).re ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (h0 : ∀ t : I,
          (G ∘ h) (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v)) ≠ 0)
        (hc' : Continuous fun t : I =>
          (G ∘ h) (p + ε • (Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • v))),
        windL ⟨_, hc'⟩ h0 (by simp) =
          if 0 < (A (B u)).re * (A (B v)).im - (A (B u)).im * (A (B v)).re then 1 else -1 :=
  windL_small_circle (A := A.comp B) (HasFDerivAt.comp p hG hh) hp hcont hD

end Tool

end SmallCircle
