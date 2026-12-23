/-
Warping functions joining the tube metric of hyperbolic space around a geodesic to the cusp
metric.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Warping functions between a tube and a cusp

In cylindrical coordinates around a geodesic the hyperbolic metric is
`dr² + sinh² r dμ² + cosh² r dλ²`, and in horospherical coordinates it is
`dr² + e^{2r} (dμ² + dλ²)`. To fill a cusp by a solid torus with a metric of curvature close to
`-1` one joins the two by a warped metric `dr² + F(r)² dμ² + H(r)² dλ²` (Thurston's notes, 5.12
after Gromov; Bleiler–Hodgson). This file provides the two functions and the estimates.

* `Riemannian.tubeF ρ`, `Riemannian.tubeH ρ`: smooth functions equal to `sinh` and `cosh` up to
  `ρ` and both equal to `eʳ / 2` from `ρ + 1` on (`tubeF_of_le`, `tubeH_of_le`, `tubeF_of_ge`,
  `tubeH_of_ge`, `contDiff_tubeF`, `contDiff_tubeH`), positive for `r > 0` (`tubeF_pos`,
  `tubeH_pos`).
* `Riemannian.exists_forall_tube_pinched`: for every `ε > 0` the quantities `-F''/F`, `-H''/H`
  and `-F'H'/(FH)` are within `ε` of `-1` for all `r > 0`, as soon as `ρ` is large enough. These
  are the three numbers of which each sectional curvature of `dr² + (a F)² dμ² + (b H)² dλ²` is a
  convex combination, for all non-zero constants `a` and `b`.

The defects from the hyperbolic relations are explicit: with `φ` the step,
`F'' - F = (φ'' - 2φ') e⁻ʳ / 2`, `H'' - H = -(φ'' - 2φ') e⁻ʳ / 2` and
`F'H' - FH = -φ' (2 (1 - φ) + φ') e⁻²ʳ / 4`, while `F ≥ eʳ / 4` and `H ≥ eʳ / 2` on the window.
-/

open scoped ContDiff Topology

namespace Riemannian

section SmoothStep

/-- The smooth transition function of Mathlib is smooth, as a function of class `C^∞`. -/
theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

/-- The derivative of the smooth transition function is smooth. -/
theorem contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.mp contDiff_smoothTransition).2

/-- The second derivative of the smooth transition function is smooth. -/
theorem contDiff_deriv_deriv_smoothTransition :
    ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) :=
  (contDiff_infty_iff_deriv.mp contDiff_deriv_smoothTransition).2

/-- The smooth transition function has a derivative at every point. -/
theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((contDiff_smoothTransition.differentiable (by simp)) x).hasDerivAt

/-- The derivative of the smooth transition function has a derivative at every point. -/
theorem hasDerivAt_deriv_smoothTransition (x : ℝ) :
    HasDerivAt (deriv Real.smoothTransition) (deriv (deriv Real.smoothTransition) x) x :=
  ((contDiff_deriv_smoothTransition.differentiable (by simp)) x).hasDerivAt

/-- The derivative of the smooth transition function vanishes to the left of `0`, where the
function is constant. -/
theorem deriv_smoothTransition_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
  rw [h.deriv_eq]
  simp

/-- The derivative of the smooth transition function vanishes to the right of `1`, where the
function is constant. -/
theorem deriv_smoothTransition_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
  rw [h.deriv_eq]
  simp

/-- The second derivative of the smooth transition function vanishes to the left of `0`. -/
theorem deriv_deriv_smoothTransition_of_neg {x : ℝ} (hx : x < 0) :
    deriv (deriv Real.smoothTransition) x = 0 := by
  have h : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact deriv_smoothTransition_of_neg hz
  rw [h.deriv_eq]
  simp

/-- The second derivative of the smooth transition function vanishes to the right of `1`. -/
theorem deriv_deriv_smoothTransition_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv (deriv Real.smoothTransition) x = 0 := by
  have h : deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact deriv_smoothTransition_of_one_lt hz
  rw [h.deriv_eq]
  simp

/-- The first two derivatives of the smooth transition function are bounded on the line: they
are continuous and vanish outside `[0, 1]`. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C ∧
      |deriv (deriv Real.smoothTransition) x| ≤ C := by
  obtain ⟨C₁, h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    contDiff_deriv_smoothTransition.continuous.continuousOn
  obtain ⟨C₂, h₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    contDiff_deriv_deriv_smoothTransition.continuous.continuousOn
  refine ⟨max (max C₁ C₂) 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact ⟨(h₁ x hx).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (h₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [deriv_smoothTransition_of_neg hx, deriv_deriv_smoothTransition_of_neg hx]
      simp
    · rw [deriv_smoothTransition_of_one_lt hx, deriv_deriv_smoothTransition_of_one_lt hx]
      simp

end SmoothStep

section Tube

/-- The step of the interpolation: the smooth transition function moved to the window
`[ρ, ρ + 1]`. -/
noncomputable def tubeStep (ρ r : ℝ) : ℝ := Real.smoothTransition (r - ρ)

/-- The first derivative of the step. -/
noncomputable def tubeStep' (ρ r : ℝ) : ℝ := deriv Real.smoothTransition (r - ρ)

/-- The second derivative of the step. -/
noncomputable def tubeStep'' (ρ r : ℝ) : ℝ := deriv (deriv Real.smoothTransition) (r - ρ)

/-- The derivative of the step. -/
theorem hasDerivAt_tubeStep (ρ r : ℝ) : HasDerivAt (tubeStep ρ) (tubeStep' ρ r) r := by
  have h : HasDerivAt (fun x : ℝ => Real.smoothTransition (x - ρ))
      (deriv Real.smoothTransition (r - ρ)) r := by
    simpa [Function.comp_def] using
      (hasDerivAt_smoothTransition (r - ρ)).comp r ((hasDerivAt_id' r).sub_const ρ)
  exact h

/-- The derivative of the first derivative of the step. -/
theorem hasDerivAt_tubeStep' (ρ r : ℝ) : HasDerivAt (tubeStep' ρ) (tubeStep'' ρ r) r := by
  have h : HasDerivAt (fun x : ℝ => deriv Real.smoothTransition (x - ρ))
      (deriv (deriv Real.smoothTransition) (r - ρ)) r := by
    simpa [Function.comp_def] using
      (hasDerivAt_deriv_smoothTransition (r - ρ)).comp r ((hasDerivAt_id' r).sub_const ρ)
  exact h

/-- A smooth function equal to `1` on `(-∞, 0]` and to `0` on `[1, ∞)`. -/
noncomputable def tubeCutoff (s : ℝ) : ℝ := 1 - Real.smoothTransition s

/-- The warping function of the meridian direction: `sinh r` for `r ≤ ρ`, and `eʳ / 2` for
`r ≥ ρ + 1`. -/
noncomputable def tubeF (ρ r : ℝ) : ℝ :=
  (Real.exp r - tubeCutoff (r - ρ) * Real.exp (-r)) / 2

/-- The warping function of the core direction: `cosh r` for `r ≤ ρ`, and `eʳ / 2` for
`r ≥ ρ + 1`. -/
noncomputable def tubeH (ρ r : ℝ) : ℝ :=
  (Real.exp r + tubeCutoff (r - ρ) * Real.exp (-r)) / 2

/-- The first warping function is `sinh` plus the step times `e⁻ʳ / 2`. -/
theorem tubeF_eq (ρ r : ℝ) :
    tubeF ρ r = Real.sinh r + tubeStep ρ r * Real.exp (-r) / 2 := by
  rw [tubeF, tubeCutoff, tubeStep, Real.sinh_eq]
  ring

/-- The second warping function is `cosh` minus the step times `e⁻ʳ / 2`. -/
theorem tubeH_eq (ρ r : ℝ) :
    tubeH ρ r = Real.cosh r - tubeStep ρ r * Real.exp (-r) / 2 := by
  rw [tubeH, tubeCutoff, tubeStep, Real.cosh_eq]
  ring

/-- The derivative of `e⁻ʳ` is `-e⁻ʳ`. -/
theorem hasDerivAt_exp_neg (r : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-r)) r := by
  simpa [Function.comp_def] using (Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)

/-- The derivative of the first warping function: `F' = cosh r + (φ' - φ) e⁻ʳ / 2`, with `φ`
the step. -/
theorem hasDerivAt_tubeF (ρ r : ℝ) :
    HasDerivAt (tubeF ρ)
      (Real.cosh r + (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2) r := by
  have h : HasDerivAt (fun r : ℝ => Real.sinh r + tubeStep ρ r * Real.exp (-r) / 2)
      (Real.cosh r + (tubeStep' ρ r * Real.exp (-r) + tubeStep ρ r * -Real.exp (-r)) / 2) r :=
    (Real.hasDerivAt_sinh r).add
      (((hasDerivAt_tubeStep ρ r).mul (hasDerivAt_exp_neg r)).div_const 2)
  have e : Real.cosh r + (tubeStep' ρ r * Real.exp (-r) + tubeStep ρ r * -Real.exp (-r)) / 2 =
      Real.cosh r + (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2 := by ring
  rw [e] at h
  rw [funext (tubeF_eq ρ)]
  exact h

/-- The derivative of the second warping function: `H' = sinh r - (φ' - φ) e⁻ʳ / 2`, with `φ`
the step. -/
theorem hasDerivAt_tubeH (ρ r : ℝ) :
    HasDerivAt (tubeH ρ)
      (Real.sinh r - (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2) r := by
  have h : HasDerivAt (fun r : ℝ => Real.cosh r - tubeStep ρ r * Real.exp (-r) / 2)
      (Real.sinh r - (tubeStep' ρ r * Real.exp (-r) + tubeStep ρ r * -Real.exp (-r)) / 2) r :=
    (Real.hasDerivAt_cosh r).sub
      (((hasDerivAt_tubeStep ρ r).mul (hasDerivAt_exp_neg r)).div_const 2)
  have e : Real.sinh r - (tubeStep' ρ r * Real.exp (-r) + tubeStep ρ r * -Real.exp (-r)) / 2 =
      Real.sinh r - (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2 := by ring
  rw [e] at h
  rw [funext (tubeH_eq ρ)]
  exact h

/-- The derivative of the first warping function, as a function. -/
theorem deriv_tubeF (ρ : ℝ) :
    deriv (tubeF ρ) =
      fun r => Real.cosh r + (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2 :=
  funext fun r => (hasDerivAt_tubeF ρ r).deriv

/-- The derivative of the second warping function, as a function. -/
theorem deriv_tubeH (ρ : ℝ) :
    deriv (tubeH ρ) =
      fun r => Real.sinh r - (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2 :=
  funext fun r => (hasDerivAt_tubeH ρ r).deriv

/-- The second derivative of the first warping function:
`F'' = sinh r + (φ'' - 2φ' + φ) e⁻ʳ / 2`. -/
theorem deriv_deriv_tubeF (ρ r : ℝ) :
    deriv (deriv (tubeF ρ)) r =
      Real.sinh r + (tubeStep'' ρ r - 2 * tubeStep' ρ r + tubeStep ρ r) * Real.exp (-r) / 2 := by
  rw [deriv_tubeF]
  have h : HasDerivAt
      (fun r : ℝ => Real.cosh r + (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2)
      (Real.sinh r + ((tubeStep'' ρ r - tubeStep' ρ r) * Real.exp (-r)
        + (tubeStep' ρ r - tubeStep ρ r) * -Real.exp (-r)) / 2) r :=
    (Real.hasDerivAt_cosh r).add
      ((((hasDerivAt_tubeStep' ρ r).sub (hasDerivAt_tubeStep ρ r)).mul
        (hasDerivAt_exp_neg r)).div_const 2)
  rw [h.deriv]
  ring

/-- The second derivative of the second warping function:
`H'' = cosh r - (φ'' - 2φ' + φ) e⁻ʳ / 2`. -/
theorem deriv_deriv_tubeH (ρ r : ℝ) :
    deriv (deriv (tubeH ρ)) r =
      Real.cosh r - (tubeStep'' ρ r - 2 * tubeStep' ρ r + tubeStep ρ r) * Real.exp (-r) / 2 := by
  rw [deriv_tubeH]
  have h : HasDerivAt
      (fun r : ℝ => Real.sinh r - (tubeStep' ρ r - tubeStep ρ r) * Real.exp (-r) / 2)
      (Real.cosh r - ((tubeStep'' ρ r - tubeStep' ρ r) * Real.exp (-r)
        + (tubeStep' ρ r - tubeStep ρ r) * -Real.exp (-r)) / 2) r :=
    (Real.hasDerivAt_sinh r).sub
      ((((hasDerivAt_tubeStep' ρ r).sub (hasDerivAt_tubeStep ρ r)).mul
        (hasDerivAt_exp_neg r)).div_const 2)
  rw [h.deriv]
  ring

section Values

/-- The step vanishes up to `ρ`. -/
theorem tubeStep_of_le {ρ r : ℝ} (h : r ≤ ρ) : tubeStep ρ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)

/-- The step is `1` from `ρ + 1` on. -/
theorem tubeStep_of_ge {ρ r : ℝ} (h : ρ + 1 ≤ r) : tubeStep ρ r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is non-negative. -/
theorem tubeStep_nonneg (ρ r : ℝ) : 0 ≤ tubeStep ρ r :=
  Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem tubeStep_le_one (ρ r : ℝ) : tubeStep ρ r ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The derivative of the step vanishes before `ρ`. -/
theorem tubeStep'_of_lt {ρ r : ℝ} (h : r < ρ) : tubeStep' ρ r = 0 :=
  deriv_smoothTransition_of_neg (sub_neg.2 h)

/-- The second derivative of the step vanishes before `ρ`. -/
theorem tubeStep''_of_lt {ρ r : ℝ} (h : r < ρ) : tubeStep'' ρ r = 0 :=
  deriv_deriv_smoothTransition_of_neg (sub_neg.2 h)

/-- Up to `ρ` the first warping function is `sinh`. -/
theorem tubeF_of_le {ρ r : ℝ} (h : r ≤ ρ) : tubeF ρ r = Real.sinh r := by
  simp [tubeF_eq, tubeStep_of_le h]

/-- Up to `ρ` the second warping function is `cosh`. -/
theorem tubeH_of_le {ρ r : ℝ} (h : r ≤ ρ) : tubeH ρ r = Real.cosh r := by
  simp [tubeH_eq, tubeStep_of_le h]

/-- From `ρ + 1` on the first warping function is `eʳ / 2`. -/
theorem tubeF_of_ge {ρ r : ℝ} (h : ρ + 1 ≤ r) : tubeF ρ r = Real.exp r / 2 := by
  rw [tubeF_eq, tubeStep_of_ge h, Real.sinh_eq]
  ring

/-- From `ρ + 1` on the second warping function is `eʳ / 2`. -/
theorem tubeH_of_ge {ρ r : ℝ} (h : ρ + 1 ≤ r) : tubeH ρ r = Real.exp r / 2 := by
  rw [tubeH_eq, tubeStep_of_ge h, Real.cosh_eq]
  ring

/-- The first warping function is at least `sinh`. -/
theorem sinh_le_tubeF (ρ r : ℝ) : Real.sinh r ≤ tubeF ρ r := by
  have h : 0 ≤ tubeStep ρ r * Real.exp (-r) / 2 :=
    div_nonneg (mul_nonneg (tubeStep_nonneg ρ r) (Real.exp_pos _).le) (by norm_num)
  rw [tubeF_eq]
  linarith

/-- The first warping function is positive on the positive half line. -/
theorem tubeF_pos {ρ r : ℝ} (hr : 0 < r) : 0 < tubeF ρ r :=
  (Real.sinh_pos_iff.2 hr).trans_le (sinh_le_tubeF ρ r)

/-- The second warping function is at least `eʳ / 2`. -/
theorem exp_div_two_le_tubeH (ρ r : ℝ) : Real.exp r / 2 ≤ tubeH ρ r := by
  have h : tubeStep ρ r * Real.exp (-r) ≤ 1 * Real.exp (-r) :=
    mul_le_mul_of_nonneg_right (tubeStep_le_one ρ r) (Real.exp_pos _).le
  rw [tubeH_eq, Real.cosh_eq]
  linarith

/-- The second warping function is positive. -/
theorem tubeH_pos (ρ r : ℝ) : 0 < tubeH ρ r :=
  (half_pos (Real.exp_pos r)).trans_le (exp_div_two_le_tubeH ρ r)

/-- The product of `e⁻ʳ` and `eʳ` is `1`. -/
theorem exp_neg_mul_exp (r : ℝ) : Real.exp (-r) * Real.exp r = 1 := by
  rw [← Real.exp_add]
  simp

/-- For `r ≥ 1/2` the square of `eʳ` is at least `2`. -/
theorem two_le_exp_mul_exp {r : ℝ} (hr : 1 / 2 ≤ r) : 2 ≤ Real.exp r * Real.exp r := by
  rw [← Real.exp_add]
  have h1 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h2 : Real.exp 1 ≤ Real.exp (r + r) := Real.exp_le_exp.2 (by linarith)
  linarith

/-- For `r ≥ 1/2` the first warping function is at least `eʳ / 4`. -/
theorem exp_div_four_le_tubeF {ρ r : ℝ} (hr : 1 / 2 ≤ r) : Real.exp r / 4 ≤ tubeF ρ r := by
  have h1 := exp_neg_mul_exp r
  have h2 := two_le_exp_mul_exp hr
  have h3 : 0 ≤ Real.exp (-r) * (Real.exp r * Real.exp r - 2) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 h2)
  have h4 : Real.exp (-r) * (Real.exp r * Real.exp r - 2) = Real.exp r - 2 * Real.exp (-r) := by
    calc Real.exp (-r) * (Real.exp r * Real.exp r - 2)
        = Real.exp (-r) * Real.exp r * Real.exp r - 2 * Real.exp (-r) := by ring
      _ = Real.exp r - 2 * Real.exp (-r) := by rw [h1, one_mul]
  have h5 := sinh_le_tubeF ρ r
  rw [Real.sinh_eq] at h5
  linarith

/-- The step is smooth. -/
theorem contDiff_tubeStep (ρ : ℝ) : ContDiff ℝ ∞ (tubeStep ρ) :=
  contDiff_smoothTransition.comp (contDiff_id.sub contDiff_const)

/-- The first warping function is smooth. -/
theorem contDiff_tubeF (ρ : ℝ) : ContDiff ℝ ∞ (tubeF ρ) := by
  rw [funext (tubeF_eq ρ)]
  exact Real.contDiff_sinh.add (((contDiff_tubeStep ρ).mul
    (Real.contDiff_exp.comp contDiff_neg)).div_const 2)

/-- The second warping function is smooth. -/
theorem contDiff_tubeH (ρ : ℝ) : ContDiff ℝ ∞ (tubeH ρ) := by
  rw [funext (tubeH_eq ρ)]
  exact Real.contDiff_cosh.sub (((contDiff_tubeStep ρ).mul
    (Real.contDiff_exp.comp contDiff_neg)).div_const 2)

end Values

section Defects

/-- The defect of the first warping function from the relation `F'' = F` of `sinh`. -/
theorem deriv_deriv_tubeF_sub (ρ r : ℝ) :
    deriv (deriv (tubeF ρ)) r - tubeF ρ r =
      (tubeStep'' ρ r - 2 * tubeStep' ρ r) * Real.exp (-r) / 2 := by
  rw [deriv_deriv_tubeF, tubeF_eq]
  ring

/-- The defect of the second warping function from the relation `H'' = H` of `cosh`. -/
theorem deriv_deriv_tubeH_sub (ρ r : ℝ) :
    deriv (deriv (tubeH ρ)) r - tubeH ρ r =
      -((tubeStep'' ρ r - 2 * tubeStep' ρ r) * Real.exp (-r) / 2) := by
  rw [deriv_deriv_tubeH, tubeH_eq]
  ring

/-- The defect of the two warping functions from the relation `F' H' = F H` of `sinh` and
`cosh`. -/
theorem deriv_tubeF_mul_deriv_tubeH_sub (ρ r : ℝ) :
    deriv (tubeF ρ) r * deriv (tubeH ρ) r - tubeF ρ r * tubeH ρ r =
      -(tubeStep' ρ r * (2 * (1 - tubeStep ρ r) + tubeStep' ρ r)) * Real.exp (-r) ^ 2 / 4 := by
  simp only [deriv_tubeF, deriv_tubeH, tubeF_eq, tubeH_eq, Real.sinh_eq, Real.cosh_eq]
  ring

end Defects

section Pinching

/-- A quotient `-X / Y` lies within `ε` of `-1` as soon as `|X - Y| ≤ ε Y`. -/
theorem neg_div_mem_Icc {X Y ε : ℝ} (hY : 0 < Y) (h : |X - Y| ≤ ε * Y) :
    -X / Y ∈ Set.Icc (-1 - ε) (-1 + ε) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨(le_div_iff₀ hY).2 (by linarith), (div_le_iff₀ hY).2 (by linarith)⟩

/-- The first two derivatives of the step are bounded, uniformly in the window. -/
theorem exists_abs_tubeStep_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ r, |tubeStep' ρ r| ≤ C ∧ |tubeStep'' ρ r| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_smoothTransition_le
  exact ⟨C, hC, fun ρ r => h (r - ρ)⟩

/-- The three defects of the warping functions from the hyperbolic relations `F'' = F`,
`H'' = H`, `F' H' = F H` are small compared with `F`, `H` and `F H`, once the window starts
far enough. -/
theorem abs_defects_le {C ε ρ r : ℝ}
    (hb : ∀ ρ r, |tubeStep' ρ r| ≤ C ∧ |tubeStep'' ρ r| ≤ C) (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ)
    (hK : 6 * C + 2 * C * (2 + C) ≤ ε * Real.exp (2 * ρ)) (hr : 0 < r) :
    |deriv (deriv (tubeF ρ)) r - tubeF ρ r| ≤ ε * tubeF ρ r ∧
    |deriv (deriv (tubeH ρ)) r - tubeH ρ r| ≤ ε * tubeH ρ r ∧
    |deriv (tubeF ρ) r * deriv (tubeH ρ) r - tubeF ρ r * tubeH ρ r| ≤
      ε * (tubeF ρ r * tubeH ρ r) := by
  have hF := tubeF_pos (ρ := ρ) hr
  have hH := tubeH_pos ρ r
  rcases lt_or_ge r ρ with hlt | hge
  · rw [deriv_deriv_tubeF_sub, deriv_deriv_tubeH_sub, deriv_tubeF_mul_deriv_tubeH_sub,
      tubeStep'_of_lt hlt, tubeStep''_of_lt hlt]
    simp only [mul_zero, sub_zero, zero_mul, zero_div, neg_zero, abs_zero]
    exact ⟨mul_nonneg hε hF.le, mul_nonneg hε hH.le, mul_nonneg hε (mul_pos hF hH).le⟩
  · have hC : 0 ≤ C := (abs_nonneg _).trans (hb ρ r).1
    obtain ⟨hφ', hφ''⟩ := hb ρ r
    have hr2 : 1 / 2 ≤ r := hρ.trans hge
    set E := Real.exp r with hE
    set E' := Real.exp (-r) with hE'
    have hEpos : 0 < E := Real.exp_pos r
    have hE'pos : 0 < E' := Real.exp_pos (-r)
    have hEE' : E' * E = 1 := exp_neg_mul_exp r
    have hE'1 : E' ≤ 1 := by
      rw [hE']
      exact Real.exp_le_one_iff.2 (by linarith)
    have hEE : Real.exp (2 * ρ) ≤ E * E := by
      rw [hE, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hK' : 6 * C + 2 * C * (2 + C) ≤ ε * (E * E) :=
      hK.trans (mul_le_mul_of_nonneg_left hEE hε)
    have hCC : 0 ≤ 2 * C * (2 + C) := by positivity
    have hFE : E / 4 ≤ tubeF ρ r := exp_div_four_le_tubeF hr2
    have hHE : E / 2 ≤ tubeH ρ r := exp_div_two_le_tubeH ρ r
    have h1 : |tubeStep'' ρ r - 2 * tubeStep' ρ r| ≤ 3 * C := by
      have h := abs_sub (tubeStep'' ρ r) (2 * tubeStep' ρ r)
      rw [abs_mul, abs_two] at h
      linarith
    have h2 : |tubeStep'' ρ r - 2 * tubeStep' ρ r| * E' / 2 ≤ ε * (E / 4) := by
      have h3 : |tubeStep'' ρ r - 2 * tubeStep' ρ r| * E' ≤ 3 * C * E' :=
        mul_le_mul_of_nonneg_right h1 hE'pos.le
      have h4 : (6 * C + 2 * C * (2 + C)) * E' ≤ ε * (E * E) * E' :=
        mul_le_mul_of_nonneg_right hK' hE'pos.le
      have h5 : ε * (E * E) * E' = ε * E := by
        calc ε * (E * E) * E' = ε * E * (E' * E) := by ring
          _ = ε * E := by rw [hEE', mul_one]
      have h6 : 0 ≤ 2 * C * (2 + C) * E' := mul_nonneg hCC hE'pos.le
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · rw [deriv_deriv_tubeF_sub, abs_div, abs_mul, abs_of_pos hE'pos, abs_two]
      exact h2.trans (mul_le_mul_of_nonneg_left hFE hε)
    · rw [deriv_deriv_tubeH_sub, abs_neg, abs_div, abs_mul, abs_of_pos hE'pos, abs_two]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ hε)
      linarith
    · have hs0 := tubeStep_nonneg ρ r
      have hs1 := tubeStep_le_one ρ r
      have h7 : |tubeStep' ρ r * (2 * (1 - tubeStep ρ r) + tubeStep' ρ r)| ≤ C * (2 + C) := by
        rw [abs_mul]
        refine mul_le_mul hφ' ?_ (abs_nonneg _) hC
        have h := abs_add_le (2 * (1 - tubeStep ρ r)) (tubeStep' ρ r)
        rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - tubeStep ρ r))] at h
        linarith
      have h8 : E' ^ 2 ≤ 1 := pow_le_one₀ hE'pos.le hE'1
      have h9 : E / 4 * (E / 2) ≤ tubeF ρ r * tubeH ρ r :=
        mul_le_mul hFE hHE (by positivity) hF.le
      rw [deriv_tubeF_mul_deriv_tubeH_sub, abs_div, abs_mul, abs_neg,
        abs_of_nonneg (sq_nonneg E'), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc |tubeStep' ρ r * (2 * (1 - tubeStep ρ r) + tubeStep' ρ r)| * E' ^ 2 / 4
          ≤ C * (2 + C) * 1 / 4 := by gcongr
        _ ≤ ε * (E / 4 * (E / 2)) := by nlinarith
        _ ≤ ε * (tubeF ρ r * tubeH ρ r) := mul_le_mul_of_nonneg_left h9 hε

/-- For every `ε > 0`, if the window `[ρ, ρ + 1]` starts far enough, the three curvature
quantities `-F''/F`, `-H''/H` and `-F'H'/(FH)` of the warping functions lie within `ε` of `-1`
on the whole positive half line. -/
theorem exists_forall_tube_pinched {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ r, 0 < r →
      -deriv (deriv (tubeF ρ)) r / tubeF ρ r ∈ Set.Icc (-1 - ε) (-1 + ε) ∧
      -deriv (deriv (tubeH ρ)) r / tubeH ρ r ∈ Set.Icc (-1 - ε) (-1 + ε) ∧
      -(deriv (tubeF ρ) r * deriv (tubeH ρ) r) / (tubeF ρ r * tubeH ρ r) ∈
        Set.Icc (-1 - ε) (-1 + ε) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_tubeStep_le
  set K := 6 * C + 2 * C * (2 + C) with hKdef
  refine ⟨max (1 / 2) (Real.log (K / ε + 1) / 2),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun ρ hρ r hr => ?_⟩
  have hρ1 : 1 / 2 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ2 : Real.log (K / ε + 1) ≤ 2 * ρ := by
    have := (le_max_right _ _).trans hρ
    linarith
  have hK0 : 0 ≤ K := by positivity
  have hpos : 0 < K / ε + 1 := by positivity
  have hK : K ≤ ε * Real.exp (2 * ρ) := by
    have h1 : K / ε + 1 ≤ Real.exp (2 * ρ) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 hρ2
    have h2 : K / ε ≤ Real.exp (2 * ρ) := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at h2
  obtain ⟨h1, h2, h3⟩ := abs_defects_le hb hε.le hρ1 hK hr
  exact ⟨neg_div_mem_Icc (tubeF_pos hr) h1, neg_div_mem_Icc (tubeH_pos ρ r) h2,
    neg_div_mem_Icc (mul_pos (tubeF_pos hr) (tubeH_pos ρ r)) h3⟩

end Pinching

end Tube

end Riemannian
