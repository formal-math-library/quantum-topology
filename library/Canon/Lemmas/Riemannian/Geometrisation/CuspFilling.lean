/-
Warping functions that replace a cusp by a solid tube.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Replacing a cusp by a solid tube

In the tube `dr² + f(r)² dμ² + h(r)² dλ²` the scalar curvature is at least `-6` exactly when
`f''/f + h''/h + f'h'/(fh) ≤ 3`.  The functions `f` and `h` are defined through their logarithmic
derivatives, which pass from `coth`, `tanh` (the tube around a geodesic of hyperbolic space) to
`1`, `1` (a cusp) by a convex combination with a monotone step.  The quadratic form
`u² + v² + uv` is convex, so the bound on the scalar curvature survives; and `u + v ≥ 2`, so the
tube has less volume than the cusp with the same boundary torus.

* `Riemannian.exists_cusp_filling`: for every meridian length `a > 0` there are such functions,
  hyperbolic near the core, exponential from some `ρ` on, with `f ρ ≤ a`, of scalar curvature at
  least `-6` and of volume less than that of the cusp.
-/

open Filter Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Riemannian

/-- The quadratic form of the logarithmic derivatives on a convex combination of the tube and
the cusp: with a non-negative rate `s'` of the step it is at most `3`. -/
theorem cuspFilling_riccati_le {c t s s' : ℝ} (hct : c * t = 1) (h2 : 2 ≤ c + t) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hs' : 0 ≤ s') :
    (s' * (1 - c) + (1 - s) * (1 - c ^ 2)) + (s' * (1 - t) + (1 - s) * (1 - t ^ 2))
      + (c + s * (1 - c)) ^ 2 + (t + s * (1 - t)) ^ 2 + (c + s * (1 - c)) * (t + s * (1 - t))
      ≤ 3 := by
  nlinarith [mul_nonneg hs' (sub_nonneg.2 h2),
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (sq_nonneg (c - 1)),
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (sq_nonneg (t - 1)),
    mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (sq_nonneg (c + t - 2))]

/-- A function times the exponential of a primitive. -/
theorem hasDerivAt_mul_exp_integral {g ψ : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (hψ : Continuous ψ) :
    HasDerivAt (fun r => g r * Real.exp (∫ t in (0 : ℝ)..r, ψ t))
      ((g' + g x * ψ x) * Real.exp (∫ t in (0 : ℝ)..x, ψ t)) x := by
  have h := hg.mul (((hψ.integral_hasStrictDerivAt 0 x).hasDerivAt).exp)
  refine h.congr_deriv ?_
  ring

/-- A primitive of a smooth function is smooth. -/
theorem contDiff_exp_integral {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun r => Real.exp (∫ t in (0 : ℝ)..r, ψ t)) := by
  refine Real.contDiff_exp.comp (contDiff_infty_iff_deriv.2 ⟨fun x =>
    (hψ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt, ?_⟩)
  rwa [show deriv (fun r => ∫ t in (0 : ℝ)..r, ψ t) = ψ from
    funext fun x => hψ.continuous.deriv_integral ψ 0 x]

/-- **A cusp can be replaced by a tube of scalar curvature at least `-6` and less volume.** For
every `a > 0` there are `0 < r₀ < ρ` and smooth `f`, `h`, positive for `r > 0`, equal to `sinh`,
`cosh` up to `r₀` and exponential from `ρ` on, with `f ρ ≤ a`, with
`f''/f + h''/h + f'h'/(fh) ≤ 3`, and with `∫₀ᴿ f h < f(R) h(R) / 2` for `R ≥ ρ`. -/
theorem exists_cusp_filling {a : ℝ} (ha : 0 < a) :
    ∃ (r₀ ρ : ℝ) (f h : ℝ → ℝ), 0 < r₀ ∧ r₀ < ρ ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧
      (∀ r, r ≤ r₀ → f r = Real.sinh r ∧ h r = Real.cosh r) ∧
      (∀ r, ρ ≤ r → f r = f ρ * Real.exp (r - ρ) ∧ h r = h ρ * Real.exp (r - ρ)) ∧
      f ρ ≤ a ∧ (∀ r, 0 < r → 0 < f r) ∧ (∀ r, 0 < h r) ∧
      (∀ r, 0 < r → deriv (deriv f) r / f r + deriv (deriv h) r / h r +
        deriv f r * deriv h r / (f r * h r) ≤ 3) ∧
      ∀ R, ρ ≤ R → (∫ r in (0 : ℝ)..R, f r * h r) < f R * h R / 2 := by
  set ρ := Real.arsinh a with hρdef
  have hρ : 0 < ρ := Real.arsinh_pos_iff.2 ha
  set r₀ := ρ / 2 with hr₀def
  have hr₀ : 0 < r₀ := half_pos hρ
  set s : ℝ → ℝ := fun t => Real.smoothTransition ((t - r₀) / (ρ - r₀)) with hsdef
  have hsc : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hs0 : ∀ t, 0 ≤ s t := fun t => Real.smoothTransition.nonneg _
  have hs1 : ∀ t, s t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hden : 0 < ρ - r₀ := by linarith
  have hsle : ∀ t, t ≤ r₀ → s t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hden.le)
  have hsge : ∀ t, ρ ≤ t → s t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div hden).2 (by linarith))
  have hs' : ∀ t, 0 ≤ deriv s t := fun t => Monotone.deriv_nonneg fun x y hxy =>
    Real.smoothTransition.monotone (by gcongr)
  set ψ : ℝ → ℝ := fun t => s t * (1 - Real.cosh t / Real.sinh t) with hψdef
  set φ : ℝ → ℝ := fun t => s t * (1 - Real.sinh t / Real.cosh t) with hφdef
  have hψc : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt t 0 with ht | ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show t < r₀ by linarith)] with z hz
      simp [hψdef, hsle z (le_of_lt hz)]
    · exact hsc.contDiffAt.mul (contDiffAt_const.sub
        (Real.contDiff_cosh.contDiffAt.div Real.contDiff_sinh.contDiffAt
          (Real.sinh_pos_iff.2 ht).ne'))
  have hφc : ContDiff ℝ ∞ φ := hsc.mul (contDiff_const.sub
    (Real.contDiff_sinh.div Real.contDiff_cosh fun t => (Real.cosh_pos t).ne'))
  set f : ℝ → ℝ := fun r => Real.sinh r * Real.exp (∫ t in (0 : ℝ)..r, ψ t) with hfdef
  set h : ℝ → ℝ := fun r => Real.cosh r * Real.exp (∫ t in (0 : ℝ)..r, φ t) with hhdef
  have hfd : ∀ r, 0 < r →
      HasDerivAt f ((Real.cosh r / Real.sinh r + ψ r) * f r) r := fun r hr => by
    refine (hasDerivAt_mul_exp_integral (Real.hasDerivAt_sinh r) hψc.continuous).congr_deriv ?_
    simp only [hfdef]
    field_simp [(Real.sinh_pos_iff.2 hr).ne']
  have hhd : ∀ r, HasDerivAt h ((Real.sinh r / Real.cosh r + φ r) * h r) r := fun r => by
    refine (hasDerivAt_mul_exp_integral (Real.hasDerivAt_cosh r) hφc.continuous).congr_deriv ?_
    simp only [hhdef]
    field_simp [(Real.cosh_pos r).ne']
  have hfpos : ∀ r, 0 < r → 0 < f r := fun r hr =>
    mul_pos (Real.sinh_pos_iff.2 hr) (Real.exp_pos _)
  have hhpos : ∀ r, 0 < h r := fun r => mul_pos (Real.cosh_pos r) (Real.exp_pos _)
  have hct : ∀ r, 0 < r → Real.cosh r / Real.sinh r * (Real.sinh r / Real.cosh r) = 1 :=
    fun r hr => by
      field_simp [(Real.sinh_pos_iff.2 hr).ne', (Real.cosh_pos r).ne']
  have htwo : ∀ r, 0 < r → 2 ≤ Real.cosh r / Real.sinh r + Real.sinh r / Real.cosh r :=
    fun r hr => by
      have hs := Real.sinh_pos_iff.2 hr
      have hc := Real.cosh_pos r
      rw [div_add_div _ _ hs.ne' hc.ne', le_div_iff₀ (mul_pos hs hc)]
      nlinarith [sq_nonneg (Real.cosh r - Real.sinh r)]
  -- beyond `ρ` both logarithmic derivatives are `1`
  have hexp : ∀ (F : ℝ → ℝ), (∀ r, ρ ≤ r → HasDerivAt F (F r) r) →
      ∀ r, ρ ≤ r → F r = F ρ * Real.exp (r - ρ) := fun F hF r hr => by
    have hc : ∀ x ∈ Ici ρ, HasDerivAt (fun x => F x * Real.exp (ρ - x)) 0 x := fun x hx => by
      refine ((hF x hx).mul ((hasDerivAt_id x).const_sub ρ).exp).congr_deriv ?_
      simp
    have h0 := constant_of_has_deriv_right_zero (a := ρ) (b := r)
      (fun x hx => (hc x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hc x hx.1).hasDerivWithinAt) r (right_mem_Icc.2 hr)
    simp only [sub_self, Real.exp_zero, mul_one] at h0
    rw [← h0, mul_assoc, ← Real.exp_add]
    simp
  -- the excess of the cusp volume over the volume of the tube
  set G : ℝ → ℝ := fun R => f R * h R / 2 - ∫ r in (0 : ℝ)..R, f r * h r with hGdef
  have hfh : Continuous fun r => f r * h r :=
    (((Real.contDiff_sinh.mul (contDiff_exp_integral hψc)).continuous)).mul
      ((Real.contDiff_cosh.mul (contDiff_exp_integral hφc)).continuous)
  have hGc : Continuous G :=
    (hfh.div_const 2).sub (intervalIntegral.continuous_primitive
      (fun x y => hfh.intervalIntegrable x y) 0)
  have hGd : ∀ r, 0 < r → HasDerivAt G
      ((Real.cosh r / Real.sinh r + ψ r + (Real.sinh r / Real.cosh r + φ r) - 2) / 2 *
        (f r * h r)) r := fun r hr => by
    refine ((((hfd r hr).mul (hhd r)).div_const 2).sub
      ((hfh.integral_hasStrictDerivAt 0 r).hasDerivAt)).congr_deriv ?_
    ring
  have hexcess : ∀ r, Real.cosh r / Real.sinh r + ψ r + (Real.sinh r / Real.cosh r + φ r) - 2 =
      (1 - s r) * (Real.cosh r / Real.sinh r + Real.sinh r / Real.cosh r - 2) := fun r => by
    simp only [hψdef, hφdef]
    ring
  have hGmono : MonotoneOn G (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hGc.continuousOn
      (fun r hr => (hGd r (by simpa using hr)).hasDerivWithinAt) fun r hr => by
        have hr : 0 < r := by simpa using hr
        rw [hexcess]
        exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 (hs1 r))
          (sub_nonneg.2 (htwo r hr))) zero_le_two) (mul_pos (hfpos r hr) (hhpos r)).le
  have hGstrict : StrictMonoOn G (Icc 0 r₀) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 r₀) hGc.continuousOn
      (fun r hr => (hGd r (by rw [interior_Icc] at hr; exact hr.1)).hasDerivWithinAt) fun r hr => by
        rw [interior_Icc] at hr
        rw [hexcess, hsle r hr.2.le, sub_zero, one_mul]
        refine mul_pos (div_pos (sub_pos.2 (lt_of_le_of_ne (htwo r hr.1) fun h2 => ?_)) two_pos)
          (mul_pos (hfpos r hr.1) (hhpos r))
        have hs := Real.sinh_pos_iff.2 hr.1
        have hc := Real.cosh_pos r
        have := Real.cosh_sq_sub_sinh_sq r
        field_simp at h2
        nlinarith [Real.sinh_lt_cosh r]
  refine ⟨r₀, ρ, f, h, hr₀, by linarith, Real.contDiff_sinh.mul (contDiff_exp_integral hψc),
    Real.contDiff_cosh.mul (contDiff_exp_integral hφc), fun r hr => ?_, fun r hr => ⟨?_, ?_⟩, ?_,
    hfpos, hhpos, fun r hr => ?_, fun R hR => ?_⟩
  · have h0 : ∀ χ : ℝ → ℝ, (∀ t, t ≤ r₀ → χ t = 0) → ∫ t in (0 : ℝ)..r, χ t = 0 :=
      fun χ hχ => by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht =>
          hχ t (ht.2.trans (max_le hr₀.le hr))]
        simp
    simp [hfdef, hhdef, h0 ψ fun t ht => by simp [hψdef, hsle t ht],
      h0 φ fun t ht => by simp [hφdef, hsle t ht]]
  · exact hexp f (fun x hx => (hfd x (hρ.trans_le hx)).congr_deriv
      (by simp [hψdef, hsge x hx])) r hr
  · exact hexp h (fun x hx => (hhd x).congr_deriv (by simp [hφdef, hsge x hx])) r hr
  · calc f ρ ≤ Real.sinh ρ * 1 := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 ?_)
            (Real.sinh_nonneg_iff.2 hρ.le)
          rw [intervalIntegral.integral_of_le hρ.le]
          exact setIntegral_nonpos measurableSet_Ioc fun t ht =>
            mul_nonpos_of_nonneg_of_nonpos (hs0 t) (sub_nonpos.2
              ((one_le_div (Real.sinh_pos_iff.2 ht.1)).2 (Real.sinh_lt_cosh t).le))
      _ = a := by rw [mul_one, hρdef, Real.sinh_arsinh]
  · have hu : ∀ F U : ℝ → ℝ, ∀ U' : ℝ, (∀ᶠ x in 𝓝 r, HasDerivAt F (U x * F x) x) →
        HasDerivAt U U' r → deriv (deriv F) r = (U' + U r ^ 2) * F r := fun F U U' hF hU => by
      have : deriv F =ᶠ[𝓝 r] fun x => U x * F x := hF.mono fun x hx => hx.deriv
      rw [this.deriv_eq]
      refine (((hU.mul hF.self_of_nhds)).congr_deriv ?_).deriv
      ring
    have hsd : HasDerivAt s (deriv s r) r := (hsc.differentiable (by simp) r).hasDerivAt
    have hcd := ((Real.hasDerivAt_cosh r).div (Real.hasDerivAt_sinh r) (Real.sinh_pos_iff.2 hr).ne')
    have htd := ((Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) (Real.cosh_pos r).ne')
    have hf2 := hu f (fun x => Real.cosh x / Real.sinh x + ψ x) _
      (eventually_of_mem (Ioi_mem_nhds hr) fun x hx => hfd x hx)
      (hcd.add (hsd.mul (hcd.const_sub 1)))
    have hh2 := hu h (fun x => Real.sinh x / Real.cosh x + φ x) _
      (Eventually.of_forall hhd) (htd.add (hsd.mul (htd.const_sub 1)))
    rw [hf2, hh2, (hfd r hr).deriv, (hhd r).deriv, mul_div_assoc, div_self (hfpos r hr).ne',
      mul_div_assoc, div_self (hhpos r).ne',
      mul_mul_mul_comm, mul_div_assoc,
      div_self (mul_pos (hfpos r hr) (hhpos r)).ne', mul_one, mul_one, mul_one]
    refine le_trans (le_of_eq ?_) (cuspFilling_riccati_le (hct r hr) (htwo r hr) (hs0 r) (hs1 r)
      (hs' r))
    have hs := (Real.sinh_pos_iff.2 hr).ne'
    have hc := (Real.cosh_pos r).ne'
    simp only [hψdef, hφdef]
    field_simp
    ring
  · have h1 : G 0 < G r₀ := hGstrict (left_mem_Icc.2 hr₀.le) (right_mem_Icc.2 hr₀.le) hr₀
    have h2 : G r₀ ≤ G R := hGmono (mem_Ici.2 hr₀.le)
      (mem_Ici.2 (by linarith : (0 : ℝ) ≤ R)) (by linarith)
    have h0 : G 0 = 0 := by simp [hGdef, hfdef]
    have : 0 < G R := by linarith
    simpa [hGdef, sub_pos] using this

end Riemannian

end
