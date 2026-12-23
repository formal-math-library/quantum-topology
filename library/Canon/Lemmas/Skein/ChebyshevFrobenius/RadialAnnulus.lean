/-
The annulus between two radial graphs about a point of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The annulus between two radial graphs

A radial graph about a point `a` of the plane is a closed curve `ψ ↦ a + R ψ e^{iψ}` for a
function `R` of period `2π`.  Between two radial graphs, of radii `R₀` and `R₁`, lies the radial
annulus `(s, t) ↦ a + ((1 - t) R₀ (2π s) + t R₁ (2π s)) e^{2π i s}`, which joins them along the
rays from `a`.

## Main definitions

* `Skein.KCF.radialAnnulus`: the radial annulus about `a` between the graphs of `R₀` and `R₁`.

## Main results

* `Skein.KCF.contDiff_radialAnnulus`: the radial annulus between smooth radial graphs is smooth.
* `Skein.KCF.radialAnnulus_add_one`: it has period `1` in the first variable.
* `Skein.KCF.injective_fderiv_radialAnnulus`: it is an immersion where the radius is positive and
  the two radii differ.
* `Skein.KCF.radialAnnulus_eq_iff`: where the radii are positive and `R₀ < R₁`, it takes the same
  value at two points only if they have the same height and their first coordinates differ by an
  integer.
-/

open scoped ContDiff
open Set Complex

noncomputable section

namespace Skein.KCF

/-- The radial annulus about `a` between the graphs of `R₀` and `R₁`:
`(s, t) ↦ a + ((1 - t) R₀ (2π s) + t R₁ (2π s)) e^{2π i s}`. -/
def radialAnnulus (a : ℂ) (R₀ R₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  a + (((1 - p.2) * R₀ (2 * Real.pi * p.1) + p.2 * R₁ (2 * Real.pi * p.1) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I)

/-- The radius of the radial annulus is a smooth function. -/
private theorem contDiff_radius {R₀ R₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ R₀) (h₁ : ContDiff ℝ ∞ R₁) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - p.2) * R₀ (2 * Real.pi * p.1) + p.2 * R₁ (2 * Real.pi * p.1) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.1 := contDiff_const.mul contDiff_fst
  exact ((contDiff_const.sub contDiff_snd).mul (h₀.comp hθ)).add (contDiff_snd.mul (h₁.comp hθ))

/-- The radial annulus is smooth. -/
theorem contDiff_radialAnnulus (a : ℂ) {R₀ R₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ R₀)
    (h₁ : ContDiff ℝ ∞ R₁) : ContDiff ℝ ∞ (radialAnnulus a R₀ R₁) := by
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * Real.pi * p.1 := contDiff_const.mul contDiff_fst
  have hexp : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      Complex.exp (((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)
  exact contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_radius h₀ h₁)).mul hexp)

/-- The radial annulus has period `1` in the first variable. -/
theorem radialAnnulus_add_one (a : ℂ) {R₀ R₁ : ℝ → ℝ} (hp₀ : ∀ ψ, R₀ (ψ + 2 * Real.pi) = R₀ ψ)
    (hp₁ : ∀ ψ, R₁ (ψ + 2 * Real.pi) = R₁ ψ) (s t : ℝ) :
    radialAnnulus a R₀ R₁ (s + 1, t) = radialAnnulus a R₀ R₁ (s, t) := by
  have e : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
  have hexp : Complex.exp (((2 * Real.pi * s + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
    have e' : ((2 * Real.pi * s + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [e', Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [radialAnnulus]
  rw [e, hp₀, hp₁, hexp]

/-- The derivative of a map of the plane along a line through a point is the value of its
differential on the direction of the line. -/
private theorem hasDerivAt_comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {f' : ℝ × ℝ →L[ℝ] F} {p : ℝ × ℝ} (hf : HasFDerivAt f f' p) (w : ℝ × ℝ) :
    HasDerivAt (fun h : ℝ => f (p + h • w)) (f' w) 0 := by
  have hl : HasDerivAt (fun h : ℝ => p + h • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have hf' : HasFDerivAt f f' (p + (0 : ℝ) • w) := by simpa using hf
  exact hf'.comp_hasDerivAt 0 hl

/-- Where the radius `(1 - t) R₀ + t R₁` is positive and `R₀ ≠ R₁`, the radial annulus is an
immersion. -/
theorem injective_fderiv_radialAnnulus (a : ℂ) {R₀ R₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ R₀)
    (h₁ : ContDiff ℝ ∞ R₁) {s t : ℝ}
    (hpos : 0 < (1 - t) * R₀ (2 * Real.pi * s) + t * R₁ (2 * Real.pi * s))
    (hne : R₀ (2 * Real.pi * s) ≠ R₁ (2 * Real.pi * s)) :
    Function.Injective (fderiv ℝ (radialAnnulus a R₀ R₁) (s, t)) := by
  set p : ℝ × ℝ := (s, t) with hp
  set ρ : ℝ × ℝ → ℝ := fun q =>
    (1 - q.2) * R₀ (2 * Real.pi * q.1) + q.2 * R₁ (2 * Real.pi * q.1) with hρ
  set D := fderiv ℝ (radialAnnulus a R₀ R₁) p with hD
  set E : ℂ := Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) with hE
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ p) p :=
    ((contDiff_radius h₀ h₁).differentiable (by simp) p).hasFDerivAt
  have hFd : HasFDerivAt (radialAnnulus a R₀ R₁) D p :=
    ((contDiff_radialAnnulus a h₀ h₁).differentiable (by simp) p).hasFDerivAt
  -- the differential on a vector `w`, computed along the line through `p` in the direction `w`
  have key : ∀ w : ℝ × ℝ, D w = ((fderiv ℝ ρ p w : ℝ) : ℂ) * E +
      ((ρ p : ℝ) : ℂ) * (E * (((2 * Real.pi * w.1 : ℝ) : ℂ) * Complex.I)) := by
    intro w
    have h1 : HasDerivAt (fun h : ℝ => radialAnnulus a R₀ R₁ (p + h • w)) (D w) 0 :=
      hasDerivAt_comp_line hFd w
    have hρl : HasDerivAt (fun h : ℝ => ((ρ (p + h • w) : ℝ) : ℂ))
        ((fderiv ℝ ρ p w : ℝ) : ℂ) 0 := (hasDerivAt_comp_line hρd w).ofReal_comp
    have hθ : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.1)
        ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul _
    have hθl : HasDerivAt (fun h : ℝ => 2 * Real.pi * (p + h • w).1) (2 * Real.pi * w.1) 0 := by
      simpa using hasDerivAt_comp_line hθ w
    have hexp := (hθl.ofReal_comp.mul_const Complex.I).cexp
    have h2 := (hρl.mul hexp).const_add a
    have e : p + (0 : ℝ) • w = p := by simp
    simp only [e] at h2
    exact h1.unique h2
  -- the derivative of the radius in the second variable
  have hρt : fderiv ℝ ρ p (0, 1) = R₁ (2 * Real.pi * s) - R₀ (2 * Real.pi * s) := by
    have h1 := hasDerivAt_comp_line hρd ((0 : ℝ), (1 : ℝ))
    have e : (fun h : ℝ => ρ (p + h • ((0 : ℝ), (1 : ℝ)))) = fun h : ℝ =>
        (1 - (t + h)) * R₀ (2 * Real.pi * s) + (t + h) * R₁ (2 * Real.pi * s) := by
      funext h
      simp [hρ, hp]
    rw [e] at h1
    have h2 : HasDerivAt (fun h : ℝ =>
        (1 - (t + h)) * R₀ (2 * Real.pi * s) + (t + h) * R₁ (2 * Real.pi * s))
        (-1 * R₀ (2 * Real.pi * s) + 1 * R₁ (2 * Real.pi * s)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add t).const_sub 1).mul_const _).add
        (((hasDerivAt_id (0 : ℝ)).const_add t).mul_const _)
    rw [h1.unique h2]
    ring
  -- a vector killed by the differential is zero
  have hzero : ∀ w : ℝ × ℝ, D w = 0 → w = 0 := by
    intro w hw
    rw [key w] at hw
    have hE0 : E ≠ 0 := Complex.exp_ne_zero _
    have h1 : E * (((fderiv ℝ ρ p w : ℝ) : ℂ) +
        ((ρ p : ℝ) : ℂ) * (((2 * Real.pi * w.1 : ℝ) : ℂ) * Complex.I)) = 0 := by
      rw [← hw]
      ring
    have h2 := (mul_eq_zero.1 h1).resolve_left hE0
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.zero_re,
      Complex.zero_im] at hre him
    have hw1 : w.1 = 0 := by
      have hpi := Real.pi_pos
      have h3 : ρ p * (2 * Real.pi * w.1) = 0 := by linarith
      have hρp : ρ p ≠ 0 := hpos.ne'
      have h4 := (mul_eq_zero.1 h3).resolve_left hρp
      have h5 := (mul_eq_zero.1 h4).resolve_left (by positivity)
      exact h5
    have hρw : fderiv ℝ ρ p w = 0 := by linarith
    have hw' : w = w.2 • ((0 : ℝ), (1 : ℝ)) := by
      refine Prod.ext ?_ ?_
      · simp [hw1]
      · simp
    have hw2 : w.2 = 0 := by
      rw [hw', map_smul, hρt, smul_eq_mul] at hρw
      exact (mul_eq_zero.1 hρw).resolve_right (sub_ne_zero.2 (Ne.symm hne))
    exact Prod.ext hw1 hw2
  intro w₁ w₂ h12
  have h := hzero (w₁ - w₂) (by rw [map_sub, h12, sub_self])
  exact sub_eq_zero.1 h

/-- Where the radii are positive and `R₀ < R₁`, the radial annulus takes the same value at two
points only if they have the same height and their first coordinates differ by an integer. -/
theorem radialAnnulus_eq_iff (a : ℂ) {R₀ R₁ : ℝ → ℝ} (hp₀ : ∀ ψ, R₀ (ψ + 2 * Real.pi) = R₀ ψ)
    (hp₁ : ∀ ψ, R₁ (ψ + 2 * Real.pi) = R₁ ψ) (hlt : ∀ ψ, R₀ ψ < R₁ ψ) {s t s' t' : ℝ}
    (hpos : 0 < (1 - t) * R₀ (2 * Real.pi * s) + t * R₁ (2 * Real.pi * s))
    (hpos' : 0 < (1 - t') * R₀ (2 * Real.pi * s') + t' * R₁ (2 * Real.pi * s'))
    (h : radialAnnulus a R₀ R₁ (s, t) = radialAnnulus a R₀ R₁ (s', t')) :
    t = t' ∧ ∃ k : ℤ, s' = s + k := by
  have h1 : (((1 - t) * R₀ (2 * Real.pi * s) + t * R₁ (2 * Real.pi * s) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
      (((1 - t') * R₀ (2 * Real.pi * s') + t' * R₁ (2 * Real.pi * s') : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * s' : ℝ) : ℂ) * Complex.I) := add_left_cancel h
  -- the two radii agree
  have hn : (1 - t) * R₀ (2 * Real.pi * s) + t * R₁ (2 * Real.pi * s) =
      (1 - t') * R₀ (2 * Real.pi * s') + t' * R₁ (2 * Real.pi * s') := by
    have h2 := congrArg norm h1
    rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg hpos'.le] at h2
  -- so the two angles agree up to a multiple of `2π`
  have hexp : Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * s' : ℝ) : ℂ) * Complex.I) := by
    rw [← hn] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hs : s' = s + ((-k : ℤ) : ℝ) := by
    have h3 := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat] at h3
    have hpi := Real.pi_pos
    have h4 : 2 * Real.pi * (s - s' - k) = 0 := by linarith
    have h5 : s - s' - k = 0 := by
      rcases mul_eq_zero.1 h4 with h6 | h6
      · linarith
      · exact h6
    push_cast
    linarith
  have hang : 2 * Real.pi * s' = 2 * Real.pi * s + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hs]
    ring
  have e₀ : R₀ (2 * Real.pi * s') = R₀ (2 * Real.pi * s) := by
    rw [hang]
    exact (show Function.Periodic R₀ (2 * Real.pi) from hp₀).int_mul (-k) _
  have e₁ : R₁ (2 * Real.pi * s') = R₁ (2 * Real.pi * s) := by
    rw [hang]
    exact (show Function.Periodic R₁ (2 * Real.pi) from hp₁).int_mul (-k) _
  refine ⟨?_, -k, hs⟩
  rw [e₀, e₁] at hn
  have h7 : (t - t') * (R₁ (2 * Real.pi * s) - R₀ (2 * Real.pi * s)) = 0 := by linarith
  rcases mul_eq_zero.1 h7 with h8 | h8
  · linarith
  · linarith [hlt (2 * Real.pi * s)]

end Skein.KCF
