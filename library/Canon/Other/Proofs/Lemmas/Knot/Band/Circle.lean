import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Twisted bands on round circles in space

The unit circle at a given height in `ℂ × ℝ`, with a vector field making a given number of half
turns along it. An odd number makes a Möbius band.
-/

noncomputable section

namespace Canon.BandCircle

open scoped Manifold ContDiff
open Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A point and a vector at it, depending on a parameter. -/
def pair {α : Type*} (c v : α → V) : α → TangentBundle 𝓘(ℝ, V) V := fun t => ⟨c t, v t⟩

lemma contMDiff_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c v : W → V}
    (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V).tangent ∞ (pair c v) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, V)) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hc.prodMk hv) : ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, V × V) ∞ _)

/-- The round circle at a height. -/
def core (h t : ℝ) : ℂ × ℝ := (Complex.exp ((2 * π * t : ℝ) * Complex.I), h)

lemma hasDerivAt_core (h t : ℝ) : HasDerivAt (core h)
    (Complex.exp ((2 * π * t : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I), 0) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((h1.ofReal_comp.mul_const Complex.I).cexp).prodMk (hasDerivAt_const t h)

lemma contDiff_core : ContDiff ℝ ∞ fun ut : ℝ × ℝ => core ut.1 ut.2 := by
  refine ((Complex.contDiff_exp (𝕜 := ℝ)).comp ?_).prodMk contDiff_fst
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const

lemma core_eq {h s t : ℝ} (he : core h s = core h t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst he)
  refine ⟨-n, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  push_cast
  have hp : (2 * π) ≠ 0 := by positivity
  apply mul_left_cancel₀ hp
  linarith

/-- The vector making the given number of half turns along the circle, starting from the axis. -/
def halfTurns (m : ℤ) (t : ℝ) : ℂ × ℝ :=
  ((Real.sin (m * π * t) : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I), Real.cos (m * π * t))

lemma contDiff_halfTurns (m : ℤ) : ContDiff ℝ ∞ (halfTurns m) := by
  refine ContDiff.prodMk (ContDiff.mul ?_ ?_) (by fun_prop)
  · exact Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)

lemma halfTurns_add_one (m : ℤ) (t : ℝ) :
    halfTurns m (t + 1) = (-1 : ℝ) ^ m • halfTurns m t := by
  have he : Complex.exp ((2 * π * (t + 1) : ℝ) * Complex.I) =
      Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
    rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [halfTurns, halfTurns, he, show (m : ℝ) * π * (t + 1) = m * π * t + m * π by ring,
    Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  simp only [Prod.smul_mk, smul_eq_mul, Complex.real_smul]
  push_cast
  ring_nf

lemma core_add_one (h t : ℝ) : core h (t + 1) = core h t := by
  simp only [core]
  rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

lemma linearIndependent_core_halfTurns (h : ℝ) (m : ℤ) (t : ℝ) :
    LinearIndependent ℝ (M := ℂ × ℝ) ![curveVelocity 𝓘(ℝ, ℂ × ℝ) (core h) t, halfTurns m t] := by
  have hv : (curveVelocity 𝓘(ℝ, ℂ × ℝ) (core h) t : ℂ × ℝ) = deriv (core h) t := by
    rw [curveVelocity, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := core h) (x := t)
  rw [hv, (hasDerivAt_core h t).deriv, LinearIndependent.pair_iff]
  intro a b hab
  simp only [halfTurns, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_eq_mul, mul_zero,
    zero_add, Complex.real_smul] at hab
  obtain ⟨h1, h2⟩ := hab
  have h1' : (a : ℂ) * ((2 * π : ℝ) * Complex.I) + (b : ℂ) * (Real.sin (m * π * t) : ℂ) = 0 :=
    (mul_eq_zero.1 (show Complex.exp ((2 * π * t : ℝ) * Complex.I) *
      ((a : ℂ) * ((2 * π : ℝ) * Complex.I) + (b : ℂ) * (Real.sin (m * π * t) : ℂ)) = 0 by
        linear_combination h1)).resolve_left (Complex.exp_ne_zero _)
  have hi := congrArg Complex.im h1'
  have hr := congrArg Complex.re h1'
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, add_zero, zero_add, sub_zero, sub_self, Complex.zero_im, Complex.zero_re] at hi hr
  refine ⟨(mul_eq_zero.1 hi).resolve_right two_pi_pos.ne', ?_⟩
  have := Real.sin_sq_add_cos_sq (m * π * t)
  linear_combination (-b) * this + Real.sin (m * π * t) * hr + Real.cos (m * π * t) * h2

end Canon.BandCircle

end
