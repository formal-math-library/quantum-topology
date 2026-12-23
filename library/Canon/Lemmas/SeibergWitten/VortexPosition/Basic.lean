/-
Local limits of solutions of the Seiberg-Witten equations near holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection

/-!
# The position of vortices

Near a holomorphic curve a solution of the Seiberg-Witten equations with a large perturbation `r` is
in lengths `1 / √r` a section of a line bundle on `ℂ × ℂ` that nearly obeys the vortex equations. We
describe such sections, and the property of the curvature that determines where the zeros are.

## Main definitions

* `SeibergWitten.VortexPosition.IsNearPullback`: sections near the pullback of a vortex on `ℂ`.
* `SeibergWitten.VortexPosition.HasSmallTorsion`: the part of type `(0, 2)` of the curvature is
  small as a distribution.
* `SeibergWitten.VortexPosition.HasVortexTrace`: the vortex equation for the trace of the curvature.
* `SeibergWitten.VortexPosition.zeroMoment`: the position of the zeros in a fibre.
* `SeibergWitten.VortexPosition.IsNearAxis`: sections with one sheet of zeros near `ℂ × {0}`.
-/

open Complex EmbeddedContact MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

/-- On the ball of radius `R` of `ℂ × ℂ` the section `w` of a line bundle with the connection
`d + i A` obeys the vortex equations up to `δ`: it is nearly holomorphic, and the curvature is
nearly of type `(1, 1)`, nearly negative and has nearly the trace `-κ (1 - |w|²)`. Away from
`ℂ × {0}` the section has length one. -/
structure IsNearPullback (κ K δ R : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w (ball 0 R)
  contDiffOn_form : ContDiffOn ℝ ∞ A (ball 0 R)
  norm_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : ‖w p‖ ≤ 1 + δ
  norm_covariantDeriv_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
    ‖covariantDeriv A w p x‖ ≤ K * ‖x‖
  norm_sub_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
    ‖covariantDeriv A w p (I • x) - I * covariantDeriv A w p x‖ ≤ δ * ‖x‖
  curvature_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
    connectionCurvature A p x (I • x) ≤ δ * ‖x‖ ^ 2
  abs_curvature_sub_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x y : ℂ × ℂ) :
    |connectionCurvature A p (I • x) (I • y) - connectionCurvature A p x y| ≤ δ * ‖x‖ * ‖y‖
  abs_trace_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : |connectionCurvature A p (1, 0) (I, 0) +
    connectionCurvature A p (0, 1) (0, I) + κ * (1 - ‖w p‖ ^ 2)| ≤ δ
  one_sub_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : 1 - ‖w p‖ ^ 2 ≤ K * Real.exp (-(‖p.2‖ / K)) + δ

/-- Away from the zeros of the section `w` the curvature of the connection `d + i A` is bounded, and
its part of type `(0, 2)` for `J` is bounded as a distribution, except near the zeros, where it is a
sum of derivatives of functions that are as small as `1 - |w|²`. -/
structure HasSmallTorsion (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K r : ℝ) (U : Set (ℂ × ℂ))
    (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop where
  le_one_sub (p : ℂ × ℂ) (hp : p ∈ U) : 0 ≤ 1 - ‖w p‖ ^ 2 + K / r
  le_exp (p : ℂ × ℂ) (s : ℝ) (hs : 0 ≤ s) (hp : closedBall p s ⊆ U)
    (hw : ∀ q ∈ closedBall p s, 3 / 4 ≤ ‖w q‖ ^ 2) :
    1 - ‖w p‖ ^ 2 ≤ K * (Real.exp (-(√r * s / K)) + 1 / r) ∧
      ∀ x y, |connectionCurvature A p x y| ≤ K * (r * Real.exp (-(√r * s / K)) + 1) * ‖x‖ * ‖y‖
  abs_integral_le (h : ℂ × ℂ → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hU : tsupport h ⊆ U) (x y : ℂ × ℂ) :
    |∫ p, h p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y)| ≤
      K * ‖x‖ * ‖y‖ * ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
        (1 - ‖w p‖ ^ 2 + K / r))

/-- Near each point `p` the trace of the curvature, in the basis given by `L p`, obeys the vortex
equation. -/
def HasVortexTrace (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K r : ℝ) (U : Set (ℂ × ℂ)) (w : ℂ × ℂ → ℂ)
    (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop :=
  ∀ p ∈ U, (∀ x, ‖x‖ ≤ K * ‖L p x‖ ∧ ‖L p x‖ ≤ K * ‖x‖) ∧ ∀ q ∈ U,
    |connectionCurvature A q (L p (1, 0)) (L p (I, 0)) +
      connectionCurvature A q (L p (0, 1)) (L p (0, I)) + r / 2 * (1 - ‖w q‖ ^ 2)| ≤
        K * (√r + r * ‖q - p‖)

/-- The first moment of the two-form of the zeros in the fibre over `ζ`. -/
def zeroMoment (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (ζ : ℂ) : ℂ :=
  ∫ z in ball 0 1, (windingForm w A (ζ, z) ![(0, 1), (0, I)] : ℂ) * z

/-- The structure `J` is standard on `ℂ × {0}` and has derivatives bounded by `K`. -/
structure IsAlongAxis (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ J (ball 0 2)
  isNearlyStandard : IsNearlyStandard J K (ball 0 2)
  apply_eq (ζ : ℂ) (hζ : ‖ζ‖ < 2) (x : ℂ × ℂ) : J (ζ, 0) x = I • x
  norm_iteratedFDeriv_le (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : ‖iteratedFDeriv ℝ 2 J p‖ ≤ K

/-- The zeros of the section `w` are one sheet within `δ` of `ℂ × {0}`. -/
structure IsNearAxis (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (K r δ : ℝ) (w : ℂ × ℂ → ℂ)
    (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) : Prop where
  isVortexSection : IsVortexSection J K r (ball 0 2) w A
  hasSmallTorsion : HasSmallTorsion J K r (ball 0 2) w A
  integral_le : ∫ p in ball 0 2, ‖windingForm w A p‖ ≤ K
  integral_eq : ∫ z in ball 0 1, windingForm w A (0, z) ![(0, 1), (0, I)] = 1
  norm_le (p : ℂ × ℂ) (hp : p ∈ ball 0 2) (hw : ‖w p‖ ^ 2 < 3 / 4) : ‖p.2‖ ≤ δ

end SeibergWitten.VortexPosition
