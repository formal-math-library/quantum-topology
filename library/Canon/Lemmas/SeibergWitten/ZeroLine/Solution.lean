/-
Solutions of the Seiberg-Witten equations near a line of zeros, in dimension four.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection
import Canon.Lemmas.SeibergWitten.ZeroLine.Basic

/-!
# Solutions near a line of zeros in dimension four

On `ℂ × ℂ` consider the Seiberg-Witten equations for a connection `d + i A` and the two parts `α`,
`β` of the spinor, with a perturbation that has the component `c` along the first factor and the
component `w` across it. If `w` is a multiple of `z̄`, there are solutions for which `α` is
holomorphic, `β` is antiholomorphic and `ᾱ β = w`; those which do not depend on the first factor are
the solutions of `ZeroLine.Basic`. For any other solution we measure how far it is from this.

## Main definitions

* `SeibergWitten.ZeroLine.dbarAlong`, `SeibergWitten.ZeroLine.delAlong`: the two parts of the
  covariant derivative.
* `SeibergWitten.ZeroLine.IsSolutionOn`: the equations over an open set.
* `SeibergWitten.ZeroLine.mixedDensity`: how far a solution is from a holomorphic one.
* `SeibergWitten.ZeroLine.IsAlongZeros`: solutions on large balls, with one sheet of zeros.
-/

open Complex EmbeddedContact Metric
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The operator `D x + i D (i x)` for the connection `d + i A`. -/
def dbarAlong (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ) (x p : ℂ × ℂ) : ℂ :=
  covariantDeriv A η p x + I * covariantDeriv A η p (I • x)

/-- The operator `D x - i D (i x)` for the connection `d + i A`. -/
def delAlong (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ) (x p : ℂ × ℂ) : ℂ :=
  covariantDeriv A η p x - I * covariantDeriv A η p (I • x)

/-- The Seiberg-Witten equations on `U` for the connection `d + i A` and the parts `α` and `β` of
the spinor, where the perturbation has the component `c` along the first factor and the component
`w` across it. -/
structure IsSolutionOn (κ : ℝ) (c : ℂ × ℂ → ℝ) (w : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ))
    (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : ℂ × ℂ → ℂ) : Prop where
  contDiffOn_form : ContDiffOn ℝ ∞ A U
  contDiffOn_first : ContDiffOn ℝ ∞ α U
  contDiffOn_second : ContDiffOn ℝ ∞ β U
  dbarAlong_fst (p : ℂ × ℂ) (hp : p ∈ U) : dbarAlong A α (1, 0) p = delAlong A β (0, 1) p
  dbarAlong_snd (p : ℂ × ℂ) (hp : p ∈ U) : dbarAlong A α (0, 1) p = -delAlong A β (1, 0) p
  curvature_eq (p : ℂ × ℂ) (hp : p ∈ U) :
    (connectionCurvature A p (1, 0) (0, 1) - connectionCurvature A p (I, 0) (0, I) : ℂ) +
      I * (connectionCurvature A p (1, 0) (0, I) + connectionCurvature A p (I, 0) (0, 1)) =
        2 * κ * I * (conj (α p) * β p - w p)
  trace_eq (p : ℂ × ℂ) (hp : p ∈ U) :
    connectionCurvature A p (1, 0) (I, 0) + connectionCurvature A p (0, 1) (0, I) =
      κ * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c p)

/-- The square of what keeps `α` from being holomorphic, `β` from being antiholomorphic and `ᾱ β`
from being `w`. -/
def mixedDensity (κ : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : ℂ × ℂ → ℂ)
    (p : ℂ × ℂ) : ℝ :=
  ‖delAlong A β (1, 0) p‖ ^ 2 + ‖delAlong A β (0, 1) p‖ ^ 2 +
    2 * κ * ‖conj (α p) * β p - w p‖ ^ 2

/-- On the ball of radius `R` the pair of `α` and `β` solves the equations for a perturbation that
is `c` along the first factor and `m z̄` across it, up to `δ`. Away from `ℂ × {0}` it is near the
pairs with `|α|² - |β|² = c` and `ᾱ β = m z̄`, and `α` winds once round `ℂ × {0}`. -/
structure IsAlongZeros (κ c : ℝ) (m : ℂ) (K δ R : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
    (α β : ℂ × ℂ → ℂ) : Prop where
  contDiffOn_field : ContDiffOn ℝ ∞ w (ball 0 R)
  norm_sub_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : ‖w p - m * conj p.2‖ ≤ δ
  norm_fderiv_sub_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
    ‖fderiv ℝ w p x - m * conj x.2‖ ≤ δ * ‖x‖
  exists_isSolutionOn : ∃ c' : ℂ × ℂ → ℝ, IsSolutionOn κ c' w (ball 0 R) A α β ∧
    ∀ p ∈ ball 0 R, |c' p - c| ≤ δ
  norm_sq_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ K * (1 + ‖p.2‖)
  norm_covariantDeriv_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x : ℂ × ℂ) :
    ‖covariantDeriv A α p x‖ ≤ K * (1 + ‖p.2‖) * ‖x‖ ∧
      ‖covariantDeriv A β p x‖ ≤ K * (1 + ‖p.2‖) * ‖x‖
  abs_curvature_le (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (x y : ℂ × ℂ) :
    |connectionCurvature A p x y| ≤ K * (1 + ‖p.2‖) * ‖x‖ * ‖y‖
  le_norm_sq (p : ℂ × ℂ) (hp : p ∈ ball 0 R) (hK : K ≤ ‖p.2‖) :
    ‖conj (α p) * β p - m * conj p.2‖ ≤ ‖m‖ * ‖p.2‖ / 4 ∧ ‖m‖ * ‖p.2‖ / 4 ≤ ‖α p‖ ^ 2
  exists_phase : ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 R | K < ‖p.2‖} ∧
    ∀ p ∈ ball 0 R, K < ‖p.2‖ → α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p)

end SeibergWitten.ZeroLine
