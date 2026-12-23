/-
Generic paths between Morse functions on a compact manifold.
-/
import Canon.Manifold.Morse
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Generic paths between Morse functions

A path between two Morse functions `f₀`, `f₁` on a compact manifold `X` is a smooth family of
functions `f t`, `t ∈ [0, 1]`, from `f₀` to `f₁`.  It is generic when `f t` is a Morse function
with pairwise distinct critical values for all `t` in the open interval but finitely many, and at
each of these exceptional times exactly one of the two events of codimension one of Cerf
happens: a birth or death of a pair of critical points, or a crossing of two critical values.

## Main definitions

* `Manifold.AllCriticalPointsNondegenerate`: every critical point is non-degenerate.
* `Manifold.IsFunctionPath`: a smooth family of functions from `f₀` to `f₁`.
* `Manifold.IsBirthDeathTime`: the family has a birth–death point at the time `s`.
* `Manifold.IsCrossingTime`: two critical values of the family cross at the time `s`.
* `Manifold.IsGenericMorsePath`: a generic path between two Morse functions.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Every critical point of the function `g` on the manifold `X` is non-degenerate.  For a smooth
function this says that `g` is a Morse function. -/
def AllCriticalPointsNondegenerate [FiniteDimensional ℝ E] [IsManifold I 2 X] (g : X → ℝ) : Prop :=
  ∀ x : X, IsCriticalPoint I g x → IsNondegenerateCriticalPointB I g x

/-- The family of functions `f t` on `X` has a birth–death point at the time `s`: the function
`f s` has a critical point `x` at which the kernel of the Hessian is the line spanned by a vector
`v ≠ 0`, the third derivative of `f s` at `x` in the direction `v` is not zero, and the derivative
in `t` at `s` of the differential of `f t` at `x`, evaluated on `v`, is not zero; every other
critical point of `f s` is non-degenerate, and the critical points of `f s` have pairwise
distinct critical values.  The Hessian and the third derivative, the derivative at `0` of order
three of `r ↦ f s (x + r v)`, are read in the preferred chart at `x`. -/
def IsBirthDeathTime [FiniteDimensional ℝ E] [IsManifold I 2 X] (f : ℝ → X → ℝ) (s : ℝ) : Prop :=
  ∃ (x : X) (v : E), IsCriticalPoint I (f s) x ∧ v ≠ 0 ∧
    LinearMap.ker (chartHessianB I (f s) x : E →ₗ[ℝ] E →L[ℝ] ℝ) = Submodule.span ℝ {v} ∧
    iteratedDeriv 3
      (fun r : ℝ => f s ((extChartAt I x).symm (extChartAt I x x + r • v))) 0 ≠ 0 ∧
    deriv (fun t : ℝ => (mfderiv I 𝓘(ℝ, ℝ) (f t) x v : ℝ)) s ≠ 0 ∧
    (∀ y : X, IsCriticalPoint I (f s) y → y ≠ x → IsNondegenerateCriticalPointB I (f s) y) ∧
    InjOn (f s) {y | IsCriticalPoint I (f s) y}

/-- Two critical values of the family of functions `f t` on `X` cross at the time `s`: every
critical point of `f s` is non-degenerate; there are two distinct critical points `x` and `y` of
`f s` with the same critical value, and no other two distinct critical points of `f s` have the
same critical value; and there are curves `γ` and `δ` in `X`, smooth at `s`, through `x` and `y`
at the time `s`, such that `γ t` and `δ t` are critical points of `f t` for all `t` near `s` and
the derivative at `s` of the difference `f t (γ t) - f t (δ t)` of their critical values is not
zero. -/
def IsCrossingTime [FiniteDimensional ℝ E] [IsManifold I 2 X] (f : ℝ → X → ℝ) (s : ℝ) : Prop :=
  AllCriticalPointsNondegenerate I (f s) ∧
    ∃ x y : X, x ≠ y ∧ IsCriticalPoint I (f s) x ∧ IsCriticalPoint I (f s) y ∧ f s x = f s y ∧
      (∀ x' y' : X, IsCriticalPoint I (f s) x' → IsCriticalPoint I (f s) y' →
        f s x' = f s y' → x' = y' ∨ (x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      ∃ γ δ : ℝ → X, γ s = x ∧ δ s = y ∧
        ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ s ∧ ContMDiffAt 𝓘(ℝ, ℝ) I ∞ δ s ∧
        (∀ᶠ t in 𝓝 s, IsCriticalPoint I (f t) (γ t) ∧ IsCriticalPoint I (f t) (δ t)) ∧
        deriv (fun t : ℝ => f t (γ t) - f t (δ t)) s ≠ 0

/-- The family `f t`, `t ∈ [0, 1]`, is a path of functions from `f₀` to `f₁` on the manifold `X`:
the function `(x, t) ↦ f t x` is smooth on `X × [0, 1]`, and `f 0 = f₀`, `f 1 = f₁`. -/
def IsFunctionPath (f₀ f₁ : X → ℝ) (f : ℝ → X → ℝ) : Prop :=
  ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : X × ℝ => f p.2 p.1) (univ ×ˢ Icc (0 : ℝ) 1) ∧
    f 0 = f₀ ∧ f 1 = f₁

/-- The family `f t`, `t ∈ [0, 1]`, is a **generic path** from the Morse function `f₀` to the
Morse function `f₁` on the compact manifold without boundary `X`: all critical points of `f₀` and
of `f₁` are non-degenerate; the family is a path of functions from `f₀` to `f₁`; and there is a
finite set `T` of times in the open interval `(0, 1)` such that for every `t` of `(0, 1)` outside
`T` all critical points of `f t` are non-degenerate and have pairwise distinct critical values,
while at every time of `T` exactly one of the following holds: the family has a birth–death
point, or two of its critical values cross.

See more: schommer-pries-thesis-2d-extended-tqft p.39
See more: schommer-pries-thesis-2d-extended-tqft p.40
See more: schommer-pries-thesis-2d-extended-tqft p.39
Convention: the family is a function of all real `t`, of which only the times `0 ≤ t ≤ 1` are used; the Hessian, its kernel and the third derivative along `v` are read in the chart `extChartAt I x`; a derivative in `t` that does not exist counts as zero, so the condition fails there. -/
def IsGenericMorsePath [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]
    [BoundarylessManifold I X] (f₀ f₁ : X → ℝ) (f : ℝ → X → ℝ) : Prop :=
  AllCriticalPointsNondegenerate I f₀ ∧ AllCriticalPointsNondegenerate I f₁ ∧
    IsFunctionPath I f₀ f₁ f ∧
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 < t ∧ t < 1) ∧
      (∀ t : ℝ, 0 < t → t < 1 → t ∉ T →
        AllCriticalPointsNondegenerate I (f t) ∧ InjOn (f t) {x | IsCriticalPoint I (f t) x}) ∧
      ∀ t ∈ T, Xor (IsBirthDeathTime I f t) (IsCrossingTime I f t)

end Manifold
