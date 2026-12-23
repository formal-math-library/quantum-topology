/-
Holonomy of a connection with values in a topological algebra along a path of a manifold: the
solution of the equation of parallel transport, when there is exactly one.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Holonomy of an algebra-valued connection along a path

Let `A` be a topological algebra with a unit over the real numbers (a complex algebra is one as
well), and let `Ω` be a connection on a manifold `X` with values in `A`: a one-form on `X` whose
values lie in `A`.  For a smooth path `B : [a, b] → X`, the holonomy of `Ω` along `B` is the map
`h : [a, b] → A` with `h a = 1` whose derivative at each time `t` of `[a, b]` is the product
`Ω (Ḃ t) * h t`, where `Ḃ t` is the velocity of `B`.  It is defined only when exactly one map
has these two properties.

## Main definition

* `Manifold.IsHolonomy I Ω a b B h`: the map `h` is the holonomy of `Ω` along the smooth path `B`
  on `[a, b]`.
-/

open scoped Manifold ContDiff

open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [ContinuousSMul ℝ A]

/-- The map `h` is the holonomy along the path `B : [a, b] → X` of the connection `Ω` on the
manifold `X` with values in the topological algebra `A`.  Here `a < b` and the path is smooth on
`[a, b]`.  The map `h` has the value `1` at `a`, and at every time `t` of `[a, b]` it has, within
`[a, b]`, the derivative `Ω (Ḃ t) * h t`, where the velocity `Ḃ t` is the derivative of `B`
within `[a, b]` at `t` in the direction `1`.  Moreover every map with these two properties agrees
with `h` on `[a, b]`.  So no map is the holonomy when the equation has no solution on `[a, b]`,
or more than one.

See more: bar-natan-vassiliev-invariants p.21
See more: bar-natan-vassiliev-invariants p.21
Convention: the path and `h` are maps on the real line of which only the restrictions to `[a, b]` matter, with one-sided derivatives at `a` and `b`; the one-form `Ω` is a field of continuous real-linear maps from the tangent spaces of `X` to `A`, of which no smoothness is asked, and an algebra over the complex numbers is taken with its real scalars. -/
def IsHolonomy [IsManifold I ∞ X] [IsTopologicalRing A] (Ω : (x : X) → TangentSpace I x →L[ℝ] A)
    (a b : ℝ) (B : ℝ → X) (h : ℝ → A) : Prop :=
  a < b ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ B (Icc a b) ∧ h a = 1 ∧
    (∀ t ∈ Icc a b, HasDerivWithinAt h
      (Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) * h t) (Icc a b) t) ∧
    ∀ g : ℝ → A, g a = 1 →
      (∀ t ∈ Icc a b, HasDerivWithinAt g
        (Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) * g t) (Icc a b) t) →
      EqOn g h (Icc a b)

end Manifold
