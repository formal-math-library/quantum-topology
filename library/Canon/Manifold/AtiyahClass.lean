/-
Connections of type `(1, 0)` on the tangent bundle of a complex manifold and the (1,1)-part of
their curvature.
-/
import Canon.Manifold.Dolbeault
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The Dolbeault representatives of the Atiyah class of the tangent bundle

Let `X` be a complex manifold modelled on a complex normed space `E`.  A connection on the holomorphic
tangent bundle whose part of type `(0, 1)` is `∂̄` is given in every holomorphic chart by Christoffel symbols that
are complex linear in both arguments.  The part of type `(1, 1)` of its curvature is `∂̄` of the
Christoffel symbols, and its Dolbeault class is the Atiyah class of the tangent bundle.

## Main definitions

* `Manifold.christoffelInChart Γ x₀`: Christoffel symbols in the chart at `x₀`.
* `Manifold.IsConnectionOneZero Γ`: the symbols `Γ` are those of a smooth connection.
* `Manifold.atiyahForm Γ`: the (1,1)-part of the curvature, a form of type `(0, 1)`.
* `Manifold.CovariantTensor E r`: covariant tensors of rank `r` on `E`.
* `Manifold.IsSmoothTensorForm Φ` and `Manifold.tensorDolbeault Φ hΦ`: the smooth forms of type
  `(0, q)` with values in the tensor powers of the holomorphic cotangent bundle, and their `∂̄`.
-/

open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The complex multilinear forms in `r` vectors of `E`: the covariant tensors of rank `r` at a
point of a complex manifold, read in a chart.

See more: standard textbooks
Convention: covariant tensors are multilinear forms, the first slot first; rank `0` is the scalars. -/
abbrev CovariantTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℕ) : Type _ :=
  ContinuousMultilinearMap ℂ (fun _ : Fin r => E) ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- The Christoffel symbols in the chart at `x₀` of the connection whose symbols at each point `x`
in the preferred chart at `x` are `Γ x`.  With `f` the change of coordinates to the chart at `x`,
they are `(u, v) ↦ (f')⁻¹ (f'' (u, v) + Γ x (f' u) (f' v))`.  Outside the image of the chart the
value is not meaningful. -/
def christoffelInChart (Γ : X → E →L[ℂ] E →L[ℂ] E) (x₀ : X) : E → E →L[ℂ] E →L[ℂ] E := fun z =>
  let x := (extChartAt 𝓘(ℂ, E) x₀).symm z
  let T : E →L[ℂ] E := tangentCoordChange 𝓘(ℂ, E) x₀ x x
  (ContinuousLinearMap.compL ℂ E E E (tangentCoordChange 𝓘(ℂ, E) x x₀ x)).comp
    (fderiv ℂ (fderiv ℂ (extChartAt 𝓘(ℂ, E) x ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z +
      (((ContinuousLinearMap.compL ℂ E E E).flip T).comp ((Γ x).comp T)))

/-- A smooth connection on the holomorphic tangent bundle of a complex manifold whose part of type
`(0, 1)` is `∂̄`.  It is given by its Christoffel symbols `Γ x` at each point `x` in the preferred
chart at `x`, complex linear in the direction and in the vector: in that chart
`∇_u Y = dY (u) + Γ x (u, Y)`.  The condition is that the Christoffel symbols in every chart, which
these determine by the transformation law (`Manifold.christoffelInChart`), are smooth.

See more: kapranov-rozansky-witten-invariants p.4
Convention: the complex linearity of the symbols in the direction says that the part of type `(0, 1)` is `∂̄`; smooth means infinitely differentiable over the reals; no metric and no symmetry of the symbols is asked. -/
def IsConnectionOneZero (Γ : X → E →L[ℂ] E →L[ℂ] E) : Prop :=
  ∀ x₀ : X, ContDiffOn ℝ ∞ (christoffelInChart Γ x₀) (extChartAt 𝓘(ℝ, E) x₀).target

/-- The part of type `(1, 1)` of the curvature of the connection with Christoffel symbols `Γ`, as
a form of type `(0, 1)` with values in `T* ⊗ End T`: at `x`, in the chart at `x`, it sends `u` to
`(v, w) ↦ (∂̄_u Γ) (v) w`, where `∂̄_u = (∂_u + i ∂_{i u}) / 2`.  Its Dolbeault class is the
Atiyah class of the tangent bundle.

See more: kapranov-rozansky-witten-invariants p.4
Convention: the curvature 2-form `∂̄Γ` is read with the antiholomorphic direction first, `u`, so that no further sign enters; the value is meant for smooth connections. -/
def atiyahForm (Γ : X → E →L[ℂ] E →L[ℂ] E) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] (E →L[ℂ] E →L[ℂ] E) := fun x =>
  show E [⋀^Fin 1]→L[ℝ] (E →L[ℂ] E →L[ℂ] E) from
    antilinearPart (ContinuousAlternatingMap.ofSubsingleton ℝ E (E →L[ℂ] E →L[ℂ] E) (0 : Fin 1)
      (fderiv ℝ (christoffelInChart Γ x) (extChartAt 𝓘(ℂ, E) x x)))

/-- A form on `X` with values in covariant tensors of rank `r`, read in the chart at `x₀`: both
the arguments of the form and those of the tensor are read in that chart. -/
def tensorFormInChart {q r : ℕ} (x₀ : X)
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r) :
    E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r := fun z =>
  let x := (extChartAt 𝓘(ℂ, E) x₀).symm z
  let S : CovariantTensor E r →L[ℂ] CovariantTensor E r :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      fun _ : Fin r => (tangentCoordChange 𝓘(ℂ, E) x₀ x x : E →L[ℂ] E)
  (S.restrictScalars ℝ).compContinuousAlternatingMap (formInChartB 𝓘(ℝ, E) x₀ Φ z)

/-- A smooth form of type `(0, q)` with values in the `r`-th tensor power `(T*)^{⊗r}` of the
holomorphic cotangent bundle of `X`: at every point it is conjugate linear in each argument, and
read in every chart it is infinitely differentiable over the reals.

See more: kapranov-rozansky-witten-invariants p.8
Convention: the space `Ω^{0,q}(E)` for the bundle `E = (T*)^{⊗r}`; forms of type `(p, q)` with `p > 0` are not used. -/
def IsSmoothTensorForm {q r : ℕ}
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r) : Prop :=
  (∀ x, IsAntilinearForm (show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from Φ x)) ∧
    ∀ x₀ : X, ContDiffOn ℝ ∞ (tensorFormInChart x₀ Φ) (extChartAt 𝓘(ℝ, E) x₀).target

/-- The operator `∂̄` on the smooth forms of type `(0, q)` with values in the `r`-th tensor power
of the holomorphic cotangent bundle: at `x`, the component of type `(0, q + 1)` of the exterior
derivative of the components of the form in the chart at `x`.  It is defined on these forms only.
The changes of coordinates are holomorphic, so on them it is the `(0, 1)`-connection of the
holomorphic bundle, extended to forms.

See more: standard textbooks
Convention: no factorial factors, as for the exterior derivative; the hypothesis fixes the domain and does not enter the value. -/
def tensorDolbeault {q r : ℕ}
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r)
    (_hΦ : IsSmoothTensorForm Φ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] CovariantTensor E r := fun x =>
  show E [⋀^Fin (q + 1)]→L[ℝ] CovariantTensor E r from
    antilinearPart (_root_.extDeriv (tensorFormInChart x Φ) (extChartAt 𝓘(ℂ, E) x x))

end Manifold

end
