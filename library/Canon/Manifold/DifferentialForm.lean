/-
Vector-valued differential forms on a manifold: smoothness, exterior derivative, wedge with a
one-form.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Vector-valued differential forms on a manifold

Let `M` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`; boundary and corners are
allowed.  A differential form of degree `k` on `M` with values in a real normed space `V` is given
pointwise, as a family of continuous alternating maps
`η x : TangentSpace I x [⋀^Fin k]→L[ℝ] V`; no bundled type is introduced, and sums and scalar
multiples of forms are those of dependent functions.

## Main definitions

* `Manifold.formInChartB I x₀ η`: the form `η` read in the preferred chart at `x₀`, a map from the
  model vector space `E` to alternating maps on `E`.
* `Manifold.IsSmoothForm I η`: `η` is smooth, that is, smooth when read in every preferred chart.
* `Manifold.extDeriv I η`: the exterior derivative `dη`, a form of degree `k + 1`.
* `Manifold.wedgeOne I B α β`: the wedge product of a one-form `α` and a form `β` of degree `k`,
  whose values are multiplied by the bilinear map `B`.

## Implementation notes

In Mathlib the tangent space at `x` is the model vector space `E`, read through the preferred
chart at `x`.  A tangent vector at `x` whose coordinates in the chart at `x₀` are `v` is therefore
`tangentCoordChange I x₀ x x v`, the image of `v` under the derivative of the change of
coordinates from the chart at `x₀` to the chart at `x`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  {k : ℕ}

/-- The differential form `η` read in the preferred chart at `x₀`.  At a point `z` of the chart's
image, with `x` the point of `M` of coordinates `z`, its value on vectors `v₁, …, vₖ` of the model
space `E` is the value of `η x` on the tangent vectors at `x` whose coordinates in the chart at
`x₀` are `v₁, …, vₖ`.  Outside the image of the chart the value is not meaningful. -/
def formInChartB (x₀ : M) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    E → E [⋀^Fin k]→L[ℝ] V := fun z =>
  (η ((extChartAt I x₀).symm z)).compContinuousLinearMap
    (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))

/-- A differential form `η` of degree `k` on `M`, with values in `V`, is smooth when, read in the
preferred chart at each point `x₀` (`Manifold.formInChartB`), it is a smooth map from the image of
that chart to the space of alternating maps on the model space `E`.

See more: standard textbooks -/
def IsSmoothForm (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) : Prop :=
  ∀ x₀ : M, ContDiffOn ℝ ∞ (formInChartB I x₀ η) (extChartAt I x₀).target

/-- The exterior derivative `dη` of a differential form `η` of degree `k` on `M` with values in
`V`.  Its value at `x` is the exterior derivative, at the coordinates of `x`, of the form read in
the preferred chart at `x` (`Manifold.formInChartB`); the derivative is taken within the range of
the model with corners, so that boundary points are allowed.  It is meant for differentiable
forms.

See more: standard textbooks
Convention: the values lie in one fixed normed space `V` (constant coefficients, no bundle); where the form read in the chart is not differentiable, the derivative is `fderivWithin`'s default, zero; no factorial factors, as for Mathlib's `extDeriv`: `dη (u, v) = (D_u η) v - (D_v η) u` for a one-form. -/
def extDeriv (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] V := fun x =>
  show E [⋀^Fin (k + 1)]→L[ℝ] V from
    extDerivWithin (formInChartB I x η) (range I) (extChartAt I x x)

/-- The wedge product, on one vector space `E`, of an alternating one-form `a` with values in `V₁`
and an alternating `k`-form `b` with values in `V₂`, the values being multiplied by the bilinear
map `B`.  On `v₀, …, vₖ` it is the sum over `i` of
`(-1) ^ i • B (a vᵢ) (b (v₀, …, vₖ without vᵢ))`. -/
def wedgeOneAt (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (a : E [⋀^Fin 1]→L[ℝ] V₁)
    (b : E [⋀^Fin k]→L[ℝ] V₂) : E [⋀^Fin (k + 1)]→L[ℝ] V₃ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V₂ V₃ (Fin k)).flip b ∘L B ∘L
      (ContinuousAlternatingMap.ofSubsingleton ℝ E V₁ (0 : Fin 1)).symm a)

omit [IsManifold I ∞ M] in
/-- The wedge product `α ∧ β` of a one-form `α` with values in `V₁` and a form `β` of degree `k`
with values in `V₂` on the manifold `M`, the values being multiplied by the continuous bilinear
map `B : V₁ → V₂ → V₃`.  It is a form of degree `k + 1` with values in `V₃`, and at each point
`(α ∧ β) (v₀, …, vₖ)` is the sum over `i` of `(-1) ^ i • B (α vᵢ) (β (v₀, …, vₖ without vᵢ))`.
There are no factorial factors: for one-forms
`(α ∧ β) (u, v) = B (α u) (β v) - B (α v) (β u)`.  This is the wedge product of forms in the
only case used for connections, where the first factor has degree one. -/
def wedgeOne (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) :
    (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] V₃ := fun x =>
  show E [⋀^Fin (k + 1)]→L[ℝ] V₃ from
    wedgeOneAt B (show E [⋀^Fin 1]→L[ℝ] V₁ from α x) (show E [⋀^Fin k]→L[ℝ] V₂ from β x)

end Manifold
