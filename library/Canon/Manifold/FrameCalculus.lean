/-
Calculus in a frame of vector fields: derivatives along the frame, structure functions,
divergence and Levi-Civita coefficients.
-/
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Calculus in a frame of vector fields

Let `M` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H`, and let `e` be a finite
family of vector fields on `M` which is a global frame: Mathlib's
`IsLocalFrameOn I E ∞ e Set.univ`, that is, the fields are smooth and their values form a basis
of every tangent space.  A frame determines the Riemannian metric `g` for which it is
orthonormal, and the basic objects of the geometry of `g` have closed expressions in the frame.

## Main definitions

* `Manifold.frameDeriv e i f`: the derivative of a vector-valued function `f` along `e i`.
* `Manifold.structureFunction he i j k`: the coefficient of `e k` in the Lie bracket
  `[e i, e j]`.
* `Manifold.frameDivergence he i`: the divergence of `e i` for the volume of the frame.
* `Manifold.frameLeviCivitaCoeff he i j k`: the function `g (∇_{e i} e j, e k)` for the Levi-Civita
  connection `∇` of `g`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative at `x` of the function `f : M → V` along the `i`-th field of the family `e`:
the differential of `f` at `x` applied to the tangent vector `e i x`.  It is `0` where `f` is not
differentiable. -/
def frameDeriv (e : ι → (x : M) → TangentSpace I x) (i : ι) (f : M → V) (x : M) : V :=
  mfderiv I 𝓘(ℝ, V) f x (e i x)

/-- The structure functions `c i j k` of the frame `e`: the coefficients of the Lie brackets of
the frame fields in the frame itself, so that `[e i, e j] = ∑ k, c i j k • e k` at every point.

See more: standard textbooks
Convention: the bracket is Mathlib's `VectorField.mlieBracket`, the commutator of `X` and `Y`, which differentiates `f` to `X (Y f) - Y (X f)`; the upper index of the usual notation is the last argument `k`. -/
def structureFunction (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) : ℝ :=
  he.coeff k x (VectorField.mlieBracket I (e i) (e j) x)

/-- The divergence of the frame field `e i` with respect to the volume of the frame: if `vol` is
a volume form which takes a constant value on the frame (for instance the Riemannian volume of the
metric for which the frame is orthonormal), then the Lie derivative of `vol` along `e i` is
`frameDivergence he i • vol`.  In terms of the structure functions it is `∑ j, c j i j`.  The
sign is the one for which the integral of `e i f + (div e i) * f` against the volume vanishes for
compactly supported `f`. -/
def frameDivergence (he : IsLocalFrameOn I E ∞ e univ) (i : ι) (x : M) : ℝ :=
  ∑ j, structureFunction he j i j x

/-- The coefficients of the Levi-Civita connection in the frame `e`.  Let `g` be the Riemannian
metric for which `e` is orthonormal and `∇` its Levi-Civita connection; then
`frameLeviCivitaCoeff he i j k` is the function `g (∇_{e i} e j, e k)`.  By the Koszul formula,
which for an orthonormal frame only involves brackets, it equals
`(c i j k - c j k i + c k i j) / 2` with `c` the structure functions of the frame.  This is the
value on `e i` of the connection one-form `g (∇ e j, e k)` of the frame; the first index is the
direction of differentiation, so that `∇_{e i} e j = ∑ k, frameLeviCivitaCoeff he i j k • e k`. -/
def frameLeviCivitaCoeff (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) : ℝ :=
  (structureFunction he i j k x - structureFunction he j k i x + structureFunction he k i j x) / 2

end Manifold
