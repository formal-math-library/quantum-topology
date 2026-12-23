/-
Weak derivatives along a frame of vector fields and Sobolev classes of functions on a manifold.
-/
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Canon.Manifold.FrameCalculus
import Canon.Manifold.FrameVolume

/-!
# Weak derivatives and Sobolev classes in a frame

Let `M` be a smooth manifold without boundary with a global frame `e` of vector fields (Mathlib's
`IsLocalFrameOn I E ∞ e Set.univ`), and let `V` be a real normed space.  Functions `M → V` are
sections of the trivial bundle with fibre `V`, and their covariant derivative for the trivial
connection has the components `e i f` along the frame.  Integrals are taken against the volume
measure `Manifold.frameVolume e` of the frame.

## Main definitions

* `Manifold.IsWeakFrameDeriv he i f g`: the function `g` is a weak derivative of `f` along
  the frame field `e i` (unique almost everywhere on a Hausdorff, σ-compact manifold).
* `Manifold.MemFrameL2Sobolev he k f`: the function `f` is of Sobolev class `L²_k`: it is square
  integrable and has square integrable weak derivatives up to order `k`.

The space `L²_1`, with each function recorded together with its weak derivatives, is
`Manifold.frameSobolevJets` in `Canon/Manifold/SobolevJets.lean`.

The manifold has no boundary (`BoundarylessManifold`): test functions are smooth with compact
support, and integration by parts has no boundary term.
-/

open scoped Manifold ContDiff
open MeasureTheory Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The function `g : M → V` is a weak derivative of `f : M → V` along the field `e i` of the
frame `e`: for every smooth real function `w` with compact support, the integral of `w • g`
equals minus the integral of `(e i w + (div e i) * w) • f`, both for the volume measure of the
frame and both integrands being integrable.  On a Hausdorff manifold without boundary the
operator `w ↦ -(e i w + (div e i) * w)` is the formal adjoint of the derivative along `e i`:
integration by parts makes the derivative along `e i` of a continuously differentiable function
a weak derivative of it.  Functions are sections of the trivial bundle with the trivial
connection, and this is the component along `e i` of the weak covariant derivative.  The
manifold `M` has no boundary, so that integration by parts has no boundary term. -/
def IsWeakFrameDeriv [CompleteSpace V] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) (f g : M → V) :
    Prop :=
  ∀ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w →
    Integrable (fun x => w x • g x) (frameVolume e) ∧
      Integrable (fun x => (frameDeriv e i w x + frameDivergence he i x * w x) • f x)
        (frameVolume e) ∧
      ∫ x, w x • g x ∂frameVolume e =
        -∫ x, (frameDeriv e i w x + frameDivergence he i x * w x) • f x ∂frameVolume e

/-- The function `f : M → V` is of Sobolev class `L²_k` on the manifold `M` with frame `e`: it is
square integrable for the volume measure of the frame and, when `k > 0`, it has weak derivatives
along all the frame fields (`Manifold.IsWeakFrameDeriv`) which are themselves of class
`L²_{k-1}`.  So all iterated weak derivatives of order at most `k` exist and are square
integrable.

The exponent is `2`, that of the configuration spaces and of the gauge group of Seiberg-Witten
theory on a three-manifold, and the sections are functions with values in a fixed space `V`: a
frame of a three-manifold trivialises the bundles of differential forms, by their components,
and of spinors, as functions with values in `ℍ` (`SeibergWitten.Configuration`).

The source works on compact manifolds without boundary, where the class `L^p_k (M, E)`, here
with `p = 2` and `E = M × V` with the trivial connection, does not depend on the metric and
connection chosen; a closed oriented three-manifold has a global frame.  Here `M` is any manifold
without boundary; when it is not compact the test functions have compact support and the class
depends on the frame. -/
def MemFrameL2Sobolev [CompleteSpace V] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) : ℕ → (M → V) → Prop
  | 0, f => MemLp f 2 (frameVolume e)
  | k + 1, f => MemLp f 2 (frameVolume e) ∧
      ∃ g : ι → M → V, ∀ i, IsWeakFrameDeriv he i f (g i) ∧ MemFrameL2Sobolev he k (g i)

end Manifold
