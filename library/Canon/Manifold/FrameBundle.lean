/-
The bundle of positively oriented frames of an oriented manifold.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Canon.Manifold.Orientation

/-!
# The oriented frame bundle

For a manifold `M` with an orientation `o`, the oriented frame bundle is the space of all pairs
`(x, (v_0, …, v_{n-1}))` with `(v_i)` a positively oriented basis of the tangent space at `x`.
No Riemannian metric is used: the fibre is a copy of the group of matrices of positive
determinant, which contains the special orthogonal group as a deformation retract.

## Main definitions

* `Manifold.OrientedFrameBundle o`: the space of positively oriented frames.
* `Manifold.OrientedFrameBundle.proj`: the projection to the manifold.
* `Manifold.OrientedFrameBundle.vec p i`: the `i`-th vector of the frame `p`.

The loops of frames that turn one coordinate plane of a frame are in
`Canon.Manifold.RotationLoop`.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The pair `p = (x, v)` of a point `x` of `M` and a tuple `v = (v_0, …, v_{n-1})` of elements
of the tangent bundle is a positively oriented frame for the orientation `o`: there is a basis
`b` of the tangent space at `x`, with the orientation that `o` gives at `x`, such that every `v_i`
is the tangent vector `b i` at `x`. -/
def IsOrientedFrame (o : Orientation I M)
    (p : M × (Fin (finrank ℝ E) → TangentBundle I M)) : Prop :=
  ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p.1),
    b.orientation = o.toFun p.1 ∧ ∀ i, p.2 i = ⟨p.1, b i⟩

/-- The **oriented frame bundle** of the manifold `M` with orientation `o`: the space of pairs
`(x, v)` where `x` is a point of `M` and `v = (v_0, …, v_{n-1})`, `n` the dimension, is a basis of
the tangent space at `x` whose orientation is the one that `o` gives at `x`.  It is a subspace
of `M × (TM)^n`, with `TM` the tangent bundle, and carries the subspace topology.

See more: standard textbooks
Convention: it has the subspace topology of `M × (TM)^n` and the projection `proj`; frames are positively oriented bases, not orthonormal, so no metric is chosen (orthonormal ones are a deformation retract); `n = finrank ℝ E`, so for infinite-dimensional `E` the space is empty. -/
abbrev OrientedFrameBundle (o : Orientation I M) : Type _ :=
  {p : M × (Fin (finrank ℝ E) → TangentBundle I M) // IsOrientedFrame o p}

namespace OrientedFrameBundle

variable {o : Orientation I M}

/-- The projection of the oriented frame bundle to the manifold, sending a frame to the point at
which it is based. -/
def proj : C(OrientedFrameBundle o, M) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

@[simp] theorem proj_apply (p : OrientedFrameBundle o) : proj p = p.1.1 := rfl

/-- The `i`-th vector of the frame `p`, a tangent vector at the base point of `p`. -/
def vec (p : OrientedFrameBundle o) (i : Fin (finrank ℝ E)) : TangentSpace I p.1.1 :=
  (p.1.2 i).2

end OrientedFrameBundle

end Manifold
