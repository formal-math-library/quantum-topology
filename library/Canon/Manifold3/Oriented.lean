/-
Oriented 3-manifolds.
-/
import Canon.Manifold.Orientation

/-!
# Oriented 3-manifolds

An oriented 3-manifold is a smooth manifold of dimension three, with or without boundary,
together with an orientation.  Here the manifold is a smooth manifold `M` modelled on a model
with corners `I`; that the model space has dimension three and that `M` is Hausdorff with a
countable basis of open sets are laws, and the orientation is a `Manifold.Orientation`.

## Main definition

* `Manifold3.Oriented I M`: the structure of an oriented 3-manifold on the smooth manifold `M`
  modelled on `I`.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The structure of an **oriented 3-manifold** on a smooth manifold `M` modelled on `I`: the
model vector space has dimension three, the space `M` is Hausdorff and has a countable basis of
open sets, and it carries an orientation.  The manifold may have a boundary: Euclidean space,
the 3-sphere, the closed ball and a thickened surface are oriented 3-manifolds.  The orientation
is the only datum.

See more: habiro-claspers p.6
Convention: a smooth manifold over any model with corners whose vector space has dimension three, so the boundary may be empty or have corners; compactness and connectedness, which the source asks of manifolds unless otherwise stated, are not part of the structure: results ask for them. -/
structure Oriented (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The orientation of the manifold. -/
  orientation : Manifold.Orientation I M
  /-- The manifold has dimension three. -/
  finrank_eq_three : Module.finrank ℝ E = 3
  /-- The manifold is a Hausdorff space. -/
  t2Space : T2Space M
  /-- The manifold has a countable basis of open sets. -/
  secondCountableTopology : SecondCountableTopology M

end Manifold3
