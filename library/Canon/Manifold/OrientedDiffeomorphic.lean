/-
The relation of orientation-preserving diffeomorphism between oriented smooth manifolds.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Orientation-preserving diffeomorphism of oriented manifolds

Two oriented manifolds count as the same when a diffeomorphism between them matches up their
orientations.  An invariant of oriented manifolds is a function which is constant along this
relation, and the present file defines the relation so that such statements can refer to it.

## Main definitions

* `Manifold.Orientation.Diffeomorphic o o'`: some smooth diffeomorphism between the underlying
  manifolds of `o` and `o'` takes the first orientation to the second.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- Diffeomorphism of oriented smooth manifolds: `(M, o)` is related to `(M', o')` when there
exists a `C^∞` diffeomorphism `M → M'` whose derivative at each point of `M` sends the orientation
`o` to the orientation `o'`.  Since the orientations are part of the data, reversing the
orientation of a manifold may well produce one that is not related to the original.

See more: standard textbooks
Convention: the manifolds are smooth and the map is a smooth diffeomorphism, so this is the relation of the smooth category. -/
def Orientation.Diffeomorphic (o : Orientation I M) (o' : Orientation I' M') : Prop :=
  ∃ φ : M ≃ₘ^∞⟮I, I'⟯ M', o.Preserves o' φ

end Manifold
