/-
Disjoint unions of manifolds with a map from their tangent bundle.
-/
import Canon.Lemmas.Supplements.OverLink.TangentLift.Smooth

/-!
# The ∞-operad of manifolds with a map from their tangent bundle

A framing of the tangent bundle of a manifold and a map of its points to `V` are a map of bundles
from the tangent bundle to `V × ℝ^n` that is an isomorphism on every fibre.  The manifolds with such
a map have disjoint unions.

## Main definitions

* `Supplements.TangentLift.Lift.operad n V`: the ∞-operad of these manifolds.
-/

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace Supplements.TangentLift.Lift

variable (n : ℕ) (V : Type) [TopologicalSpace V]

/-- The points of the manifolds and the maps of points of the embeddings. -/
def points : Lift n V ⥤ Type where
  obj M := M.piece.pts
  map f := ↾⇑(Fr.Hom.map f.1)

/-- The ∞-operad of smooth `n`-manifolds with a map of bundles from their tangent bundle to
`V × ℝ^n`, an isomorphism on every fibre.  An operation from `M_1, …, M_k` to `N` is a `k`-tuple of
smooth open embeddings with disjoint images, each with a homotopy of maps of bundles. -/
def operad : SSet.{1} := OperadicNerve (points n V) continuous_comp

/-- The structure map of the ∞-operad, to the finite pointed sets. -/
def operad.proj : operad n V ⟶ NFin.{1} := OperadicNerve.proj (points n V) continuous_comp

end Supplements.TangentLift.Lift
