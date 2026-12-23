import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ArcHandle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.BallHandle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.DiscHandle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening

/-!
# Straightening handles in dimension three

Every handle in space can be straightened. With this, open embeddings into topological
three-manifolds can be smoothed near compact sets without hypotheses.

## Main results

* `Canon.Smoothing.handleStraightens`: every handle in space can be straightened.

## See more

* E. E. Moise, *Affine structures in 3-manifolds V*
* A. J. S. Hamilton, *The triangulation of 3-manifolds*
-/

namespace Canon.Smoothing

/-- Every handle of dimension at most three in space can be straightened. -/
theorem handleStraightens : ∀ k ≤ 3, HandleStraightens k
  | 0, _ => handleStraightens_zero
  | 1, _ => handleStraightens_one
  | 2, _ => handleStraightens_two
  | 3, _ => handleStraightens_three

end Canon.Smoothing
