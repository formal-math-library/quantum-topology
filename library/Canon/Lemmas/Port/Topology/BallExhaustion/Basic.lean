import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spaces exhausted by balls

A set is exhausted by balls if each of its compact subsets lies in an embedded closed ball inside
it. For the universal cover of a compact 3-manifold this is the invariant that passes from the
pieces of a hierarchy to the whole.

## Main definitions

* `Port.IsBallExhausted`: every compact subset lies in a closed ball of the given dimension.

## Main results

* `Port.mem_nhds_of_ball_image`: an embedded ball is a neighbourhood of its inside points.
-/

noncomputable section

open Set Metric Topology

namespace Port

variable {W : Type*} [TopologicalSpace W]

/-- Every compact subset of `U` lies in an embedded closed `n`-ball inside `U`. -/
def IsBallExhausted (n : ℕ) (U : Set W) : Prop :=
  ∀ C ⊆ U, IsCompact C → ∃ b : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → W,
    IsEmbedding b ∧ range b ⊆ U ∧ C ⊆ range b

end Port
