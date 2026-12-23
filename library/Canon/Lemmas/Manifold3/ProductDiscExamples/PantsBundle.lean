/-
The pants times an interval as an interval bundle.
-/
import Canon.Manifold3.CharacteristicSubmanifold
import Canon.Lemmas.Manifold3.ProductDiscExamples.IncompressiblePair

/-!
# The pants times an interval

## Main result

* `Manifold3.ProductDiscWitness.setOf_isIntervalBundlePiece_pants`: the pants times an interval
  are one interval bundle piece over their ends.
-/

namespace Manifold3.ProductDiscWitness

open Set

/-- The pants times an interval are one interval bundle piece over their ends. -/
theorem setOf_isIntervalBundlePiece_pants :
    {x ∈ (univ : Set Pants) |
      IsIntervalBundlePiece (ends ↥rectangleLessDiamonds) (connectedComponentIn univ x)} =
      univ := by
  refine eq_univ_of_forall fun x => ⟨trivial, ?_⟩
  rw [isPreconnected_pants.connectedComponentIn (mem_univ x)]
  exact isIntervalBundlePiece_univ _

end Manifold3.ProductDiscWitness
