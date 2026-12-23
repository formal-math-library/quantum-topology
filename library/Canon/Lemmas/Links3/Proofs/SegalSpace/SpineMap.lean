import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DiscreteMapping
import Canon.Published3.SegalSpace.SegalMap

/-!
# The map onto composable pairs

The proofs about Segal spaces restrict a simplex of a simplicial space to an initial and a final
face with a common vertex.  This is the official Segal map.

## Main results

* `Published3.Links.SpineMap.spineMap_eq`
-/

universe u

open CategoryTheory Opposite Simplicial

namespace Published3.Links.SpineMap

/-- **The map onto composable pairs** of a simplicial space is its Segal map. -/
theorem spineMap_eq (X : SimplicialObject SSet.{u}) (m l : ℕ) :
    Canon.SimplicialSpace.spineMap X m l = SegalSpace.segalMap X m l := by
  have h : Canon.SimplicialSpace.backIncl m l =
      SimplexCategory.subinterval (n := m + l) m l le_rfl := by
    ext i
    exact Nat.add_comm _ _
  exact Limits.pullback.hom_ext
    ((Limits.pullback.lift_fst _ _ _).trans (Limits.pullback.lift_fst _ _ _).symm)
    ((Limits.pullback.lift_snd _ _ _).trans
      ((congrArg (fun f => X.map (Quiver.Hom.op f)) h).trans (Limits.pullback.lift_snd _ _ _).symm))

end Published3.Links.SpineMap
