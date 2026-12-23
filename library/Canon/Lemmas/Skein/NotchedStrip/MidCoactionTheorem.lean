/-
The coaction of the middle line of the strip without points of its right edge exists.
-/
import Canon.Lemmas.Skein.Cut.Theorem
import Canon.Lemmas.Skein.NotchedStrip.MidCoaction

/-!
# The coaction of the middle line of the strip without points of its right edge exists

The stated skein module of the surface `Skein.NotchedStrip.surface N` has a coaction of its
middle line in the sense of `Skein.NotchedStrip.IsMidCoaction`: the linear map to the tensor
product of the stated skein modules of the bigon and of the surface which sends a stated tangle
vertically transverse to the middle line to the sum, over the states on the cut, of the tensor
products of its two pieces.

The two halves of the surface, charted over the half-plane, are a cut of the surface along its
middle line (`Skein.NotchedStrip.isWallCut_halves`), so the cut theorem
(`Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`) gives the linear state sum, and
`Skein.NotchedStrip.exists_isMidCoaction_of_cut` makes it the coaction.

## Main statements

* `Skein.NotchedStrip.exists_isMidCoaction`: the coaction of the middle line exists.
-/

open scoped TensorProduct

namespace Skein.NotchedStrip

/-- The coaction of the middle line of the strip without the points `(1, y)`, `y ∈ N`, of its
right edge exists. -/
theorem exists_isMidCoaction (N : TopologicalSpace.Closeds ℝ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Δ : StatedSkein (orientation N) R r →ₗ[R]
      StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r,
      IsMidCoaction N R r Δ :=
  exists_isMidCoaction_of_cut R r isWallCut_halves.existsUnique_linearMap_finsum_lifts.exists

end Skein.NotchedStrip
