import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.SliceSpread

/-!
# Levels of diagrams over finite pointed sets

The levels of an injectively fibrant diagram over finite pointed sets and multi-simplices are
injectively fibrant, being its restrictions to slices.
-/

open CategoryTheory Opposite

universe u

namespace Canon

/-- The levels of an injectively fibrant diagram over finite pointed sets are injectively
fibrant. -/
theorem IsInjectivelyFibrant.gammaLevel {n : ℕ} {A : GammaSpace.{u} n}
    (hA : IsInjectivelyFibrant A) (m : SegalGamma) : IsInjectivelyFibrant (A.levels.obj m) :=
  hA.sectR m

end Canon
