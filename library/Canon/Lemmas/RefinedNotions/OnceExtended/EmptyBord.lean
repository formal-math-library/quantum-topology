import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty

/-!
# The framed empty manifold

## Main definition

* `RefinedNotions.OnceExtended.emptyBord`: the framed empty manifold, over the unit intervals.
-/

open HigherBord HigherCat HigherCat.NUpleSimplicialSpace Bundle

noncomputable section

namespace RefinedNotions.OnceExtended

/-- The framed empty manifold, over the unit intervals. -/
abbrev emptyBord : Obj ((PBordFrGamma 3 3).obj (0 : ℕ)) :=
  PBordStrGamma.empty (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 3 0

end RefinedNotions.OnceExtended

end
