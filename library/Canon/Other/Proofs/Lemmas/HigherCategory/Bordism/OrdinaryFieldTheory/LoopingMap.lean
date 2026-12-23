import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopPrism

/-!
# Bordisms in fewer directions as loops of bordisms in all directions

A family of bordisms of dimension `d + r` in `r` directions, put into the gaps of the first `d`
directions, has empty boundary, so its prisms are a strict loop. Its looping is the family with
squashed coordinates.

## Main definitions

* `Canon.Bordism.loopingPrismMap`: the map of bordisms into the loops of all bordisms.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace Canon.Bordism

variable {d r : ℕ}

/-- The families put into the gaps have empty boundary. -/
theorem hasEmptyBoundary_gapTransformation {A : SegalGamma × (MultiSimplex r)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (x : ((PBordOfDim (d + r) r).obj A).obj L) :
    BordismFamily.HasEmptyBoundary (((gapTransformation d r).app A).app L x) :=
  avoidsFirst_toGap (k := A.2.unop) (a := L.unop) x

/-- A family put into the gaps has the squashed family as looping. -/
theorem isLoopingOf_gapTransformation {A : SegalGamma × (MultiSimplex r)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (x : ((PBordOfDim (d + r) r).obj A).obj L) :
    IsLoopingOf (BordismFamilyOfDim.squash x d (ContinuousMap.const _ 1))
      (BordismFamily.toOfDim (((gapTransformation d r).app A).app L x)) :=
  isLoopingOf_toGap (k := A.2.unop) (a := L.unop) x

variable (d r)

/-- Bordisms of dimension `d + r` in `r` directions as `d`-fold loops at `e` of the bordisms in all
directions. -/
def loopingPrismMap (e : ((PBord (d + r)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    PBordOfDim (d + r) r ⟶ GammaSpace.strictLoops (InjectiveReplacement.obj (PBord (d + r)))
      (GammaSpace.replacedPoint e) :=
  loopPrismMap e (gapTransformation d r) fun _ _ x ↦ hasEmptyBoundary_gapTransformation x

end Canon.Bordism
