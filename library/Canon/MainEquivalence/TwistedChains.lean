import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.MainEquivalence.LeviTwist.RootTwist

/-!
# Chains with roots of lines that differ by a square

Let two lines on the stack of bundles differ by the square of a line `R`.  A chain of modifications
with square roots of the first line gives one with square roots of the second: the product with `R`
at each bundle.

## Main definitions

* `MainEquivalence.twistedChains`: the functor of chains with roots.
-/

noncomputable section

universe u w

open CategoryTheory ClassicalLanglands LanglandsStatement MainEquivalence.LeviTwist

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  [AlgebraicGeometry.IsProper X.hom] {G : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  [GrpObj G] {L L' R : StackLine (bunStack X G)}

/-- **The product of the roots of a chain with a line.** -/
def twistedChains (e : StackLine.Iso (L.tensor (R.tensor R)) L') :
    RootedGlobalChain.{u, w} L ⥤ RootedGlobalChain.{u, w} L' where
  obj A :=
    { chain := A.chain
      root := fun c => ((rootTwistAlong (.id _) e).obj (A.rootPoint c)).root
      invertible := fun c => ((rootTwistAlong (.id _) e).obj (A.rootPoint c)).invertible
      square := fun c => ((rootTwistAlong (.id _) e).obj (A.rootPoint c)).square
      square_surjective := fun c =>
        ((rootTwistAlong (.id _) e).obj (A.rootPoint c)).square_surjective }
  map f :=
    { chain := f.chain
      root := fun h => (rootTwistAlong (.id _) e).map (f.root h)
      root_point := f.root_point }
  map_id A := RootedGlobalChain.Hom.ext' rfl fun {D c} h _ => by
    obtain rfl := RootedGlobalChain.eq_of_eq_lift_id h
    exact congrArg SquareRootPoint.Hom.root
      ((rootTwistAlong (.id _) e).toFunctor.map_id (A.rootPoint D))
  map_comp f g := RootedGlobalChain.Hom.ext' rfl fun _ _ =>
    congrArg SquareRootPoint.Hom.root ((rootTwistAlong (.id _) e).toFunctor.map_comp _ _)

end MainEquivalence
