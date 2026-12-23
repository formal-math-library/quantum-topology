import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedCrystals

/-!
# Crystals at a point of the curve that vanish on a class of bundles

The exterior product of a half-twisted crystal with the skyscraper crystal at a point of the curve
vanishes where the crystal does.

## Main results

* `SatakeTheory.MainEquivalence.PointEmbedding.vanishing_functor`: where the product vanishes.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.OneLabel (ZeroOver)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B : ClassicalPrestack k}

/-- **The exterior product with the skyscraper crystal** vanishes where the crystal does. -/
theorem PointEmbedding.vanishing_functor {L : StackLine B}
    {z : Prestack.point k ⟶ tuplesDeRham X (Labels.{u} 0)} (E : PointEmbedding L z)
    {U : ObjectProperty B.obj} (hU : ∀ {a b : B.obj}, (a ⟶ b) → U a → U b) {T : HoHalfTwisted L}
    (hT : vanishingHalfTwisted L U T) : vanishingHalfTwistedProd L U _ (E.functor.obj T) := by
  obtain ⟨t, rfl⟩ := Truncated.HomotopyCategory.mk_surjective T
  let t' := (ModuleFibre.halfTwistedFst L (pointsStack X (Labels.{u} 0))).app _ t
  have h₁ : ZeroOver {y | U (SquareRootPoint.point (L := L)
      (ClassicalPrestack.FiberProductPoint.fst y))}
        (hoObj ((halfTwistedProd L (pointsStack X (Labels.{u} 0))).ι.app _ t')) :=
    zeroOver_pullback_iff (G := ClassicalPrestack.fiberProductFst _ _) |>.2 fun y hy => hT y hy.1
  have h₂ : (halfTwistedProd L (pointsStack X (Labels.{u} 0))).ι.app _ (E.product.app _ t') = _ :=
    congrArg (fun f => f.app _ t') E.product_comp
  exact zeroOver_of_sheafClass_eq_mul (fun f => hU (SquareRootPoint.Hom.point
      ((ClassicalPrestack.fiberProductFst _ _).toFunctor.map f)))
    ((congrArg sheafClass h₂).trans
      (CoarseFunctor.sheafClass_tensorProduct _ E.isTensorProduct _ _)) h₁

end SatakeTheory.MainEquivalence

end
