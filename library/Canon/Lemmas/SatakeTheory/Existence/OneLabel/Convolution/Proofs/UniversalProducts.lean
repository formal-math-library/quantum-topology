import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor

/-!
# Products of crystals with universal arrows

For objects `A` and `B` of the Satake category the crystals of `A` and `B` on the pairs of
neighbours of three bundles have a product.  With the first bundle framed it should have a universal
arrow to the crystal of `A ⊗ B` on the outer bundles.

## Main definitions

* `SatakeTheory.OneLabel.satakeCrystal`: the crystals on chains of two bundles.
* `SatakeTheory.OneLabel.HasUniversalProduct`: there is a universal arrow.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- The crystals of the Satake category on chains of two bundles. -/
@[reducible] def satakeCrystal : ρ.SatakeCategory P ⥤ Crystals (loopPrestack k H (Fin 2)) :=
  L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k

variable [MonoidalCategory (ρ.SatakeCategory P)]

/-- The product of the crystals of `A` and `B` on chains of three bundles, the first one framed, has
a universal arrow to the crystal of `A ⊗ B` on the outer bundles. -/
def HasUniversalProduct (A B : ρ.SatakeCategory P) : Prop :=
  ∀ K : Crystals (framedChains k H 2), sheafClass K.as.as =
      pullbackClass (deRhamMap (firstPair k H)) (sheafClass ((satakeCrystal L).obj A).as.as) *
        pullbackClass (deRhamMap (lastPair k H)) (sheafClass ((satakeCrystal L).obj B).as.as) →
    ∃ η : K ⟶ (crystalPullback (framedRestrict k H ![1])).obj
        ((crystalPullback (framedToLoops k H 1)).obj ((satakeCrystal L).obj (A ⊗ B))),
      (crystalPullback (framedRestrict k H ![1])).IsUniversalArrowTo η

end SatakeTheory.OneLabel

end
