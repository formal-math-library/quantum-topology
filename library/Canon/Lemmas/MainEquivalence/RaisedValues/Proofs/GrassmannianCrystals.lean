import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveModules
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Crystals of the Satake category on the affine Grassmannian

The objects of the Satake category give crystals on chains of two bundles, and so on the affine
Grassmannian, whose points are the chains with a trivialised first bundle.

## Main definitions and results

* `SatakeTheory.OneLabel.grassmannianCrystal`: the crystals.
* `SatakeTheory.OneLabel.additive_grassmannianCrystal`: they depend additively on the object.
-/

noncomputable section

universe w u

open CategoryTheory DerivedGeometry HopfAlgebra LanglandsTheory LanglandsStatement SSet
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (schemePrestack)

namespace SatakeTheory.OneLabel

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- The crystals of the Satake category on the affine Grassmannian. -/
def grassmannianCrystal : ρ.SatakeCategory P ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (framedChains k H 1).deRham) :=
  satakeCrystal L ⋙ crystalPullback (framedToLoops k H 1)

attribute [local instance] additiveCrystals in
/-- **The crystals of the Satake category** on the affine Grassmannian are additive. -/
theorem additive_grassmannianCrystal
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y, (E Y).IsEquivalence) {L} (hL : L.crystal = levelCrystal ρ P E) :
    (grassmannianCrystal (hP := hP) L).Additive := by
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hL ▸ additive_levelCrystal ρ P hE n) _ _ _ _
  have := additive_crystalPullback (framedToLoops k H 1)
  exact inferInstanceAs (satakeCrystal L ⋙ crystalPullback (framedToLoops k H 1)).Additive

end SatakeTheory.OneLabel

end
