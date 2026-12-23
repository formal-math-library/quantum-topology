import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelCodimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.Comparisons

/-!
# The crystals of modules on lattices

## Main definition

* `SatakeTheory.HeckeSlices.latticeCrystal`: the crystal of a D-module on the lattices of a level.
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsTheory
  SatakeTheory.Transforms
open SatakeTheory.OneLabel (levelDegree ambientSmooth)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} (N : ℕ)
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj))

/-- The crystal of a module on the lattices of a level. -/
abbrev latticeCrystal (I : DModule (ambientSmooth ρ N).obj) :
    Transforms.Crystals (schemePoints (ρ.latticeAmbient N k)) :=
  (Crystals.ofStable _).obj ((E (ambientSmooth ρ N)).obj
    ((DerivedCategory.singleFunctor _ (levelDegree ρ N)).obj I))

end SatakeTheory.HeckeSlices

end
