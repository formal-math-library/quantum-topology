import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.ColourTests
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.LoopUniversal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.SystemMaps

/-!
# Universal products of the Satake category on test chains

Products of crystals of the Satake category are universal on test chains.

## Main result

* `SatakeTheory.hasUniversalTest_satakeCrystal`
-/

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.OneLabel DerivedGeometry
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory smooth_of_fullSubcategory)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (LanglandsTheory.CrystalPoint.schemePrestack Y.obj).deRham :
      SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
    ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]

include hE hLE in
/-- **Products of crystals of the Satake category** are universal on test chains. -/
theorem hasUniversalTest_satakeCrystal {A B : ρ.SatakeCategory P}
    (hAB : HasUniversalProduct L A B) :
    HasUniversalTest hH 𝒜 F (satakeCrystal L ⋙ toSheafColours _) A B :=
  hasUniversalTest_of_exists hH 𝒜 F (surjective_satakeCrystal_map hH hE hLE _) fun _ =>
    exists_universalArrow_of_hasUniversalProduct hH hE hLE hAB

end SatakeTheory
