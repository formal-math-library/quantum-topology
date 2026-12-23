import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalDirectImage
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.TwistedSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance

/-!
# The crystal of a convolution

For a self-dual realisation the crystal of the convolution of two modules, where this is a module,
is the image of the crystal of the twisted product under the left adjoint of the pullback of
crystals along the second projection.

## Main definitions and results

* `SatakeTheory.pairSmooth`, `SatakeTheory.pairSecond`: pairs of lattices and their second projection.
* `SatakeTheory.IsSelfDual.exists_universalArrow_twistedProduct`
-/

noncomputable section

universe w t u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry LanglandsSatake LanglandsStatement
open ClassicalLanglands (IsHolonomicDModule dimensionLocus)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open Prestack (QCoh schemeDeRham sheafPullback underlyingPullback)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The pairs of lattices as a smooth separated scheme of finite type. -/
abbrev pairSmooth (b : ℕ) : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨pairAmbient ρ b, (latticePairs ρ b).property⟩

/-- The projection of a pair of lattices to the second one. -/
abbrev pairSecond (b : ℕ) : pairSmooth ρ b ⟶ OneLabel.ambientSmooth ρ b :=
  ObjectProperty.homMk prod.snd

variable {ρ} [IsAlgClosed k] [CharZero k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{t} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, (E Y).IsEquivalence)
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

include hE hloc hpull in
/-- **The crystal of a convolution** is the image of that of the twisted product under the left
adjoint of the pullback of crystals along the second projection. -/
theorem IsSelfDual.exists_universalArrow_twistedProduct (hρ : IsSelfDual ρ) {a N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    {T : DModule (pairAmbient ρ (a + N))} (hT : T.obj = ((twistedProduct ρ a (a + N)).obj A).obj B)
    (hT' : IsHolonomicDModule T.obj) {C : DModule (ρ.latticeAmbient (a + N) k)}
    (h : IsDirectImage (X := pairAmbient ρ (a + N)) (Y := ρ.latticeAmbient (a + N) k) prod.snd
      T.obj C.obj) {m n : ℤ} (hmn : n + OneLabel.levelDegree ρ (a + N) = m) :
    ∃ η : (E (pairSmooth ρ (a + N))).obj ((DerivedCategory.singleFunctor _ m).obj T) ⟶
        (sheafPullback ((schemeDeRham k).map (pairSecond ρ (a + N)).hom)).obj
          ((E (OneLabel.ambientSmooth ρ (a + N))).obj ((DerivedCategory.singleFunctor _ n).obj C)),
      (sheafPullback ((schemeDeRham k).map (pairSecond ρ (a + N)).hom)).IsUniversalArrowTo η := by
  let L := ρ.latticeAmbient (a + N) k
  let U := (prod.fst : L ⨯ L ⟶ L).left ⁻¹ᵁ dimensionLocus L (OneLabel.levelDegree ρ (a + N))
  have hL := Semipurity.isClosed_dimensionLocus (X := L)
    (OneLabel.levelDegree ρ (a + N))
  have hU : IsClosed (U : Set (L ⨯ L).left) := hL.preimage (prod.fst : L ⨯ L ⟶ L).left.continuous
  have : IsProper L.hom := ρ.isProper_latticeAmbient (a + N) k
  have : IsProper (pairSecond ρ (a + N)).hom.left :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_prod_left L L) this
  have : SmoothOfRelativeDimension (OneLabel.levelDegree ρ (a + N))
      (U.ι ≫ (pairSecond ρ (a + N)).hom.left) := smoothOfRelativeDimension_prod_snd L L _
  refine exists_universalArrow_singleCrystal hE hloc hpull (pairSecond ρ (a + N)) hU _ hT' ?_ h hmn
  have := hρ.isZeroOn_twistedProduct hA hB (V := ⟨_, hL.isOpen_compl⟩)
    (disjoint_iff.2 (TopologicalSpace.Opens.ext (Set.compl_inter_self _)))
  exact hT ▸ this

end SatakeTheory

end
