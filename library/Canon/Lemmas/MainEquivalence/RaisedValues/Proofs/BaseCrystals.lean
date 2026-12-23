import Canon.Lemmas.MainEquivalence.Exchange.Proofs.BaseKernels
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.GrassmannianCrystals
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Kernels of the Satake category at the base point

The kernels of the Satake category on pairs of a point of the affine Grassmannian and the base point
are crystals on the affine Grassmannian.  The crystals of the Satake category are among them.

## Main definitions and results

* `SatakeTheory.MainEquivalence.baseCrystal`: the crystals.
* `SatakeTheory.MainEquivalence.exists_baseCrystal_iso`: the crystals of the Satake category.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
  LanglandsSatake HopfAlgebra LanglandsTheory SSet
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- The kernels of the Satake category at the base point, as crystals. -/
def baseCrystal : ρ.SatakeCategory P ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (framedChains k H 1).deRham) :=
  satakeCrystal L ⋙ crystalPullback ((pairWithBase k H).comp (lastPair k H))

/-- These crystals are the kernels at the base point. -/
theorem nonempty_baseCrystal_iso (V : ρ.SatakeCategory P) :
    Nonempty ((toSheafColours _).obj ((baseCrystal L).obj V) ≅
      (colourPullback (deRhamMap (pairWithBase k H))).obj (satakeKernel L V)) :=
  ⟨(toSheafColoursIso (deRhamMap ((pairWithBase k H).comp (lastPair k H)))).app
    ((satakeCrystal L).obj V) ≪≫ eqToIso (colourPullback_deRhamMap_comp_obj _ _ _)⟩

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

attribute [local instance] additiveCrystals in
/-- They depend additively on the object. -/
theorem additive_baseCrystal (hE : ∀ Y, (E Y).IsEquivalence) {L}
    (hL : L.crystal = levelCrystal ρ P E) : (baseCrystal (hP := hP) L).Additive := by
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hL ▸ additive_levelCrystal ρ P hE n) _ _ _ _
  have := additive_crystalPullback ((pairWithBase k H).comp (lastPair k H))
  exact inferInstanceAs
    (satakeCrystal L ⋙ crystalPullback ((pairWithBase k H).comp (lastPair k H))).Additive

/-- **The crystals of the Satake category on the affine Grassmannian** are kernels at the base
point. -/
theorem exists_baseCrystal_iso [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hE : ∀ Y, IsCrystalComparison Y (E Y)) {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    (hL : L.crystal = levelCrystal ρ P E) (hρ : IsSelfDual ρ)
    (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
    (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ (SSet.hoFunctor.map
          (Prestack.underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
    [IsSemisimpleCategory (ρ.SatakeCategory P)] (V : ρ.SatakeCategory P) :
    ∃ V' : ρ.SatakeCategory P, (IsZero V' → IsZero V) ∧
      Nonempty ((baseCrystal L).obj V' ≅ (grassmannianCrystal L).obj V) := by
  obtain ⟨V', h, ⟨i⟩⟩ := exists_satakeKernel_iso hH hE hL hρ hloc hpull V
  obtain ⟨j⟩ := nonempty_baseCrystal_iso L V'
  let c : StableHomotopy (Prestack.isStableCategory_qcoh (framedChains k H 1).deRham) ⥤ _ :=
    toSheafColours (framedChains k H 1).deRham
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  let e : c.obj ((baseCrystal L).obj V') ≅ c.obj ((grassmannianCrystal L).obj V) :=
    j ≪≫ i ≪≫ ((toSheafColoursIso (deRhamMap (framedToLoops k H 1))).app _).symm
  exact ⟨V', h, ⟨c.preimageIso e⟩⟩

end SatakeTheory.MainEquivalence
