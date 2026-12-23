import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedPurity
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitVanishing
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartJoins
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SatakeWindows
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitPurity
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Joins of values of the Satake category are perverse

Let `F` be a monoidal functor of one label whose values are the half-twisted sheaves of objects of
the Satake category.  If `F` keeps units, also on the chains with a frame, then the joins of its
values are perverse on the Grassmannian: they are pure along the diagonals, and perverse where the
labels are disjoint.

## Main results

* `SatakeTheory.isShiftedPerverse_satake`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SSet InfinityCat MonoidalCategory Simplicial
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperad (single)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F₀ : AdjointForm k H} {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (datumSheaves.proj (framedSpace k H X).hom)]
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
  {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Z).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Z.obj)) ≅
      SSet.hoObj (Prestack.structureSheaf (schemePrestack Z.obj).deRham)))
  (hprod : TakesExternalProducts E)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)
  {A : Type u} [CommRing A] [HopfAlgebra k A] {S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P}
  (hS : LanglandsSatake.IsDeltaAtBasePoint ρ P (S.obj (𝟙_ _)))
  {F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  (hF : F.toFunctor = S ⋙ L.toCrystals (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙ stepSheaf hH 𝒜 F₀ hL)
  (hu' : F.KeepsUnitsFirst (hasTuples_localHeckeSheaves hH))
  (hu : ((isChainDatum_framedSpace k H X).functor hH F).KeepsUnitsIn (framedTwisted hL)
      ((isChainDatum_framedSpace k H X).hasTuples hH))

include hρ hE hloc hpull hE₀ hprod hLE hS hF hu' hu

/-- **Joins of values of the Satake category are perverse** on the Grassmannian. -/
theorem isShiftedPerverse_satake {n p : ℕ} {V : Fin p → FDComod.{u, u} k A}
    {f : steps p ⟶ single (heckeColour.{u} n)} {M : (localHeckeSheaves k H X) _⦋0⦌}
    (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))) :
    IsShiftedPerverse M hM := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have : Algebra.FinitePresentation k H := .of_finiteType.1 inferInstance
  have hF' (V) : halfTwisted k H X (F.toFunctor.obj V) := by
    rw [hF]
    exact halfTwisted_stepSheaf hH 𝒜 F₀ hL _
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun V => (FDComod.nonempty_hasRightDual V).some }
  let _ := BraidedCategory.leftRigidCategoryOfRightRigidCategory (C := FDComod.{u, u} k A)
  obtain ⟨U, i, hi, hU⟩ := exists_isChainUnit_value (hq := hq) hE₀ hLE hS hF
  exact isShiftedPerverse_of_isDiagonallyPure hL hH hF'
    (isDiagonallyPure_of_isValueJoin hL hH hF' hu hu'
      (OneLabelFunctor.isDiagonallyPure_of_isValueJoin_unit i hi hU (hF' _)))
    (exists_isPerverse_disjoint hL hH hF' 𝒜 F₀ P hρ (fun V _ e =>
      isModuleInWindows_satake P hloc hpull hH 𝒜 F₀ hρ hL hLE (S.obj V)
        ((congrArg (fun G => G.obj V) hF).symm.trans e)) hE hloc hpull hprod) hJ hM

end SatakeTheory

end
