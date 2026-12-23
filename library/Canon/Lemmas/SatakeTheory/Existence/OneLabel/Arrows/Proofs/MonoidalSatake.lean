import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.SatakeTheory.Existence.Duals.Precomposition
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.SatakeLabels
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.UniversalTests
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Maps.Proofs.SheafMaps
import Canon.Lemmas.TensorCat.Equivalence.Linear

/-!
# The Satake functor over one label is monoidal

Representations of the dual group go to half-twisted sheaves on the local Hecke spaces over one
label.  This functor is monoidal.

## Main result

* `SatakeTheory.exists_oneLabelFunctor_satake`
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral DerivedGeometry InfinityCat LanglandsTheory
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory additiveColours
  additiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [SSet.InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hET : TakesExternalProducts E)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
    ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]
  [MonoidalPreadditive (ρ.SatakeCategory P)] [MonoidalLinear k (ρ.SatakeCategory P)]
  (hM : ρ.HasConvolutionMembers P) (hss : ∀ A, ρ.IsSumOfIntersectionCohomology P A)
  {A : Type u} [CommRing A] [HopfAlgebra k A] [TensorCat.IsSemisimple (FDComod.{u, u} k A)]
  (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) [S.Monoidal] [S.IsEquivalence] [S.Additive]
  [S.Linear k]

include hρ hE hloc hpull hET hLE hM hss

/-- **The Satake functor over one label** is monoidal. -/
theorem exists_oneLabelFunctor_satake
    (M : LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _)) :
    ∃ G : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))),
      G.toFunctor = S ⋙ satakeCrystal L ⋙ stepSheaf hH 𝒜 F hL := by
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have : S.asEquivalence.functor.Additive := ‹S.Additive›
  have : S.asEquivalence.functor.Linear k := ‹S.Linear k›
  have := TensorCat.IsLocallyFinite.of_equivalence k S.asEquivalence
  have := TensorCat.IsSemisimple.of_isEquivalence S
  have := simple_obj S (𝟙_ (FDComod.{u, u} k A))
  have : Simple (𝟙_ (ρ.SatakeCategory P)) := Simple.of_iso (Functor.Monoidal.εIso S)
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Z => (hE Z).isEquivalence) n) _ _ _ _
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  obtain ⟨G, hG⟩ := exists_oneLabelFunctor_stepSheaf hH 𝒜 F hL M
    (existsUnique_stepSheaf_map hH 𝒜 F P hL hρ hE hloc hpull L hLE) fun V W =>
      hasUniversalTest_satakeCrystal hH 𝒜 F hE hLE
        (hasUniversalProduct hH hE hloc hpull hET hρ hLE hM hss V W)
  exact ⟨G.precomp (hasTuples_localHeckeSheaves hH) S, congrArg (S ⋙ ·) hG⟩

end SatakeTheory
