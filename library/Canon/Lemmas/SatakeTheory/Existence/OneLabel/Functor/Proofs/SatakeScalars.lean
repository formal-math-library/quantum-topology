import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopScalars
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves

/-!
# Scalars on the half-twisted sheaves of Satake modules

Functors to the objects over one label that are given by half-twisted sheaves of Satake modules keep
multiplication by scalars.

## Main results

* `SatakeTheory.stepSheaf_map_sectionScalar`: half-twisted sheaves of crystals on loops.
* `SatakeTheory.stepSheaf_map_smul`: half-twisted sheaves of Satake modules.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **Half-twisted sheaves over one step of crystals on loops keep multiplication by scalars.** -/
theorem stepSheaf_map_sectionScalar (N : Crystals (loopPrestack k H (Fin 2))) (c : k) :
    (stepSheaf hH 𝒜 F hL).map (sectionScalar N c) = scalarMap _ fun _ => c :=
  loopSheaf_map_sectionScalar hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl N c

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **Half-twisted sheaves of Satake modules keep multiplication by scalars.** -/
theorem stepSheaf_map_smul {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {B : HopfAlgebra.BorelTorus k H Λ}
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y K (c : k), (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
    {hP : ∀ N M, ρ.IsSatakeModule B N M → ρ.IsSatakeModule B (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {L : LatticeCrystals ρ (P := ρ.IsSatakeModule B)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    (hL' : L.crystal = levelCrystal ρ B E) (A : ρ.SatakeCategory B) (c : k) :
    (L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
      stepSheaf hH 𝒜 F hL).map (c • 𝟙 A) = scalarMap _ fun _ => c :=
  (congrArg (stepSheaf hH 𝒜 F hL).map (L.toCrystals_map_smul _ 0 1 (fun n M =>
    hL' ▸ levelCrystal_map_smul ρ B hE n M c) A)).trans (stepSheaf_map_sectionScalar hH 𝒜 F hL _ c)

/-- **Functors through the Satake category keep multiplication by scalars.** -/
theorem OneLabelFunctor.map_smul_of_satake {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {G : OneLabelFunctor C (indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
    {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {B : HopfAlgebra.BorelTorus k H Λ}
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y K (c : k), (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
    {hP : ∀ N M, ρ.IsSatakeModule B N M → ρ.IsSatakeModule B (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {L : LatticeCrystals ρ (P := ρ.IsSatakeModule B)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    (hL' : L.crystal = levelCrystal ρ B E) (S : C ⥤ ρ.SatakeCategory B) [S.Additive] [S.Linear k]
    (hG : G.toFunctor = S ⋙ L.toCrystals (BasedFunctor.id (loopPrestack k H _).toBasedCategory)
      0 1 k ⋙ stepSheaf hH 𝒜 F hL) (V : C) (c : k) :
    G.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c := by
  rw [hG]
  exact (congrArg (L.toCrystals _ 0 1 k ⋙ stepSheaf hH 𝒜 F hL).map ((S.map_smul c _).trans
    (congrArg (c • ·) (S.map_id V)))).trans (stepSheaf_map_smul hH 𝒜 F hL hE hL' _ c)

end SatakeTheory
