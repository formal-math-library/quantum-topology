import Canon.Lemmas.LanglandsSatake.Weight.ComponentTopology
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.StratumCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual

/-!
# The crystals of intersection cohomology on the open orbit

Let `κ` be a dominant cocharacter.  The crystal of the intersection cohomology module of `κ` on the
lattices of one level becomes, along maps with values in the orbit of `κ`, the crystal of functions
in the degree `⟨2ρ, κ⟩`.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_hoPull_intersectionCohomology_iso`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet (hoObj)
open SatakeTheory.CoarseFunctor (hoPull unitObject)
open SatakeTheory.OneLabel (ambientSmooth levelDegree)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ) {κ : X →+ ℤ} (hκ : P.IsDominant κ) {N : ℕ}
  {M : DModule (ambientSmooth ρ N).obj} (hM : ρ.IsIntersectionCohomology P N κ M.obj)
  {S : Over (Spec (CommRingCat.of k))} [IsReduced S.left] (f : S ⟶ (ambientSmooth ρ N).obj)
  (hf : Set.range f.left ⊆ ρ.schubertCell P N κ)

include hH hE hloc hpull hE₀ hρ hκ hM hf

/-- **Intersection cohomology on the open orbit** is the functions in the degree `⟨2ρ, κ⟩`. -/
theorem nonempty_hoPull_intersectionCohomology_iso :
    Nonempty ((hoPull ((schemeDeRham k).map f)).obj
        ((E (ambientSmooth ρ N)).obj ((singleFunctor _ (levelDegree ρ N)).obj M)) ≅
      (unitObject (schemePrestack S).deRham)⟦-(κ P.twoRho)⟧) := by
  have := hH.1
  have hne := (ρ.schubertPoints_nonempty_iff P).2 hM.1
  obtain ⟨d, hd, hle⟩ := exists_le_topologicalKrullDim_schubertCell hH P ρ hne hκ
  have hdim : topologicalKrullDim (ρ.schubertCell P N κ) = d :=
    le_antisymm ((Topology.IsEmbedding.inclusion (Set.sdiff_subset :
      ρ.schubertCell P N κ ⊆ ρ.schubertVariety P N κ)).isInducing.topologicalKrullDim_le.trans
        (ρ.topologicalKrullDim_schubertVariety_le hH P hκ hne hd)) hle
  rw [← hd]
  refine nonempty_hoPull_intermediate_iso hE hloc hpull hE₀ (d := d) (d' := levelDegree ρ N)
    (add_comm _ _) (ρ.isLocallyClosed_schubertCell P κ)
    (ρ.isIrreducible_schubertCell hH P hκ hM.1) hM.2 hdim (fun x hx => ?_) f hf
  have h := hρ.schubertVariety_subset_dimensionLocus κ hx.1
  rwa [Finset.sum_congr rfl fun j _ => mul_pow N (ρ.size j) 2, ← Finset.mul_sum] at h

end SatakeTheory.MainEquivalence

end
