import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.OrbitCrystals
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Crystals of lattices that are invertible on an orbit

The intersection cohomology module of the orbit of a dominant cocharacter gives a crystal on the
lattices that lives on the Schubert variety and is invertible on the orbit.

## Main result

* `SatakeTheory.MainEquivalence.exists_isOrbitCrystal`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback
  isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory (vanishesOff_hoObj_iff)
open LanglandsSpectral (toSheafColours)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet (hoObj)
open SatakeTheory.CoarseFunctor (hoPull unitObject)
open SatakeTheory.OneLabel (ambientSmooth levelDegree)

namespace SatakeTheory.MainEquivalence

/-- The shifts of the structure sheaf are invertible. -/
theorem isUnit_toSkeleton_of_iso_shift {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {n : ℤ}
    {M : StableHomotopy (isStableCategory_qcoh Y)} (h : Nonempty (M ≅ (unitObject Y)⟦n⟧)) :
    IsUnit (toSkeleton ((toSheafColours Y).obj M)) := by
  obtain ⟨y, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective M
  let := InfinityCat.suspensionHasShift (isStableCategory_qcoh Y)
  exact isUnit_sheafClass_of_isShift ((InfinityCat.isShift_iff (InfinityCat.suspensionShiftIso _)
    (isStableCategory_qcoh Y) n _ y).2 ⟨h.some.symm⟩)

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H) {P : BorelTorus k H Λ}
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
  (hρ : IsSelfDual ρ)

include hH hE hloc hpull hE₀ hρ

/-- **Crystals that are invertible on an orbit**: on the lattices of a high level the crystal of the
intersection cohomology module of a dominant cocharacter `μ` lives on the Schubert variety of `μ`
and is invertible on the orbit. -/
theorem exists_isOrbitCrystal {μ : Λ →+ ℤ} (hμ : P.IsDominant μ) : ∃ N₀, ∀ N ≥ N₀,
    ρ.IsBounded N (P.loopPoint μ) ∧ ∃ I : DModule (ambientSmooth ρ N).obj,
      ρ.IsIntersectionCohomology P N μ I.obj ∧
        ∀ {l : Λ →+ ℤ}, P.arcOrbit l = P.arcOrbit μ → IsOrbitCrystal (ρ := ρ) (N := N) P l
          ((E (ambientSmooth ρ N)).obj ((singleFunctor _ (levelDegree ρ N)).obj I)) := by
  obtain ⟨N₀, hN₀⟩ := ρ.exists_isBounded (P.loopPoint μ)
  refine ⟨N₀, fun N hN => ⟨hN₀.mono hN, ?_⟩⟩
  obtain ⟨M, hM⟩ := ρ.exists_isIntersectionCohomology hH P hμ (hN₀.mono hN)
  let I : DModule (ambientSmooth ρ N).obj := ⟨M, isQuasicoherent_of_isHolonomic hM.2.1⟩
  refine ⟨I, hM, fun {l} hl => ?_⟩
  have hv : ρ.schubertVariety P N l = ρ.schubertVariety P N μ := by
    simp only [MatrixRealisation.schubertVariety, MatrixRealisation.schubertPoints, hl]
  have hc : ρ.schubertCell P N l = ρ.schubertCell P N μ := by
    simp only [MatrixRealisation.schubertCell, hv, hl]
  refine ⟨?_, fun {B} _ v h => ?_⟩
  · rw [hv]
    obtain ⟨F, hF⟩ := SSet.Truncated.HomotopyCategory.mk_surjective
      ((E (ambientSmooth ρ N)).obj ((singleFunctor _ (levelDegree ρ N)).obj I))
    rw [← hF]
    exact (vanishesOff_hoObj_iff F).2 fun _ _ _ _ hp n =>
      ((hE (ambientSmooth ρ N)).vanishesOn_single (eqToIso hF.symm) hM.2.2.1).homologyVanishes
        (hp.trans (Set.compl_subset_compl.2 (closure_minimal Set.sdiff_subset isClosed_closure))) n
  · have : IsReduced (testScheme B).left := inferInstanceAs (IsReduced (Spec (.of B)))
    exact isUnit_toSkeleton_of_iso_shift
      (nonempty_hoPull_intersectionCohomology_iso hH hE hloc hpull hE₀ hρ hμ (M := I) hM v (hc ▸ h))

end SatakeTheory.MainEquivalence

end
