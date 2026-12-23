import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.BoundedImage
import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.LanglandsStatement.Satake.SemisimpleLevel
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcAverages
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.BoundedCohomology
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance

/-!
# Averages of exponentials as complexes of D-modules

The average of an exponential over the jets is a bounded complex of quasi-coherent D-modules, is not
zero, and has finite sums of intersection cohomology modules as cohomology.

## Main results

* `SatakeTheory.exists_mapDerivedCategory_iso`: holonomic complexes are complexes of D-modules.
* `SatakeTheory.exists_average_complex`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement DerivedCategory
open ClassicalLanglands.ProperComparison LanglandsSatake
open SatakeTheory.OneLabel (ambientSmooth loopPointOver)

namespace SatakeTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **Holonomic complexes are complexes of quasi-coherent D-modules.** -/
theorem exists_mapDerivedCategory_iso {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (DModule X)]
    {W : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hW : holonomicComplexes X W) : ∃ K : DerivedCategory (DModule X),
      Nonempty ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj K ≅ W) := by
  have := hasExt_of_hasDerivedCategory (DModule X)
  have := hasExt_differentialOperatorSheaf X
  obtain ⟨K, ⟨e⟩⟩ := FurtherTheory.mem_essImage_bounded (isQuasicoherentDModule X).ι
    mapExtAddHom_bijective_dModule hW.1 fun i => ⟨⟨_, (hW.2 i).1.1⟩, ⟨Iso.refl _⟩⟩
  exact ⟨K.obj, ⟨e⟩⟩

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) {N n : ℕ}
  {l : X →+ ℤ} (hl : P.IsDominant l)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (𝓔 : ExponentialTwists Q)
  [HasDerivedCategory.{w'} (DModule (ambientSmooth ρ N).obj)]

include hH hdec hl

/-- **The average of an exponential as a complex of D-modules.** -/
theorem exists_average_complex {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k n))}
    (hu : PositiveGradedBialgebra.IsUniversalArc P.radicalGrading l u)
    (hx : OneLabel.HasLevel ρ N (P.movedArc l 0 u)) (F : affineAlgebra k n) :
    ∃ K : DerivedCategory (DModule (ambientSmooth ρ N).obj), ¬ IsZero K ∧
      TStructure.t.bounded K ∧ (∀ i, ∃ (r : ℕ) (ν : Fin r → X →+ ℤ)
        (I : Fin r → DModule (ambientSmooth ρ N).obj),
        (∀ j, P.IsDominant (ν j) ∧ ρ.IsIntersectionCohomology P N (ν j) (I j).obj) ∧
          Nonempty ((homologyFunctor _ i).obj K ≅ ⨁ I)) ∧
      Nonempty ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj K ≅
        ((jetAverage Q (loopPointOver hx)).obj ((𝓔.twist _ (algebraFunction F)).obj
          ((Q.holPull (toPoint _)).obj holUnit))).obj) := by
  let A := (jetAverage Q (loopPointOver hx)).obj ((𝓔.twist _ (algebraFunction F)).obj
    ((Q.holPull (toPoint _)).obj holUnit))
  let ι := (isQuasicoherentDModule (ambientSmooth ρ N).obj).ι
  have : IsDomain H := isDomain_of_connectedSpace k H
  have : Smooth (ambientSmooth ρ N).obj.hom := (ambientSmooth ρ N).property.1
  have : IsSeparated (ambientSmooth ρ N).obj.hom := (ambientSmooth ρ N).property.2.1
  have : QuasiCompact (ambientSmooth ρ N).obj.hom := (ambientSmooth ρ N).property.2.2
  obtain ⟨K, ⟨e⟩⟩ := exists_mapDerivedCategory_iso A.property
  have hK := boundedHomologyIn_of_mapDerivedCategory ι
    ((holonomicComplexes _).prop_of_iso e.symm A.property)
  refine ⟨K, fun h => ?_, hK.1, fun i => ?_, ⟨e⟩⟩
  · exact not_isZero_jetAverage_exponential hH hl 𝓔 hu hx F
      (IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        ((ι.mapDerivedCategory.map_isZero h).of_iso e.symm))
  · obtain ⟨r, ν, S, b, hS, hb, ⟨hb'⟩⟩ := hdec N _ (isSatakeModule_jetAverage Q P hH hx
      ((𝓔.twist _ (algebraFunction F)).obj ((Q.holPull (toPoint _)).obj holUnit)) i)
    choose h h' using fun j => (hS j).2.isSimpleDModule hH P ρ (hS j).1
    let I (j : Fin r) : DModule (ambientSmooth ρ N).obj := ⟨S j, h j⟩
    exact ⟨r, ν, I, hS, ⟨ι.preimageIso (((ι.mapDerivedHomologyIso i).app K).symm ≪≫
      (homologyFunctor _ i).mapIso e ≪≫ eqToIso hb.symm ≪≫ biproduct.uniqueUpToIso S hb' ≪≫
        (ι.mapBiproduct I).symm)⟩⟩

end SatakeTheory

end
