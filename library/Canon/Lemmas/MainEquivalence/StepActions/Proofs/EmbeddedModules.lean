import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedFunctors
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LanglandsModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationAtPoint

/-!
# Functors on crystals at a point of the curve

Half-twisted crystals on the bundles are modules with one label at a point of the curve.  A map of
families that keeps colours takes them to sheaves on local systems with a point.  At the point of
the curve, these are the values of the functor on crystals without labels.

## Main results

* `SatakeTheory.MainEquivalence.PointEmbedding.exists_comp_module`: crystals at a point.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} (hS : IsSatakeMap P Pd η S)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
  (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
    IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
  (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
  (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
    (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG) (pullback.fst _ _ ≫ pullback.snd _ S))
  (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j))

include hH hj hi hcc hcolim hcol hF in
/-- **Functors on crystals at a point**, with their values at the point. -/
theorem PointEmbedding.exists_comp_module (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (E : PointEmbedding L z) :
    ∃ (S₁ : HoHalfTwisted L ⥤ ColoursQCoh hm (localSystemsWithTuples X BG (Labels.{u} 0)))
      (e : (E.functor ⋙ labelledModules hS.1 hC 1) ⋙ mapHo (Φ ≫ pullback.fst _ _) ≅
        S₁ ⋙ (spectralReading x₀ BG hm).module 1),
      (∀ a, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (e.hom.app a)) ∧
      Nonempty (StableHomotopy.map _ (isStableCategory_qcoh _) c ⋙ toColours hm _ ≅
        S₁ ⋙ pullbackColourMap hm (atPoint (localSystems X BG) z)) := by
  obtain ⟨c₁, h, e, he⟩ := exists_labelledModules_comp_iso hH hS.1 hj hi hΦ hcc hcolim hcol hF
    (leftFibrations_chains (X := X) hH).1 hC
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) hm x₀ 0
  obtain ⟨γ⟩ := E.nonempty_labelled_iso (hS := hS) hH h (s := atPoint (localSystems X BG) z)
    (prod.lift_fst _ _) (prod.lift_snd _ _)
  exact ⟨E.functor ⋙ StableHomotopy.map _ _ c₁ ⋙ toColours hm _, Functor.isoWhiskerLeft E.functor e,
    fun a => he _, ⟨Functor.isoWhiskerRight γ (toColours hm _) ≪≫
      Functor.isoWhiskerLeft (E.functor ⋙ StableHomotopy.map _ _ c₁) (toColoursPull hm _)⟩⟩

end SatakeTheory.MainEquivalence

end
