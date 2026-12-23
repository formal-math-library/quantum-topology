import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ColourCoordinates
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GlobalData
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KeptValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps

/-!
# Values of sheaves on chains with a datum

CoCartesian edges of sheaves on chains with a datum have universal values, and those of half-twisted
sheaves pull back to such edges.  An edge of sheaves on chains of Hecke actions with a datum has
universal values as soon as it has them at the colours and at the module.

## Main results

* `MainEquivalence.isUniversalEdge_datumSheaves`
* `MainEquivalence.isCoCartesianEdge_fromChains_ι`
* `MainEquivalence.isUniversalEdge_globalDatumSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
  HopfAlgebra ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.ModuleOperation
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory CartesianMonoidalCategory

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)

include hH

section Local

variable {M : SSet.{u + 1}} {g : M ⟶ (automorphicPoints k H X).left} (hg : IsChainDatum g)

include hg

/-- **CoCartesian edges of sheaves on chains with a datum have universal values.** -/
theorem isUniversalEdge_datumSheaves {e : (datumSheaves g) _⦋1⦌}
    (he : IsCoCartesianEdge (datumSheaves.proj g) e) :
    IsUniversalEdge (pullback.fst _ _ ≫ g ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (g ≫ automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        e := by
  have hL := leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1
  have hM := hg.leftFibrations_lift (leftFibrations_chains (X := X) hH).1
  let σ : ComposableArrows FactorisationOperad.{u + 1} 1 := e.1
  have hc : ∀ c, KeepsFrames ((SubOperation.toOperation σ).map (pushHom c)) := fun c =>
    keepsFrames_of_post_eq_id _ (σ.map_id 1)
  exact SatakeTheory.isUniversalEdge_of_isCoCartesianEdge (leftFibrations_dgLift hM)
    (hasUniversalPushes_of_isConstantOver rfl rfl hL hM hg.leftFibrations
      (hasAdjointablePush_of_reductive hH e.1) fun c => hg.isConstantOver (hc c)) he

/-- CoCartesian edges of half-twisted sheaves pull back to such edges. -/
theorem isCoCartesianEdge_fromChains_ι {e : (automorphicFamily k H X : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (automorphicFamily.proj k H X) e) :
    IsCoCartesianEdge (datumSheaves.proj g)
      (((automorphicFamily k H X).ι ≫ datumSheaves.fromChains g).app _ e) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA := isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  refine hg.isCoCartesianEdge_fromChains hH ?_
  refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge
      (leftFibrations_dgLift (leftFibrations_localPoints (leftFibrations_chains hH).1))
        (isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH
          ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).1 he))))

end Local

section Global

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {M M₁ : SSet.{u + 1}} {g : M ⟶ (globalAutomorphicPoints χ hχ).left}
  (hg : IsAlgebraDatum g (globalAutomorphicPoints.toAlgebras χ hχ))
  {g₁ : M₁ ⟶ (automorphicPoints k H X).left} (hg₁ : IsChainDatum g₁)
  {α : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (g₁ ≫ automorphicPoints.toOperation k H X) ⟶ M}
  (hα : IsPullback α (keptPointsMap HeckeActionOperad.algebraEmbedding.{u + 1} rfl) g
    (globalAutomorphicPoints.keptColour χ hχ))

include hg hg₁ in
/-- **An edge of sheaves on chains with a datum has universal values** when its restriction to
colours has them, its value at the module is universal, and there are no scalars. -/
theorem isUniversalEdge_globalDatumSheaves {e : (globalDatumSheaves g) _⦋1⦌}
    (hZ : (e.1.obj 1).scalars.card = 0)
    (hC : IsUniversalEdge (pullback.fst _ _ ≫ g₁ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (g₁ ≫ automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        ((globalDatumSheaves.keepColours α hα.w).app _ e))
    (hM : IsUniversalValue e.2.2 (LanglandsTheory.pushHom (π := toFinPtd) (σ := e.1)
      (modulePosition (e.1.obj 1))) (𝟙 _)) :
    IsUniversalEdge (globalDatumOperations g) (globalDatumAlgebras g) (moduleFamilyProj k) e := by
  have := quasicategory_dgAlgebra k
  intro (c : Fin (e.1.obj 1).positions)
  induction c using Fin.addCases with
  | left a =>
    exact isUniversalValue_of_keep algebraEmbedding (keptDatumDgPoints α hα.w)
      (keptDatumDgPoints_operations α hα.w) (pullback.lift_snd _ _ _)
      (isCoCartesianFamily_moduleFamilyProj k) (leftFibrations_dgLift (hg.leftFibrations_lift hH))
      (leftFibrations_dgLift (hg₁.leftFibrations_lift (leftFibrations_chains (X := X) hH).1))
      (isIso_keptPointsAt_keptDatumDgPoints hα) (hC a)
  | right b =>
    induction b using Fin.lastCases with
    | last => exact hM
    | cast r => exact (Fin.cast hZ r).elim0

end Global

end MainEquivalence

end
