import Canon.Lemmas.MainEquivalence.Isogeny.CoordinatePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateFamily
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GlobalData
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FamilyProducts
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples

/-!
# Direct images of sheaves on chains with a point of affine space

Pullback of sheaves from the chains of Hecke actions of a connected reductive group to the chains
with a point of affine space keeps coCartesian edges over the operators, and it has a right adjoint
over them when the sheaves on affine space have compact units.

## Main results

* `MainEquivalence.IsAlgebraDatum.isCoCartesianEdge_fromChains`
* `MainEquivalence.exists_adjunction_fromChains`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands
  LanglandsTheory LanglandsSpectral LanglandsTheory.Hecke
open DerivedGeometry.Prestack (dgPoints.algebra)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}

include hH

/-- **The sheaves on the global Hecke spaces** are a coCartesian fibration over the operators. -/
theorem isCoCartesianFibration_globalHeckeSheaves (χ : RatioFamily.{u, u + 1} L)
    (hχ : IsDetRatio χ) : IsCoCartesianFibration (correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k)) :=
  have hL := leftFibrations_globalPoints hH χ hχ
  have hG := (leftFibrations_chains hH).2 L χ hχ
  isCoCartesianFibration_of_isConstantOver (g := 𝟙 _) (Category.id_comp _) (Category.id_comp _) hL
    hL (MorphismProperty.rlp_of_isIso _ (𝟙 _)) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
    (fun _ _ _ t _ _ _ => isConstantAlong_id t) (hasAdjointablePush_globalPoints hH χ hχ)
    HeckeSteps.steps (fun _ _ f => HeckeSteps.multiplicativeClosure_steps f)
    fun _ hσ d => DisjointAction.hasChangedPosition_of_isStep hH χ hχ hG hσ d

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **Pullback to chains with a datum keeps coCartesian edges.** -/
theorem IsAlgebraDatum.isCoCartesianEdge_fromChains {M : SSet.{u + 1}}
    {g : M ⟶ (globalAutomorphicPoints χ hχ).left}
    (hg : IsAlgebraDatum g (globalAutomorphicPoints.toAlgebras χ hχ))
    {e : (globalHeckeSheaves χ hχ) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k)) e) :
    IsCoCartesianEdge (globalDatumSheaves.proj g) ((globalDatumSheaves.fromChains g).app _ e) := by
  have hL := leftFibrations_globalPoints hH χ hχ
  refine hg.isCoCartesianEdge_of_isUniversalEdge hH (isUniversalEdge_pullback rfl rfl hL
    (hg.leftFibrations_lift hH) hg.leftFibrations (isPullback_dgPointsOverMap _ _).flip _
    (pullback.lift_snd _ _ _) (hasAdjointablePush_globalPoints hH χ hχ e.1)
    (fun _ => hg.isConstantOver _) (isUniversalEdge_of_isCoCartesianEdge (leftFibrations_dgLift hL)
      (hasUniversalPushes_of_isConstantOver (g := 𝟙 _) (Category.id_comp _) (Category.id_comp _) hL
        hL (MorphismProperty.rlp_of_isIso _ (𝟙 _)) (hasAdjointablePush_globalPoints hH χ hχ e.1)
          fun _ _ t _ _ _ => isConstantAlong_id t) he))

/-- **Pullback to chains with a point of affine space has a right adjoint** over the operators. -/
theorem exists_adjunction_fromChains [SSet.Quasicategory (DGAlgebra k)] {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
    (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
    (hF : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (𝟙 (DGAlgebra k))
      (dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham)) :
    ∃ (hE : SSet.Quasicategory (globalHeckeSheaves χ hχ))
      (hE' : SSet.Quasicategory (coordinateFamily χ hχ n))
      (G : (⟨_, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hE⟩)
      (adj : InfinityCat.Adjunction (ObjectProperty.homMk
        (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G),
        adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
          (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom) := by
  have hg := isAlgebraDatum_globalCoordinateSpace χ hχ n
  obtain ⟨c, sq⟩ := exists_isPullback_coordinatePoint χ hχ α
  exact SatakeTheory.MainEquivalence.exists_adjunction_isOver_of_isPullback rfl rfl
    (leftFibrations_globalPoints hH χ hχ) (hg.leftFibrations_lift hH) sq hF
    (isCoCartesianFibration_globalHeckeSheaves hH χ hχ) (hg.isCoCartesianFibration hH)
    fun e he => hg.isCoCartesianEdge_fromChains hH he

end MainEquivalence

end
