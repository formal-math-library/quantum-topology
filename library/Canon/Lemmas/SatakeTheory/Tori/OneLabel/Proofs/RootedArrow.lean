import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusTrivial
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionValues
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ProductArrow

/-!
# The universal arrow of an action on the chains on the curve

Let one Hecke colour with one label act on a module with labels.  On the chains with roots on the
curve over the action there is a D-module with an arrow universal to pullback of the result from the
last bundle.  It is the product of the D-module of the colour with the pullback of the module from
the first bundle, and the sign of the root at the start fixes it.

## Main results

* `SatakeTheory.Tori.actionFibre`, `SatakeTheory.Tori.firstTuple`, `SatakeTheory.Tori.lastTuple`,
  `SatakeTheory.Tori.chainColour`: the chains, their bundles at the two ends and their colour.
* `SatakeTheory.Tori.hasProductArrow_of_isUniversalGlobalEdge`: the arrow.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq)
open DerivedGeometry.Prestack (sheafPullback pullbackClass sheafClass qcohHo)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

/-- **Universal arrows of products between equivalent prestacks.** -/
theorem hasProductArrow_of_between {k : Type u} [Field k] [CharZero k]
    {W V A B : ClassicalPrestack k} {F G : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {I : W.toBasedCategory ⥤ᵇ A.toBasedCategory} {T : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {J : B.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : F ⟶ I.comp (T.comp J))
    (hI : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq I R)).IsEquivalence)
    (hJ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq J R)).IsEquivalence)
    {P : (Prestack.QCoh A.deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (Prestack.QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
    {N' : (Prestack.QCoh B.deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : N' = (Prestack.underlyingPullback (deRhamMap J)).app _ N)
    {η : hoObj P ⟶ (sheafPullback (deRhamMap T)).obj (hoObj N')}
    (hη : (sheafPullback (deRhamMap T)).IsUniversalArrowTo η)
    [Quasicategory (Prestack.QCoh A.deRham : SSet.{u + 1})] {z : A.baseCenter} {z' : W.baseCenter}
    (hz : ∀ a, I.map (z'.1.app a) = z.1.app (I.obj a)) (hP : (A.hoCentre z).app (hoObj P) = 𝟙 _)
    {K : (Prestack.QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
    {M : (Prestack.QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
    {a b : Prestack.SheafClasses A.deRham} (h : sheafClass P = a * b)
    (ha : pullbackClass (deRhamMap I) a = sheafClass K)
    (hb : pullbackClass (deRhamMap I) b = pullbackClass (deRhamMap G) (sheafClass M)) :
    HasProductArrow z' G F K M N := by
  have := Prestack.quasicategory_qcoh W.deRham
  subst hN
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_between α hI hJ (N := hoObj N) hη
  refine ⟨(Prestack.underlyingPullback (deRhamMap I)).app _ P, η', hη', ?_,
    by rw [← Prestack.pullbackClass_sheafClass, h, map_mul, ha, hb]⟩
  refine (sheafPullback_map_hoCentre_app I _ _ hz (hoObj P)).symm.trans ?_
  rw [hP]
  exact CategoryTheory.Functor.map_id _ _

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  {v : partPoints (globalOperations χ hχ) (actionChain.{u} e) ⟶ moduleFamily k}
  (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
    (moduleFamilyProj k) (actionChain.{u} e) v)

section Chains

variable (L) (e)

/-- The chains with roots on the curve over the action of a colour. -/
abbrev actionFibre : ClassicalPrestack k :=
  rootedCurveFibre L (mapOperation (colourAction.{u + 1} 0 e))

/-- Their first bundle with its root and the tuple of points. -/
abbrev firstTuple : (actionFibre L e).toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory :=
  cutTuple L (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e)))

/-- Their last bundle with its root and the tuple of points. -/
abbrev lastTuple : (actionFibre L e).toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory :=
  cutTuple L (finish (mapOperation (colourAction.{u + 1} 0 e)))

variable {L}

/-- Their colour. -/
abbrev chainColour : (actionFibre L e).toBasedCategory ⥤ᵇ (colourFibre hG s).toBasedCategory :=
  (chainInclusion hG (mapOperation (colourAction.{u + 1} 0 e))).comp (colourTransport hG e)

variable {e} in
/-- The D-module of a colour on the chains over its action. -/
def chainSheaf : (Prestack.QCoh (actionFibre L e).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (Prestack.underlyingPullback (deRhamMap (chainColour hG e))).app _ (colourSheaf hG hv₀ s)

/-- Its class. -/
theorem sheafClass_chainSheaf : sheafClass (chainSheaf hG hv₀ (e := e)) =
    pullbackClass (deRhamMap (chainColour hG e)) (sheafClass (colourSheaf hG hv₀ s)) :=
  (Prestack.pullbackClass_sheafClass _ _).symm

end Chains

/-- **The universal arrow of an action** on the chains with roots on the curve. -/
theorem hasProductArrow_of_isUniversalGlobalEdge (hu : IsUniversalGlobalEdge χ hχ ⟨_, v, hv⟩)
    (hcurve : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩))
    (hcolour : IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩)))
    (hV : toPoints (globalOperations χ hχ) (actionChain.{u} e)
      (inputPart (actingPosition.{u} s)) ≫ v = actingValue χ hχ hv₀ s)
    {M N : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : toPoints (globalOperations χ hχ) (actionChain.{u} e)
      (inputPart (besidePosition.{u} s)) ≫ v =
        operationMap hG (startFunctor L (identityOperation (besideColour.{u} s))) ≫
          Prestack.sectionMap _ M)
    (hN : toPoints (globalOperations χ hχ) (actionChain.{u} e)
      (endPart (ModuleOperation.modulePosition (moduleObject.{u + 1} s))) ≫ v =
        operationMap hG (startFunctor L (identityOperation (moduleObject.{u + 1} s))) ≫
          Prestack.sectionMap _ N) :
    HasProductArrow (startCentre L _) (firstTuple L e) (lastTuple L e) (chainSheaf hG hv₀) M N := by
  have := Prestack.quasicategory_qcoh
    (chainFibre hG (mapOperation (colourAction.{u + 1} 0 e))).deRham
  obtain ⟨m, η, hη, hm, hc⟩ := exists_chainArrow hG hv hcurve hcolour hu
  obtain ⟨α⟩ := nonempty_finish_hom hG e
  obtain ⟨β⟩ := nonempty_start_hom hG e
  refine hasProductArrow_of_between α
    (fun R _ => isEquivalence_fiber_curveInclusion χ hχ _
      (existsUnique_factor_of_leftFibrations hG) _ R)
    (fun R _ => isEquivalence_fibre_curveProjection_comp χ hχ _
      (existsUnique_factor_of_leftFibrations hG) _ _ R
        (isEquivalence_fibre_startFunctor (isIdle_identityOperation _) L R))
    (fibreSheaf_endPart hG hv hN) hη (chainInclusion_map_startCentre hG _) hm hc ?_ ?_
  · rw [inputClass_acting hG hv₀ hv hV, sheafClass_chainSheaf, pullbackClass_deRhamMap_comp]
  · exact (congrArg _ (inputClass_beside hG hv hM)).trans (pullbackClass_between β M)

end SatakeTheory.Tori

end
