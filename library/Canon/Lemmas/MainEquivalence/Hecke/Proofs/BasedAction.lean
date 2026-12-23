import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreValues

/-!
# Hecke colours over a family of bundles

A Hecke colour acts on half-twisted crystals on bundles with labelled points of the curve.  Over a
family of such bundles this is a functor of sheaves with a kernel: the sheaf of the colour on the
modifications of the bundles of the family.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_basedAction_iso`: the action over a family of bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s n : ℕ} {e : Fin (n + 1) → Fin s}

/-- **The action of a Hecke colour over a family of bundles** has the kernel of the colour. -/
theorem nonempty_basedAction_iso
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) {D : SSet.{u + 1}} [Quasicategory D]
    {M N : D ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))}
    (h : IsAction χ hχ e (SSet.const c₀ : D ⟶ _) (M ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s))
    {U P : ClassicalPrestack k} {t : U.toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory}
    {c : P.toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    {f g : P.toBasedCategory ⥤ᵇ U.toBasedCategory} (α : c.comp (labelsFirst L e) ⟶ f.comp t)
    {β : c.comp (labelsLast L e) ⟶ g.comp t} (hβ : IsPointEquivalence (pairLift c g β))
    {Φ : sheafColours U.deRham ⥤ sheafColours U.deRham}
    (hΦ : HasKernel (deRhamMap f) (deRhamMap g) ((colourPullback (deRhamMap c)).obj
      ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))) Φ) :
    Nonempty (((hoFunctor.map N).toFunctor ⋙ tupleColours L s) ⋙ colourPullback (deRhamMap t) ≅
      (((hoFunctor.map M).toFunctor ⋙ tupleColours L s) ⋙ colourPullback (deRhamMap t)) ⋙ Φ) := by
  obtain ⟨η, hη⟩ := exists_naturalArrow_of_isAction hG hv₀ hL hA hU hc₀ h
  exact hΦ.nonempty_family_iso α hβ (isUniversallyLeftAdjointable_labelsLast hG
    (hU (labelsChain.{u} e) (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))) hη

end SatakeTheory.MainEquivalence

end
