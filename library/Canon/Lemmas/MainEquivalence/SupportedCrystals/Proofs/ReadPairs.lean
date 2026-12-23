import Canon.Lemmas.MainEquivalence.Families.Proofs.VanishingInputs
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow

/-!
# The tensor product of a colour and a crystal at chains

A Hecke colour acts on a half-twisted crystal on bundles with a root and points.  On the chains of
this action their tensor product vanishes where the colour does, and where the crystal does at the
first bundle.

## Main results

* `MainEquivalence.vanishesAt_of_read_pair`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat DerivedGeometry ClassicalLanglands SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory SatakeTheory.ModuleFibre
  SatakeTheory.Tori SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (sheafClass)
open InfinityCat.Operators (IsUniversalArrow selection)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {n s : ℕ}
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The tensor product of a colour and a crystal vanishes** at the chains by which the colour acts
where the colour or the crystal at the first bundle does. -/
theorem vanishesAt_of_read_pair {x : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋0⦌}
    {s₀ : partPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s)) ⟶
      moduleFamily k}
    {hs₀ : IsCorrespondenceSection (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (besideLabels.{u} n s)) s₀}
    (h : (globalAutomorphicFamily χ hχ).ι.app _ x =
      (⟨ComposableArrows.mk₀ (besideLabels.{u} n s), s₀, hs₀⟩ : CorrespondenceSimplex _ _ _ _))
    (hV : toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (tuplePart (colourPosition.{u} n s)) ≫ s₀ = labelsValue χ hχ hv₀ s)
    {M₀ : (Prestack.QCoh (rootedTuples L s).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM₀ : toPoints (globalOperations χ hχ) (ComposableArrows.mk₀ (besideLabels.{u} n s))
      (tuplePart (modulePlace.{u} n s)) ≫ s₀ =
        operationMap hG (startFunctor L (identityOperation (besideLabels.{u} n s))) ≫
          Prestack.sectionMap _ M₀) {e : Fin (n + 1) → Fin s}
    (hx : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj (HomotopyCategory.mk x) =
      besideLabels.{u} n s)
    {M : sheafColours (imagedPrestack (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        (ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))).deRham}
    {m : ((ImagedReadings.ofFamily (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG) (F := 𝟭 _) (isPullback_globalChains χ hχ)
        rfl hA (globalAutomorphicFamily χ hχ).ι rfl).read
          (ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))).obj
            ⟨RootTuple.inputs _, HomotopyCategory.mk x, hx⟩ ⟶ ((valueColours _).obj M).1}
    (hm : IsUniversalArrow (valuePositions _) m) (h₀ : ∀ i, selection m i ≠ none)
    {y : (imagedPrestack (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG)
        (ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))).obj}
    {z : (labelsActionFibre L e).obj}
    (g : (forgetImages (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) _).obj y ⟶ (chainInclusion hG _).obj z)
    (hz : VanishesAt (sheafClass (labelsChainSheaf hG e hv₀)) z ∨
      VanishesAt (sheafClass M₀) ((labelsFirst L e).obj z)) : VanishesAt (toSkeleton M) y := by
  have key := fun r N hN hy => vanishesAt_of_read_input (isPullback_globalChains χ hχ)
    (leftFibrations_globalPoints hG) hA (globalAutomorphicFamily χ hχ).ι rfl
    (ρ := ModuleOperation.toOperation.obj (mapOperation (colourAction.{u + 1} n e)))
    hs₀ h (r := r) (positionsMap_labelsAction.{u} e r) (N := N) hN hx hm h₀ (y := y) hy
  obtain hz | hz := hz
  · rw [sheafClass_labelsChainSheaf, vanishesAt_pullbackClass_iff] at hz
    exact key (colourPosition.{u} n s) (labelsSheaf hG hv₀ s)
      ((sectionMap_labelsSheaf hG hv₀ s).trans ((labelsSpaceIso hG n s).hom ≫= hV.symm))
      (hz.of_hom ((labelsTransport hG e).map g))
  · obtain ⟨β⟩ := nonempty_start_hom hG e
    have hz := (congrArg (VanishesAt · z) (pullbackClass_between β M₀)).mpr
      ((vanishesAt_pullbackClass_iff (labelsFirst L e)).2 hz)
    rw [vanishesAt_pullbackClass_iff, vanishesAt_pullbackClass_iff] at hz
    exact key (modulePlace.{u} n s) (chainCrystal hG (besideLabels.{u} n s) M₀)
      ((sectionMap_chainCrystal hG (Y := besideLabels.{u} n s) M₀).trans
        ((chainSpaceIso hG (identityOperation (besideLabels.{u} n s))).hom ≫= hM₀.symm))
      (hz.of_hom ((chainTransport hG (toStart (colourAction.{u + 1} n e))).map g))

end MainEquivalence

end
