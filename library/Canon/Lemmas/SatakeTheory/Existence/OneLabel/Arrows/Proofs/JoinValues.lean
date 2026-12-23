import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.LeafCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.PointReadings
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.UniversalEvaluations
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopScalars
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata

/-!
# Arrows over the join of steps are maps on test chains

An arrow of half-twisted sheaves on the local Hecke spaces over the join of steps is an arrow
between their values on test chains.

## Main definitions and results

* `SatakeTheory.negatedAtInputs_of_ofOutputSections`: half-twisted sheaves at an output.
* `SatakeTheory.PlacedSteps.joinAll`: the join of all steps.
* `SatakeTheory.existsUnique_evaluate`: **the arrows are those between the values.**
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet ClassicalLanglands HopfAlgebra InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory
open DerivedGeometry.ClassicalPrestack (hoCentre_app_eq_neg_iff)
open LanglandsTheory.UnitAssociative (steps spaceOperations spaceAlgebras)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.LocalHecke (localFibre colourIdentity localSpaceIso localMap colourCentre_mul_self)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (toOperad joinPlaced)

namespace SatakeTheory

namespace PlacedSteps

variable (n : ℕ)

/-- All steps. -/
def allSteps : PlacedSteps.{w} (n + 1) := ⟨n + 1, (OrderIso.refl _).toOrderEmbedding⟩

/-- The step from the start to the end. -/
def wholeStep : PlacedSteps.{w} (n + 1) :=
  (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding).tgt

/-- The join of all steps. -/
def joinAll : allSteps.{w} n ⟶ wholeStep n :=
  (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding).hom

/-- The join of all steps is the join of their tuples. -/
theorem mk₁_convolveSteps : ComposableArrows.mk₁ (convolveSteps.{w} n) =
    ComposableArrows.mk₁ (joinAll n) ⋙ toOperad (n + 1) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end PlacedSteps

open SatakeTheory.PlacedSteps (allSteps wholeStep joinAll)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Output

attribute [local instance] preadditiveCrystals

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Z.index.card} (hr : ∀ s, s = r)

/-- **Half-twisted sheaves of sections along an output** are negated at it. -/
theorem negatedAtInputs_of_ofOutputSections
    {y : (outputSections (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
      (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) r : SSet.{u + 1}) _⦋0⦌}
    (hy : IsHalfTwisted ((ofOutputSections (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k) (σ := ComposableArrows.mk₁ f) hr).app _ y))
    {N : (Prestack.QCoh (localFibre hL (colourIdentity Z r)).deRham : SSet.{u + 1}) _⦋0⦌} {hI}
    (hN : N.1 = (sectionsPullback (moduleFamilyProj k)
      (localSpaceIso hL (colourIdentity Z r)).hom hI).app _ y.1) :
    negatedAtInputs hL (colourIdentity Z r) (hoObj N) := by
  let I := localSpaceIso (k := k) (H := H) (X := X) hL (colourIdentity Z r)
  have hl : localMap hL (BasedFunctor.id _) ≫ I.hom =
      toOutputSpace (spaceOperations k H X) (σ := ComposableArrows.mk₁ f) r := by
    have h : localMap hL (BasedFunctor.id _) = I.inv :=
      (congrArg (I.inv ≫ ·) (Prestack.dgPointsMap_id _)).trans (Category.comp_id _)
    exact (congrArg (· ≫ I.hom) h).trans (I.inv_hom_id.trans (pullback.hom_ext
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
        ((Category.id_comp _).trans (pullback.lift_snd _ _ _).symm)))
  have h : ((ofColourCrystal hL hr).app _ N).1 = (ofOutputSections (spaceOperations k H X)
      (spaceAlgebras k H X) (moduleFamilyProj k) (σ := ComposableArrows.mk₁ f) hr).app _ y := by
    rw [ofColourCrystal_eq]
    exact ofSections_app_eq hr _ _ ((congrArg (localMap hL (BasedFunctor.id _) ≫ familyAt ·)
      hN).trans ((congrArg (_ ≫ ·) (familyAt_sectionsPullback _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ familyAt y.1) hl))))
  have key (hZ : (Z.colour r).isHecke = true) :=
    (hoCentre_app_eq_neg_iff _ _ (colourCentre_mul_self hL hZ) N).2
      ((isHalfTwisted_ofColourCrystal_iff hL hr N).1 (h ▸ hy) hZ)
  rintro ⟨a, ha, -⟩
  obtain rfl : r = a := (hr a).symm
  exact key ha

end Output

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {n : ℕ} [SSet.Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} (V : (testChainPoints hH 𝒜 F n).Evaluation hq)
  {A B : HomotopyCategory ((SSet.truncation 2).obj (localHeckeSheaves k H X))}

/-- **Arrows over the join of steps between half-twisted sheaves** are arrows between their values
on test chains. -/
theorem existsUnique_evaluate
    (hA : (indexFunctor (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k))).obj A = steps (n + 1))
    (hB : (indexFunctor (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k))).obj B = steps 1)
    (hA' : halfTwisted k H X A) (hB' : halfTwisted k H X B)
    {g : V.functor.obj ⟨allSteps n, A, hA⟩ ⟶ V.functor.obj ⟨wholeStep n, B, hB⟩}
    (hg : (sectionsIndex _ _).IsHomLift
      (FactorisationOperad.toFinPtd.map (convolveSteps.{u + 1} n)) g) :
    ∃! φ : A ⟶ B, ∃ h : Functor.IsHomLift _ (convolveSteps.{u + 1} n) φ,
      V.functor.map ⟨joinAll n, φ, h⟩ = g := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hp := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have : InnerFibration (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k)) := hp.1
  have : Quasicategory (correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective A
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective B
  obtain ⟨⟨τ, s, hs⟩, hz, hτ, he⟩ := hp.2 z (ComposableArrows.mk₁ (convolveSteps.{u + 1} n))
    (ComposableArrows.ext₀ hA.symm)
  obtain rfl : τ = ComposableArrows.mk₁ (convolveSteps.{u + 1} n) := hτ
  let r : Fin (FactorisationOperad.toFinPtd.obj
    ((ComposableArrows.mk₁ (convolveSteps.{u + 1} n)).obj 1)).card := (0 : Fin 1)
  have hr : ∀ i, i = r := fun i => Subsingleton.elim (α := Fin 1) i r
  obtain ⟨y, rfl⟩ := exists_ofOutputSections_eq (ω := spaceOperations k H X)
    (β := spaceAlgebras k H X) (p := moduleFamilyProj k) hr (z := b) hB
  let e : Edge z ((ofOutputSections _ _ _ hr).app _ (outputValue r hs)) :=
    Edge.mk ⟨_, s, hs⟩ hz (ofOutputSections_outputValue hr hs).symm
  have hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1
      ⟨ComposableArrows.mk₁ (convolveSteps.{u + 1} n), s, hs⟩) := hz ▸ hA'
  exact existsUnique_evaluation_map (D := toOperad.{u + 1} (n + 1)) (g₀ := joinAll n)
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    (isPullback_localChains k H X) (leftFibrations_localPoints hL) V
    (PlacedSteps.mk₁_convolveSteps n) hs hr (fun _ => rfl)
    (isUniversalLocalEdge_of_isCoCartesianEdge hH he r) (const_comp_testChainPoints hH 𝒜 F hL n
      (joinPlaced (OrderIso.refl (Fin (n + 2))).toOrderEmbedding)).symm (y := y)
    (fun hN _ θ hθ hθ' => bijective_map_testRoots hH 𝒜 F hL n
      (LocalHecke.negatedAtInputs_of_startTuple hL hs hx r θ hθ hθ')
      (LocalHecke.negatedAtInputs_transport hL (r := r) (f := convolveSteps.{u + 1} n)
        (negatedAtInputs_of_ofOutputSections hL hr hB' hN))) e rfl hA
    (IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e) he _ rfl) hB hg

end SatakeTheory

end
