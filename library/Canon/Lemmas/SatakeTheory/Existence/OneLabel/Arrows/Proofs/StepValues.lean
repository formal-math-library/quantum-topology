import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.PointReadings
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.StepLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopScalars
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves

/-!
# Values of half-twisted sheaves over one step

The half-twisted sheaf over one step of a crystal on pairs of loops has the pullback of the crystal
as its value on test chains.

## Main definitions and results

* `SatakeTheory.placedSheaf`: the sheaf over the step between two places.
* `SatakeTheory.nonempty_placedSheaf_iso`: its value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.Sections SSet
open LanglandsTheory.UnitAssociative (steps spaceOperations spaceAlgebras)
open SSet.Truncated (mapHomotopyCategory)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localMap fibreMap_algebra fibreSpaceIso_hom_fibreMap)
open SatakeTheory.PlacedSteps (toOperad PlacedOperation)

namespace SatakeTheory

section Sections

variable {k : Type u} [Field k] [CharZero k] {J O : Type (u + 1)} [Category.{0} J] [Category.{0} O]
  {D : J ⥤ O} {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {Y Z : Prestack k} {φ : Z ⟶ Y}
  {H : PlacedPoints D ω β (Prestack.dgPoints.algebra Z)} {c : J} {r : Fin (π.obj (D.obj c)).card}
  {j : operationPoints ω (Operation.identity (D.obj c) r) ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}

/-- Sheaves on a prestack read at a place are pulled back. -/
theorem mapHomotopyCategory_pulledSections
    (hj : j ≫ Prestack.dgPoints.algebra Y = Limits.pullback.snd _ _ ≫ β)
    (h : H.identityPoints r ≫ j = Prestack.dgPointsMap φ) :
    mapHomotopyCategory ((truncation 2).map (H.pulledSections (moduleFamilyProj k) j hj)) =
      Prestack.sheafPullback φ ⋙ toSheafColours Z ⋙ Functor.Fiber.fiberInclusion := by
  have key : ∀ {f : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
      (hf : f ≫ Prestack.dgPoints.algebra Y = Prestack.dgPoints.algebra Z),
        f = Prestack.dgPointsMap φ →
          sectionsPullback (moduleFamilyProj k) f hf = Prestack.pullback φ := by
    rintro _ hf rfl
    exact LanglandsTheory.sectionsPullback_dgPointsMap φ
  have h' : H.pulledSections (moduleFamilyProj k) j hj =
      Prestack.underlyingPullback φ ≫ (Prestack.QCoh Z).ι :=
    congrArg (_ ≫ ·) (key (H.identityPoints_base j hj) h)
  rw [h']
  exact congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)

end Sections

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **The half-twisted sheaf over the step between two places.** -/
def placedSheaf {n : ℕ} (e : Fin 2 ↪o Fin (n + 1)) : Crystals (loopPrestack k H (Fin 2)) ⥤
    PlacedPoints.PlacedSections (toOperad.{u + 1} n) (spaceOperations k H X)
      (spaceAlgebras k H X) (moduleFamilyProj k) where
  obj M := ⟨⟨1, e⟩, (stepSheaf hH 𝒜 F hL).obj M, rfl⟩
  map f := ⟨𝟙 _, (stepSheaf hH 𝒜 F hL).map f, isHomLift_stepSheaf_map hH 𝒜 F hL f⟩
  map_id M := Placed.Hom.ext rfl ((stepSheaf hH 𝒜 F hL).map_id M)
  map_comp f g := Placed.Hom.ext (Category.comp_id _).symm ((stepSheaf hH 𝒜 F hL).map_comp f g)

/-- **The half-twisted sheaf of a crystal on loops** is given by sections along one space. -/
theorem rootedCrystals_comp_ofSections {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    (hY : ∀ s, s = r) (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label] :
    rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr) ⋙
      mapHomotopyCategory ((truncation 2).map (correspondenceFamily.ofSections hY
        (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra _) (localMap hL (BasedFunctor.id _))
            (fibreMap_algebra _ _ (BasedFunctor.id _)))) =
      loopSheaf hH 𝒜 F hL hY hr ⋙ fibreHo _ Y := by
  have h : ofColourCrystal hL hY ≫ (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)).ι =
        correspondenceFamily.ofSections hY (spaceOperations k H X) (spaceAlgebras k H X)
          (moduleFamilyProj k) (Prestack.dgPoints.algebra _) (localMap hL (BasedFunctor.id _))
            (fibreMap_algebra _ _ (BasedFunctor.id _)) :=
    congrArg (· ≫ (fibre _ _).ι) (ofColourCrystal_eq hL hY)
  rw [← h]
  exact (congrArg (rootedCrystals hH 𝒜 F (hasOneLabel_colourIdentity hr) hL (endNodes hr) ⋙ ·)
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _))).trans (Functor.assoc _ _ _).symm

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

omit [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
  (automorphicPoints.toAlgebras k H X))] [Quasicategory (DGAlgebra k)] in
/-- The points of test chains over the identity of a place are those of their canonical roots. -/
theorem identityPoints_testChainPoints (c : PlacedSteps.{u + 1} 1) (r : Fin c.size) :
    (testChainPoints hH 𝒜 F 0).identityPoints (c := c) r ≫ localMap hL (BasedFunctor.id _) =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (testRoots hH 𝒜 F hL 0
        (Operation.identity (π := toOperad 1 ⋙ FactorisationOperad.toFinPtd) c r))) := by
  refine (congrArg (· ≫ localMap hL (BasedFunctor.id _))
    (pointsAt_testChainPoints hH 𝒜 F hL 0 (Operation.identity c r))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibreSpaceIso_hom_fibreMap _ _ _)).trans ?_))
  have h (Z : ClassicalPrestack k) : Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (BasedFunctor.id Z.toBasedCategory)) = 𝟙 _ :=
    Prestack.dgPointsMap_id _
  exact (congrArg (_ ≫ ·) (h _)).trans (Category.comp_id _)

/-- **Its value on test chains** is the pullback of the crystal. -/
theorem nonempty_placedSheaf_iso (V : (testChainPoints hH 𝒜 F 0).Evaluation hq) :
    Nonempty (placedSheaf hH 𝒜 F hL (OrderIso.refl (Fin 2)).toOrderEmbedding ⋙ V.functor ≅
      crystalPullback (testLoops hH 𝒜 F 0) ⋙ toSheafColours _ ⋙ Functor.Fiber.fiberInclusion) := by
  let c : PlacedSteps.{u + 1} 1 := ⟨1, (OrderIso.refl (Fin 2)).toOrderEmbedding⟩
  have hq (Y : Prestack k) : Quasicategory (underlying (coCartesianSectionsProj
      (moduleFamilyProj k) (MonoidalCategory.whiskerRight (Prestack.dgPoints.algebra Y) NFin)) :
        SSet.{u + 1}) := Prestack.quasicategory_qcoh Y
  have hs : Subsingleton (((toOperad.{u + 1} 1).obj c).colour (0 : Fin 1)).Label :=
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨i⟩ := PlacedPoints.Evaluation.nonempty_atPlace_iso (D := toOperad.{u + 1} 1) (c := c)
    (r := (0 : Fin 1)) (localMap hL (BasedFunctor.id _)) (fibreMap_algebra _ _ (BasedFunctor.id _))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) V _ _
    (rootedCrystals_comp_ofSections hH 𝒜 F hL _ rfl) (fun _ => rfl) fun _ => (isFibreModel_fibreHo
      (p := sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) _).isHomLift _
  obtain ⟨j⟩ := nonempty_rootedCrystals_testRoots_iso hH 𝒜 F hL joinPlaced_refl
  have e := mapHomotopyCategory_pulledSections (fibreMap_algebra _ _ (BasedFunctor.id _))
    (identityPoints_testChainPoints hH 𝒜 F hL c (0 : Fin 1))
  exact ⟨i ≪≫ Functor.isoWhiskerLeft _ (eqToIso e) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight j _⟩

end SatakeTheory

end
