import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColourPush
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata

/-!
# Sheaves over one colour from crystals

A crystal on the chains with roots over a colour is a sheaf over the tuple with this colour alone.
This sheaf is half-twisted when the change of the sign of the root negates the crystal.

## Main definitions and results

* `SatakeTheory.ofColourCrystal`: the sheaf.
* `SatakeTheory.isHalfTwisted_ofColourCrystal_iff`: the half twist.
* `SatakeTheory.areNaturallyEquivalent_ofColourCrystal`,
  `SatakeTheory.areNaturallyEquivalent_ofColourCrystal_colourSheaf`: its crystal at the colour.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open SatakeTheory.LocalHecke (localFibre colourIdentity crystalSections localMap fibreMap_algebra
  IsTwistedColour isHalfTwistedAt_iff_isTwistedColour isHalfTwisted_toFamily_iff)

namespace SatakeTheory

/-- The object over a tuple of one colour with a given sheaf is given by a section. -/
theorem exists_colourObject_eq {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)}
    [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
    {a : W ⟶ animatedAlgebras k} (hW : leftFibrations (lift ω a)) (σ₀ : ComposableArrows O 0)
    {r : Fin (π.obj (σ₀.obj 0)).card} (hr : ∀ s, s = r) :
    ∃ s : (Prestack.QCoh (positionPrestack hW σ₀ r) : SSet.{u + 1}) ⟶ sheavesOver ω a σ₀,
      colourObject hW σ₀ hr = s ≫ toFibre _ _ _ σ₀ ∧ s ≫ positionSheaf hW σ₀ r = 𝟙 _ ∧
        s ≫ valueAt _ _ _ σ₀ r = ofPositionSheaf hW r := by
  have := isIso_positionSheaf hW σ₀ hr
  exact ⟨inv (positionSheaf hW σ₀ r), rfl, IsIso.inv_hom_id _, by
    rw [← positionSheaf_ofPositionSheaf hW, IsIso.inv_hom_id_assoc]⟩

section Sheaf

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The points over an operation are the chains with roots over it. -/
@[reducible] def localPointsMap (ρ : FactorisationOperation.{u + 1}) :
    operationPrestack _ _ (leftFibrations_localPoints hL) ρ ⟶ (localFibre hL ρ).deRham :=
  (operationFibreIso (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) ρ).inv

variable {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}

/-- Crystals on the chains over a colour as sheaves on the points over it and as sections. -/
theorem underlyingPullback_localPointsMap_ofPositionSheaf :
    Prestack.underlyingPullback (localPointsMap hL (colourIdentity Y r)) ≫
        ofPositionSheaf (σ₀ := ComposableArrows.mk₀ Y) (leftFibrations_localPoints hL) r =
      crystalSections hL Y r := by
  have h₁ := whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (Prestack.whiskerLeft_underlyingPullback (localPointsMap hL (colourIdentity Y r)))
    (positionSections_family (σ₀ := ComposableArrows.mk₀ Y) (moduleFamilyProj k)
      (toPositionPrestack (σ₀ := ComposableArrows.mk₀ Y) (leftFibrations_localPoints hL) r)
      (toPositionPrestack_base (σ₀ := ComposableArrows.mk₀ Y) (leftFibrations_localPoints hL) r))
  have h₂ := positionSections_family (σ₀ := ComposableArrows.mk₀ Y) (r := r)
    (moduleFamilyProj k) (localMap hL (BasedFunctor.id _))
      (fibreMap_algebra _ _ (BasedFunctor.id _))
  refine sectionsAt_hom_ext (h₁.trans (Eq.trans ?_ h₂.symm))
  refine congrArg (fun j => j ▷ _ ≫ MarkedPair.sectionFamily (moduleFamilyProj k) _ _) ?_
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Prestack.dgPointsMap_id _).symm)

variable (hr : ∀ s, s = r)

/-- **The sheaf over a tuple of one colour** of a crystal on the chains with roots over it. -/
def ofColourCrystal : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) ⟶
    fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) :=
  Prestack.underlyingPullback (localPointsMap hL (colourIdentity Y r)) ≫
    colourObject (leftFibrations_localPoints hL) (ComposableArrows.mk₀ Y) hr

/-- It is given by a section with the sheaf of the crystal. -/
theorem exists_ofColourCrystal_eq :
    ∃ s, ofColourCrystal hL hr = s ≫ toFibre _ _ _ (ComposableArrows.mk₀ Y) ∧
      s ≫ positionSheaf (leftFibrations_localPoints hL) (ComposableArrows.mk₀ Y) r =
        Prestack.underlyingPullback (localPointsMap hL (colourIdentity Y r)) ∧
      s ≫ valueAt _ _ _ _ r = crystalSections hL Y r := by
  obtain ⟨s, hs, hp, hv⟩ := exists_colourObject_eq (leftFibrations_localPoints hL)
    (ComposableArrows.mk₀ Y) hr
  let u := Prestack.underlyingPullback (localPointsMap hL (colourIdentity Y r))
  exact ⟨u ≫ s, (congrArg (u ≫ ·) hs).trans (Category.assoc _ _ _).symm,
    (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hp).trans (Category.comp_id _)),
    (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hv).trans
      (underlyingPullback_localPointsMap_ofPositionSheaf hL))⟩

/-- **It is half-twisted** when the change of the sign of the root negates the crystal. -/
theorem isHalfTwisted_ofColourCrystal_iff
    (N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌) :
    IsHalfTwisted ((ofColourCrystal hL hr).app _ N).1 ↔ IsTwistedColour hL Y r N := by
  obtain ⟨s, hs, -, hv⟩ := exists_ofColourCrystal_eq hL hr
  have hv' : (valueAt _ _ _ (ComposableArrows.mk₀ Y) r).app _ (s.app _ N) =
      (crystalSections hL Y r).app _ N := by
    rw [← hv]
    rfl
  rw [hs]
  refine (isHalfTwisted_toFamily_iff (s.app _ N)).trans (Iff.trans ⟨fun h => h r, fun h r' => ?_⟩
    (isHalfTwistedAt_iff_isTwistedColour hv'))
  exact hr r' ▸ h

/-- **The sheaf at the colour** is the crystal. -/
theorem areNaturallyEquivalent_ofColourCrystal_colourSheaf
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))] :
    AreNaturallyEquivalent
      (ofColourCrystal hL hr ≫ colourSheaf (leftFibrations_localPoints hL) Y r)
      (Prestack.underlyingPullback (localPointsMap hL (colourIdentity Y r))) := by
  obtain ⟨s, hs, hp, -⟩ := exists_ofColourCrystal_eq hL hr
  have := Prestack.quasicategory_qcoh (colourPrestack (leftFibrations_localPoints hL) Y r)
  have h := ((toFibre_fromFibre Y).comp_left s).comp_right
    (positionSheaf (leftFibrations_localPoints hL) (.mk₀ Y) r)
  rw [Category.comp_id, hp] at h
  rw [hs]
  exact h.symm

end Sheaf

/-- **Its crystal at the colour** is the crystal. -/
theorem areNaturallyEquivalent_ofColourCrystal {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hr : ∀ s, s = r) :
    AreNaturallyEquivalent (ofColourCrystal hL hr ≫ LocalHecke.colourCrystal hL hH Y r) (𝟙 _) := by
  obtain ⟨s, hs, -, hv⟩ := exists_ofColourCrystal_eq hL hr
  rw [hs]
  exact LocalHecke.areNaturallyEquivalent_toFibre_colourCrystal hL hH Y
    (hv.trans (Category.id_comp _).symm)

end SatakeTheory

end
