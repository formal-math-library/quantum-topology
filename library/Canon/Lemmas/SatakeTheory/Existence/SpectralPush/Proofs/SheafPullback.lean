import Canon.Lemmas.LanglandsTheory.Sections.Fibres.FibreAdjoints
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves

/-!
# Pullback of sheaves along a map of spaces over the operations

Let a map of spaces over operations and animated algebras be given, each a left fibration.  The
sheaves over a tuple are families of sheaves on the prestacks of points at its positions, and
pullback along the map is pullback at each position.  So it has a right adjoint over a tuple when it
has one at each position.

## Main results

* `SatakeTheory.pullbackSections_positionSheaf`: pullback at a position.
* `SatakeTheory.exists_adjunction_fibreMap_dgPointsOverMap`: right adjoints.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.Sections (positionPoints positionBase positionOperation mapPosition
  mapPosition_base mapPosition_toParts pullbackSections toParts restrictionFunctor)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W M : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {ω' : M ⟶ nerve (Operation π)} {a' : M ⟶ animatedAlgebras k}
  {g : M ⟶ W} (hω : g ≫ ω = ω') (ha : g ≫ a = a') (hW : SSet.leftFibrations (lift ω a))
  (hM : SSet.leftFibrations (lift ω' a')) (σ₀ : ComposableArrows O 0)
  (r : Fin (π.obj (σ₀.obj 0)).card)

omit [CharZero k] in
include hω in
/-- The map of dg points lies over the operations. -/
theorem dgPointsOverMap_operation [Algebra ℚ k] :
    dgPointsOverMap g ha ≫ pullback.fst a (toAnimated k) ≫ ω =
      pullback.fst a' (toAnimated k) ≫ ω' := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, hω]

/-- The pullback of sheaves on the points at a position, as restriction of sections. -/
theorem underlyingPullback_ofPositionSheaf :
    Prestack.underlyingPullback (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)) ≫
        ofPositionSheaf hM r =
      ofPositionSheaf hW r ≫ restriction (moduleFamilyProj k)
        (mapPosition σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) r)
        (mapPosition_base σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha)
          (pullback.lift_snd _ _ _) r) := by
  have h₁ := whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (Prestack.whiskerLeft_underlyingPullback
      (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)))
    (positionSections_family (moduleFamilyProj k) (toPositionPrestack hM r)
      (toPositionPrestack_base hM r))
  have h₂ := whiskerLeft_comp_sectionFamily (q := moduleFamilyProj k)
    (positionSections_family (moduleFamilyProj k) (toPositionPrestack hW r)
      (toPositionPrestack_base hW r))
    (restriction_family (q := moduleFamilyProj k)
      (mapPosition σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) r)
      (mapPosition_base σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha)
        (pullback.lift_snd _ _ _) r))
  refine sectionsAt_hom_ext (h₁.trans (Eq.trans ?_ h₂.symm))
  refine congrArg (fun j => j ▷ _ ≫ sectionFamily (moduleFamilyProj k) _ _) ?_
  refine (Iso.inv_comp_eq _).2 ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Iso.eq_comp_inv _).2 ?_
  exact (operationDGPointsIso_hom_map hω ha hW hM (dgPointsOverMap_operation hω ha)
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) (positionOperation σ₀ r)).symm

/-- **Pullback of sheaves over a tuple is pullback at each position.** -/
theorem pullbackSections_positionSheaf :
    pullbackSections (moduleFamilyProj k) σ₀ (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _) ≫ positionSheaf hM σ₀ r =
      positionSheaf hW σ₀ r ≫ Prestack.underlyingPullback
        (operationPrestackMap hω ha hW hM (positionOperation σ₀ r)) := by
  rw [← cancel_mono (ofPositionSheaf hM r), Category.assoc, Category.assoc,
    positionSheaf_ofPositionSheaf, underlyingPullback_ofPositionSheaf,
    positionSheaf_ofPositionSheaf_assoc]
  refine (restriction_comp _ _).trans (Eq.trans ?_ (restriction_comp _ _).symm)
  congr 1
  exact (mapPosition_toParts σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha) r).symm

/-- **Push-forwards at the positions give one over the tuple.** -/
theorem exists_adjunction_fibreMap_dgPointsOverMap
    [hP : Quasicategory (tupleFibre (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ₀)]
    [hQ : Quasicategory (tupleFibre (pullback.fst a' (toAnimated k) ≫ ω')
      (pullback.snd a' (toAnimated k)) (moduleFamilyProj k) σ₀)]
    (h : ∀ r, ∃ G, Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
      (Prestack.underlyingPullback (operationPrestackMap hω ha hW hM (positionOperation σ₀ r))) :
        (⟨_, (Prestack.isStableCategory_qcoh _).quasicategory⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨_, (Prestack.isStableCategory_qcoh _).quasicategory⟩) G)) :
    ∃ R, Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _))
          (correspondenceFamily.pullback_proj _ _ _ _) (σ₀ : (nerve O) _⦋0⦌)) :
        (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ⟩) R) := by
  have hp := innerFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have key : ∀ r, ∃ G, Nonempty (InfinityCat.Adjunction (restrictionFunctor
      (q := moduleFamilyProj k) (mapPosition σ₀ (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) r) (mapPosition_base σ₀ (dgPointsOverMap g ha)
          (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _) r)) G) := fun r => by
    obtain ⟨G, ⟨adj⟩⟩ := h r
    have := (Prestack.isStableCategory_qcoh (positionPrestack hW σ₀ r)).quasicategory
    have := (Prestack.isStableCategory_qcoh (positionPrestack hM σ₀ r)).quasicategory
    refine LanglandsTheory.Sections.exists_rightAdjoint_of_model adj _
      (ΦC := ObjectProperty.homMk (ofPositionSheaf hW r))
      (ΦD := ObjectProperty.homMk (ofPositionSheaf hM r))
      (InfinityCat.isEquivalence_of_isIso (ofPositionSheaf hW r))
      (InfinityCat.isEquivalence_of_isIso (ofPositionSheaf hM r)) ?_
    exact (congrArg (AreNaturallyEquivalent · _)
      (underlyingPullback_ofPositionSheaf hω ha hW hM σ₀ r)).mpr (areNaturallyEquivalent_refl _)
  choose G adj using key
  obtain ⟨R, A, -⟩ := LanglandsTheory.Sections.exists_adjunction_fibreMap_pullback
    (moduleFamilyProj k) σ₀ (dgPointsOverMap g ha) (dgPointsOverMap_operation hω ha)
    (pullback.lift_snd _ _ _) G fun r => (adj r).some
  exact ⟨R, ⟨A⟩⟩

end SatakeTheory
end
