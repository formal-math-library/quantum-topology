import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.TrivialPush
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TrivialRestriction
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.AffinePaths
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.SectionFactor

/-!
# Push-forward along a section of the spaces of representations

Let `W` be the classifying stack of an affine group and let a section over the tuples of the spaces
on which representations live be given, such as the trivial local systems.  Over every operation it
is affine.  So restriction of representations along it has a right adjoint over every tuple of
colours.

## Main results

* `SatakeTheory.exists_section_factor`: the section over one operation.
* `SatakeTheory.exists_isHomUniversal_restrictToTuples`: universal arrows along the restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (dgPoints.algebra Hom.points IsPointwiseEquivalence)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {W : Prestack k} {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)

include hη

/-- **The points over one operation** have affine diagonal over the tuples. -/
theorem hasAffineDiagonal_representationTuple (ρ : FactorisationOperation.{u + 1}) :
    HasAffineDiagonal (Hom.points (representationTuple X W ρ)) := by
  have := animatedAlgebras.quasicategory k
  have hT := (isDiscreteLeftFibration_operationTuples X).leftFibrations
  have hP : leftFibrations (operationPower X ρ).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have : Quasicategory (operationPower X ρ).left :=
    DerivedGeometry.quasicategory_of_leftFibrations hP
  have sqT := LanglandsTheory.isPullback_operationPoints (operationTuples.toOperation X)
    (operationTuples.toAlgebras X) ρ
  rw [show lift (operationTuples.toOperation X) (operationTuples.toAlgebras X) =
    (operationTuples X).hom from CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _)
      (lift_snd _ _)] at sqT
  let e := sqT.isoIsPullback _ _ (operationPower.isPullback_toTuples X ρ)
  have he : e.hom ≫ operationPower.toTuples X ρ = pullback.snd _ _ :=
    sqT.isoIsPullback_hom_fst _ _ _
  have hR := leftFibrations_representationPoints_hom X W
  have sq := isPullback_operationPointsMap (g := (representationPoints X W).hom)
    (ω := operationTuples.toOperation X) rfl ρ
  rw [← he] at sq
  have hR' : leftFibrations (Hom.points (representationTuple X W ρ)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hR
  have hπ := MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _
    (operationPower.toTuples X ρ) hR
  have : Quasicategory (operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) ρ).points :=
    DerivedGeometry.quasicategory_of_leftFibrations (operationPrestack _ _ _ ρ).property
  exact (hasAffineDiagonal_iff hR').2 (isAffineMorphism_diagonal_of_isPullback hπ
    (MorphismProperty.rlp_of_isIso _ e.hom)
    (IsPullback.of_right' sq (IsPullback.of_hasPullback _ _))
    ((hasAffineDiagonal_iff hπ).1 (hasAffineDiagonal_toTuples hη ρ)))

variable (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)

omit hη [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- A section over the tuples keeps the operation. -/
theorem section_toOperation :
    s.left ≫ representationPoints.toOperation X W = operationTuples.toOperation X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w s))

omit hη [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- A section over the tuples keeps the algebra. -/
theorem section_toAlgebras :
    s.left ≫ representationPoints.toAlgebras X W = operationTuples.toAlgebras X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w s))

/-- The section over one operation. -/
@[reducible] def sectionAt (ρ : FactorisationOperation.{u + 1}) :
    operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) ρ ⟶
      operationPrestack _ _ (leftFibrations_representationPoints X W) ρ :=
  operationPrestackMap (section_toOperation s) (section_toAlgebras s) _ _ ρ

/-- **A section over one operation has compact units**: it is a pointwise equivalence followed by
an affine left fibration. -/
theorem exists_section_factor [Quasicategory (DGAlgebra k)] (ρ : FactorisationOperation.{u + 1}) :
    ∃ (Q : Prestack k) (l : operationPrestack _ _ (OneLabel.leftFibrations_lift_tuples X) ρ ⟶ Q)
      (g : Q ⟶ operationPrestack _ _ (leftFibrations_representationPoints X W) ρ),
        IsPointwiseEquivalence l ∧ leftFibrations (Hom.points g) ∧
        HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra _)
          (Prestack.dgPointsMap g) ∧ l ≫ g = sectionAt s ρ := by
  have hq : leftFibrations (Hom.points (representationTuple X W ρ)) :=
    leftFibrations_operationPrestackMap rfl rfl _ _ (leftFibrations_representationPoints_hom X W) ρ
  have hs : sectionAt s ρ ≫ representationTuple X W ρ = 𝟙 _ :=
    (operationPrestackMap_comp _ _ _ _ _ _ _ ρ (Over.w s) (Category.id_comp _)
      (Category.id_comp _)).trans (operationPrestackMap_id _ ρ rfl _ _)
  obtain ⟨Q, l, g, hl, hg, ha, hlg⟩ :=
    exists_affine_factor hq (hasAffineDiagonal_representationTuple hη ρ) hs
  have := (Prestack.leftFibrations_dgPointsAlgebra
    (operationPrestack _ _ (leftFibrations_representationPoints X W) ρ)).innerFibration
  have : Quasicategory (Prestack.dgPoints
      (operationPrestack _ _ (leftFibrations_representationPoints X W) ρ) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra _)
  exact ⟨Q, l, g, hl, hg, hasCompactUnits_of_isAffineMorphism (unitGenerates_moduleFamily k) _
    (Prestack.leftFibrations_dgPointsMap g hg) (isAffineMorphism_dgPointsMap g hg ha), hlg⟩

/-- **Push-forward along a section** over every tuple of colours. -/
theorem exists_adjunction_restrictToTuples (v : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)
    [hP : Quasicategory (fibre (representationFamily.proj X W) v : SSet.{u + 1})]
    [hQ : Quasicategory (fibre (tupleFamily.proj X) v : SSet.{u + 1})] :
    ∃ R, Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
      (fibreMap (restrictToTuples s) (restrictToTuples_proj s) v) :
        (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ⟩) R) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleFamily k
  have := innerFibration_moduleFamilyProj k
  refine exists_adjunction_fibreMap_dgPointsOverMap (g := s.left) (section_toOperation s)
    (section_toAlgebras s) (leftFibrations_representationPoints X W)
    (OneLabel.leftFibrations_lift_tuples X) v (hP := ‹_›) (hQ := ‹_›) fun r => ?_
  obtain ⟨Q, l, g, hl, hg, hu, hlg⟩ :=
    exists_section_factor hη s (LanglandsTheory.Sections.positionOperation v r)
  obtain ⟨-, G, adj, -⟩ := exists_pushforward_of_hasCompactUnits g
    (Prestack.leftFibrations_dgPointsMap g hg) hu
  refine LanglandsTheory.Sections.exists_rightAdjoint_of_model adj _ (ΦC := 𝟙 _)
    (ΦD := ObjectProperty.homMk (Prestack.underlyingPullback l))
    (@isEquivalence_of_isIso _ _ (𝟙 _) _ (ObjectProperty.FullSubcategory.property _))
    (Prestack.isEquivalence_underlying_pullback_of_fibrewise l hl) ?_
  rw [show operationPrestackMap _ _ _ _ _ = l ≫ g from hlg.symm, Prestack.underlyingPullback_comp]
  exact areNaturallyEquivalent_refl _

/-- **Universal arrows along restriction to a section** exist to all sheaves on the tuples of
points, over every tuple of colours. -/
theorem exists_isHomUniversal_restrictToTuples (v : (nerve FactorisationOperad.{u + 1}) _⦋0⦌)
    (y : (fibre (tupleFamily.proj X) v : SSet.{u + 1}) _⦋0⦌) :
    ∃ (x : (fibre (representationFamily.proj X W) v : SSet.{u + 1}) _⦋0⦌)
      (c : Edge ((fibreMap (restrictToTuples s) (restrictToTuples_proj s) v).app _ x) y),
        IsHomUniversal (fibreMap (restrictToTuples s) (restrictToTuples_proj s) v) c := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := (isCoCartesianFibration_tupleFamily X).1
  have := quasicategory_fibre (representationFamily.proj X W) v
  have := quasicategory_fibre (tupleFamily.proj X) v
  obtain ⟨R, ⟨adj⟩⟩ := exists_adjunction_restrictToTuples hη s v
  exact ⟨_, _, adj.isHomUniversal_counit y⟩

end SatakeTheory

end
