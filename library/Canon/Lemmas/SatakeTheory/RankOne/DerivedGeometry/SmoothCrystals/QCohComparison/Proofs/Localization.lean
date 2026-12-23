import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.FlatDescent.Proofs
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.KFlatTupleLocalization
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedRestriction
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.Proofs.PointModules

/-!
# Families of inverse images localise complexes at quasi-isomorphisms

A family of modules over the dg points of the stacks of schemes that extends the inverse images at
lifted points localises the tuples of K-flat complexes on each scheme at quasi-isomorphisms:
sections over the dg points are those over the lifted points, hence over the affine points, and
there the complexes give the derived category of the scheme.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet CobordismGeneral.Localisation

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

variable {B Q T X Y Z : SSet.{u}} {q : X ⟶ B}

/-- The family of a restriction to a given name is the restricted family. -/
theorem familyOf_comp_restrictTo {g : Q ⊗ Z ⟶ B} {g₁ : T ⊗ Z ⟶ B} (a : T ⟶ Q)
    (h : a ▷ Z ≫ g = g₁) (f : Y ⟶ (coCartesianSections q g : SSet.{u})) :
    familyOf (f ≫ coCartesianSectionsRestrictTo q a h) = a ▷ Y ≫ familyOf f := by
  subst h
  refine Eq.trans ?_ (uncurry_comp_coCartesianSectionsRestrict a f)
  rw [coCartesianSectionsRestrictTo]
  rfl

end SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {hP : P ≤ qcsSchemes k} {c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k))}
  {D : DiscreteHomotopy k} {F : P.FullSubcategory ⥤ Prestack k}
  {η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}

namespace liftedPoints

variable (D F η)

/-- The affine point of a lifted point, in the nerve of the points. -/
def sourceAt (X : P.FullSubcategory) : (liftsAt D F η X : SSet.{u + 1}) ⟶
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements :=
  pointwiseLifts.source

/-- The resolved algebras of the affine points are those of the lifted points. -/
theorem sourceAt_algebra (X : P.FullSubcategory) :
    sourceAt D F η X ▷ NFin.{u + 1} ≫
        (nerveMap (elementAlgebras X) ≫ resolvedPoints k) ▷ NFin.{u + 1} =
      algebra D F η X ▷ NFin.{u + 1} :=
  (comp_whiskerRight _ _ _).symm

/-- Sections over the affine points are those over the lifted points. -/
theorem isEquivalence_restrictTo_sourceAt (X : P.FullSubcategory) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k)
      (sourceAt D F η X) (sourceAt_algebra D F η X)) := by
  have hM : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  have hb : trivialFibrations (sourceAt D F η X) := trivialFibrations_source D F η X
  have : Quasicategory (liftsAt D F η X : SSet.{u + 1}) := quasicategory_of_trivialFibrations hb
  have hθ : InfinityCat.IsEquivalence (sourceAt D F η X) := isEquivalence_of_trivialFibration _
    fun n => hb _ (MorphismProperty.monomorphisms.infer_property
      (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι)
  have := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (χ := 𝟙 _) hM
    (nerveMap (elementAlgebras X) ≫ resolvedPoints k) (sourceAt D F η X) fun z T => by
      rw [isLocalAlong_iff_isEquivalence_precomp]
      exact hθ.precomp
        (p := sourceAt D F η X ≫ nerveMap (elementAlgebras X) ≫ resolvedPoints k)
        rfl (leftFibrations_markedFamiliesProj hM _ T)
  rw [Category.comp_id] at this
  exact this.comp (isEquivalence_homOfLE_of_eq (sourceAt_algebra D F η X) _)

/-- The resolved algebras of lifted points, as a family. -/
theorem toDgPointsAt_algebra_whiskerRight (X : P.FullSubcategory) :
    toDgPointsAt D F η X ▷ NFin.{u + 1} ≫
        Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1} =
      algebra D F η X ▷ NFin.{u + 1} :=
  (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ _) (toDgPointsAt_algebra D F η X))

end liftedPoints

variable (hP c) in
/-- At lifted points a family extending the inverse images is the family at affine points. -/
theorem areNaturallyEquivalentOver_single {Φ : qcohPairs F ⟶ moduleFamily k}
    {Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)}
    (hΦ : IsFamilyOver Scheme.KFlatTuple.proj F Φ Λ)
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ)
      (liftedPairs.family hP c D F η)) (X : P.FullSubcategory)
    {s : nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ kFlatFibre X}
    (hs : s ≫ (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι =
      nerveMap (Scheme.KFlatTuple.single X)) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (liftedPoints.toDgPointsAt D F η X ▷ _ ≫ familyOf (q := moduleFamilyProj k)
        (g := Prestack.dgPoints.algebra (F.obj X) ▷ NFin.{u + 1}) (s ≫ Λ X))
      (liftedPoints.sourceAt D F η X ▷ _ ≫ pointComplexes X ≫
        nerveMap (TuplePoint.single hP X) ≫ TuplePoint.family hP c) := by
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (liftedPairs.single D F η X) h
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mp h₂
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ)
      (liftedPairs.single_toQCohPairs D F η X hs))).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (hΦ.restrict X).symm).trans ?_
    refine ((congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ s)).trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) ?_)
    exact (MonoidalClosed.uncurry_natural_left s _).symm.trans
      (congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm)
  · refine (congrArg (liftedPairs.single D F η X ≫ ·) rfl).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pointPairs.family P hP c)
        (liftedPairs.single_toPointPairs D F η X))).trans ((Category.assoc _ _ _).trans ?_))
    refine congrArg (liftedPoints.sourceAt D F η X ▷ _ ≫ ·) ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ TuplePoint.family hP c)
      (pointPairs.single_toTuplePoint hP X))).trans (Category.assoc _ _ _)

end SatakeTheory.RankOne.DerivedGeometry

end
