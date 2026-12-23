import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.SatakeTheory.DerivedFoundations.TorsorStack

/-!
# The classifying stack classifies torsors

The points of the classifying stack `pt/G` over ordinary algebras are the étale locally trivial
torsors under `G`.

## Main definitions and results

* `SatakeTheory.DerivedFoundations.toClassicalPoints`: a map out of the points of a prestack in
  groupoids, read on ordinary algebras.
* `SatakeTheory.DerivedFoundations.exists_torsorsMap_isClassifyingStack`: torsors give points of the
  classifying stack.
* `SatakeTheory.DerivedFoundations.isEquivalenceOver_torsors`: **these are all its points over
  ordinary algebras**.

## See more

* D. Gaitsgory, N. Rozenblyum, *A study in derived algebraic geometry*, volume 1, chapter 2.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry HopfAlgebra
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.AnimatedEquivalence

noncomputable section

namespace SatakeTheory.DerivedFoundations

section ClassicalPoints

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {Y : Over (animatedAlgebras k)}

/-- A map over animated algebras out of the points of a prestack in groupoids, read on ordinary
algebras. -/
def toClassicalPoints (ψ : X.animatedPoints ⟶ Y) : X.points ⟶ (classicalPoints Y).left :=
  Subcomplex.lift (lift ψ.left X.pointsProjection) (by
    rintro d _ ⟨x, rfl⟩
    change Y.hom.app d (ψ.left.app d x) = X.animatedPoints.hom.app d x
    rw [← NatTrans.comp_app_apply, Over.w ψ])

variable (Y) in
/-- The algebra over which a point over ordinary algebras lies. -/
def classicalPointsProjection :
    (classicalPoints Y).left ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  (fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ snd _ _

/-- The image of a point lies over the same algebra. -/
theorem toClassicalPoints_projection (ψ : X.animatedPoints ⟶ Y) :
    toClassicalPoints ψ ≫ classicalPointsProjection Y = X.pointsProjection :=
  rfl

/-- The image of a point is the one under the given map. -/
theorem toClassicalPoints_inclusion (ψ : X.animatedPoints ⟶ Y) :
    toClassicalPoints ψ ≫ (classicalPointsInclusion Y).left = ψ.left :=
  rfl

/-- The points over ordinary algebras are the pull-back to ordinary algebras. -/
theorem isPullback_classicalPoints :
    IsPullback (classicalPointsInclusion Y).left (classicalPointsProjection Y) Y.hom
      (animatedAlgebras.ofAlgebraFunctor k) :=
  isPullback_fibreProduct Y.hom (animatedAlgebras.ofAlgebraFunctor k)

end ClassicalPoints

variable {k H : Type u} [Field k] [Algebra ℚ k] [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- Étale conerves of algebras are conerves of animated algebras. -/
theorem exists_isAugmentedCechConerve_conerveDiagram
    (F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k) (hF : IsEtaleConerve F) :
    ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
      animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
        IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra (isEquivalence_toAnimated k)⟩

/-- **Torsors give points of the classifying stack**, the trivial ones those that it comes with. -/
theorem exists_torsorsMap_isClassifyingStack (hη : IsClassifyingStack k H η) :
    ∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj,
      AreNaturallyEquivalentOver Z.obj.hom
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left :=
  exists_torsorsMap exists_isAugmentedCechConerve_conerveDiagram (animatedAlgebras.quasicategory k)
    hη.2.1 η

/-- The classifying stack is the stackification of the prestack of locally trivial torsors. -/
theorem isUniversalMapTo_torsors (hη : IsClassifyingStack k H η)
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj)
    (hψ : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left) :
    IsUniversalMapTo IsDerivedStack ψ := by
  have := animatedAlgebras.quasicategory k
  refine ⟨hη.1, hη.2.1, fun Y hY hY' ↦ ?_⟩
  exact IsLocalAlong.of_comp_left
    (isLocalAlong_classifyingToTorsors exists_isAugmentedCechConerve_conerveDiagram hY')
    (IsLocalAlong.of_areNaturallyEquivalentOver hY
      (CatTransfer.areNaturallyEquivalentOver_symm hη.1.isCoCartesianFibration hψ)
        (hη.2.2 Y hY hY'))

/-- **The classifying stack classifies étale locally trivial torsors**: over ordinary algebras its
points are these torsors. -/
theorem isEquivalenceOver_torsors (hη : IsClassifyingStack k H η)
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Z.obj)
    (hψ : AreNaturallyEquivalentOver Z.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left) :
    IsEquivalenceOver (ClassicalPrestack.torsors k H).pointsProjection
      (classicalPointsProjection Z.obj) (toClassicalPoints ψ) := by
  have := animatedAlgebras.quasicategory k
  have hP := (ClassicalPrestack.torsors k H).leftFibrations_pointsProjection
  have hZ : leftFibrations (classicalPointsProjection Z.obj) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) isPullback_classicalPoints hη.1
  exact (isEquivalence_of_isUniversalMapTo (E := Over.mk _) hP
    (hasClassicalProductDescent_torsors k H) (hasClassicalEtaleDescent_torsors k H) ψ
      (isUniversalMapTo_torsors hη ψ hψ) isPullback_classicalPoints (toClassicalPoints ψ)
        (toClassicalPoints_inclusion ψ)).isEquivalenceOver hP.isCoCartesianFibration
          hZ.isCoCartesianFibration (toClassicalPoints_projection ψ)

end SatakeTheory.DerivedFoundations
