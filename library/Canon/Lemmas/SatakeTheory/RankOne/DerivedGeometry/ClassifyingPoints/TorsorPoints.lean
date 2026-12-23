import Canon.DerivedGeometry.ClassifyingStack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.AnimatedLocality
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Torsors

/-!
# Torsors map to the classifying stack

Derived stacks do not distinguish the classifying prestack from the prestack of locally trivial
torsors over ordinary algebras, so a map out of the former extends to the latter.

## Main results

* `DerivedGeometry.isLocalAlong_classifyingToTorsors`.
* `DerivedGeometry.exists_torsorsMap`: the extension.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
    ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
      animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
        IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))

include hconerve in
/-- **Derived stacks are local along the trivial torsors.** -/
theorem isLocalAlong_classifyingToTorsors {Y : Over (animatedAlgebras k)}
    (hY : IsDerivedStack Y) :
    IsLocalAlong (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H)) Y := by
  have : (classifyingToTorsors k H).toFunctor.Full := (fullyFaithfulClassifyingFunctor k H).full
  have : (classifyingToTorsors k H).toFunctor.Faithful :=
    (fullyFaithfulClassifyingFunctor k H).faithful
  exact ClassicalPrestack.isLocalAlong_animatedPointsMap hconerve (classifyingToTorsors k H)
    (LocallyTrivialTorsor.exists_hom_classifying k H) hY

include hconerve in
/-- A map from the classifying prestack to a derived stack extends to the torsors over ordinary
algebras, up to natural equivalence over animated algebras. -/
theorem exists_torsorsMap (hB : Quasicategory (animatedAlgebras k))
    {Y : Over (animatedAlgebras k)} (hY : IsDerivedStack Y) (η : classifyingPoints k H ⟶ Y) :
    ∃ ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y, AreNaturallyEquivalentOver Y.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left :=
  (isLocalAlong_classifyingToTorsors hconerve hY).exists_comp_areNaturallyEquivalentOver hY.1 η

end SatakeTheory.RankOne.DerivedGeometry
