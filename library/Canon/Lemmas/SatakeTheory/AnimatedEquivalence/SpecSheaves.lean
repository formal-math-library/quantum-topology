import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Affine prestacks and their sheaves over the rationals

Over a `ℚ`-algebra, commutative dg algebras are animated algebras, so the points of a prestack that
come with a dg algebra are all of its points. An affine prestack is the functor of points of the
dg algebra that defines it: it satisfies étale descent, and its quasi-coherent sheaves are the
modules over that algebra, with their tensor product.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.1.

## Main results

* `SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst`
* `SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint`
* `SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint`
* `SatakeTheory.AnimatedEquivalence.isDerivedStack_spec`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The points of a prestack with a dg algebra that presents their algebra are its points.** -/
theorem isEquivalence_dgPoints_fst (Y : Prestack k) :
    IsEquivalence ((Prestack.dgPoints Y).ι ≫ fst _ _) :=
  Prestack.isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) Y

/-- The identity point of the affine prestack of a dg algebra, with that algebra, is initial among
its points with a dg algebra. -/
theorem isStronglyInitial_dgIdentityPoint (R : (DGAlgebra k) _⦋0⦌) :
    IsStronglyInitial (Prestack.Spec.dgIdentityPoint R) := by
  have := animatedAlgebras.quasicategory k
  have h : IsStronglyInitial (Prestack.Spec.identityPoint ((toAnimated k).app _ R)) :=
    HomInitial.isStronglyInitial_identity _
  exact (isEquivalence_dgPoints_fst
    (Prestack.Spec ((toAnimated k).app _ R))).isStronglyInitial_of_app h

/-- **Sheaves on an affine prestack are the modules over its dg algebra**, by the values at the
identity point; tensor products are those of modules. -/
theorem isEquivalence_evaluation_dgIdentityPoint (R : (DGAlgebra k) _⦋0⦌) :
    IsSymMonFunctor (Prestack.qcohProj (Prestack.Spec ((toAnimated k).app _ R))) (modProj _)
        (Prestack.evaluation _ (Prestack.Spec.dgIdentityPoint R)) ∧
      IsEquivalence (Prestack.evaluation _ (Prestack.Spec.dgIdentityPoint R)) ∧
      IsEquivalence (Prestack.underlyingEvaluation _ (Prestack.Spec.dgIdentityPoint R)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hy := isStronglyInitial_dgIdentityPoint R
  generalize Prestack.Spec.dgIdentityPoint R = y at hy ⊢
  exact ⟨Prestack.isSymMonFunctor_evaluation hq _ y,
    Prestack.isEquivalence_evaluation_of_isStronglyInitial hq.1 _ hy,
    Prestack.isEquivalence_underlyingEvaluation_of_isStronglyInitial _ hy⟩

/-- **Affine prestacks are derived stacks.** -/
theorem isDerivedStack_spec (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    IsDerivedStack (Prestack.Spec A).1 :=
  Prestack.isDerivedStack_spec (isEquivalence_toAnimated k) A

end SatakeTheory.AnimatedEquivalence
