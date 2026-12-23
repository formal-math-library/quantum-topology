import Canon.DerivedGeometry.ClassifyingStack
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Prestacks on which twists are seen

* The classifying prestack of the reduced algebras, with the map to it from the classifying
  prestack of an affine group.
* Two points over every algebra, the local systems on `Spec k` with one of these values, and the
  injectivity of the latter in the value.
-/

namespace SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
open scoped MonoidalCategory

noncomputable section

variable {k : Type u} [Field k]

variable (k) in
/-- The algebras `(π₀ R)_red` of discrete animated algebras. -/
def discreteReduction : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
      (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
    AlgebraPresheaf.toAlgebra k) ⋙ CommAlgCat.nilradicalReduction k

variable (k) in
/-- They are the reduced quotients of discrete animated algebras. -/
theorem ofAlgebraFunctor_reducedPiZero :
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k =
      nerveMap (discreteReduction k) := by
  have h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
          AlgebraPresheaf.toAlgebra k) :=
    (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
          (ofAlgebraFunctor_componentsModel k)).trans rfl))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (CommAlgCat.nilradicalReduction k)) h).trans rfl)

variable (k) in
/-- The presheaves of components of discrete spaces of points are those of points. -/
def componentsLiftIso :
    (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ≅
      AlgebraPresheaf.toPresheaves k :=
  NatIso.ofComponents
    (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk
      ((animatedAlgebras.componentsPointsIso k).app A))
    fun g => ObjectProperty.hom_ext _ ((animatedAlgebras.componentsPointsIso k).hom.naturality g)

variable (k) in
/-- An algebra maps to the reduced quotient of its `π₀`. -/
def toDiscreteReduction : 𝟭 (CommAlgCat.{u} k) ⟶ discreteReduction k :=
  CommAlgCat.toReduction k ≫ Functor.whiskerRight
    (Functor.isoWhiskerRight (componentsLiftIso k) (AlgebraPresheaf.toAlgebra k) ≪≫
      AlgebraPresheaf.toAlgebraPointsIso k).inv (CommAlgCat.nilradicalReduction k)

end

end SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
