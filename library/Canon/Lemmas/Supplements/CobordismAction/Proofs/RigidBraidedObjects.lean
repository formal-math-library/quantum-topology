import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Canon.CobordismLurie.FullyDualizableAction
import Canon.HigherCat.Duals
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.Lemmas.Supplements.CobordismAction.ComponentEquivalence
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies

/-!
# Rigid braided categories as objects of a symmetric monoidal (∞,3)-category

Lurie lets `O(3)` act on rigid braided categories through the cobordism hypothesis: these categories
are objects of a symmetric monoidal (∞,3)-category with duals, that of pointed (∞,3)-categories with
adjoints and correspondences.  Here is what this says of them.

## Main definition

* `Supplements.AreObjectsOver π i θ`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismGeneral.FirstVertex (firstObject)
open HigherBord HigherCat HigherFusion CobordismLurie

noncomputable section

namespace Supplements

/-- The rigid braided categories, given by their double deloopings, in the next universe. -/
def liftedDiagram : RigidBraided ⥤ NUpleSimplicialSpace.{1} 3 :=
  EquivalenceCategory.forget _ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{1, 0}

/-- The rotations in the orthogonal group. -/
def rotationsToOrthogonal : rotations ⟶ liftSSet.{1}
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)) :=
  liftSSet.map (extSing.map (Matrix.rotationGroup.inclusion 3 :
    C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ)))

instance : IsMonHom rotationsToOrthogonal := by
  unfold rotationsToOrthogonal
  infer_instance

/-- *The rigid braided categories of the class `K` are objects of `E` over `D`*: `E` and `D` are
symmetric monoidal (∞,3)-categories with duals, `π` is a symmetric monoidal functor, `θ` is an
equivalence from `K` onto some path components of the objects of `E`, and each category, seen as a
pointed (∞,3)-category with adjoints that has one object and one 1-morphism, is naturally that of
the 2-endomorphisms of its object over the identity.

Lurie asserts (pp. 107-109) that there are such `E` and `D`: the objects of `E` are the pointed
(∞,3)-categories with adjoints, those of `D` the (∞,3)-categories with adjoints, the morphisms are
correspondences, and `π` forgets the base objects.  There the 2-endomorphisms of the base object
over the identity are the idempotent completion of the category, so that `K` is the class of the
idempotent complete ones.  An example are the categories equivalent to the natural numbers, seen as
a category with one object (`Supplements.exists_areObjectsOver_naturalNumbers`). -/
structure AreObjectsOver {E D : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} (π : E ⟶ D)
    {K : SSet.{1}} (i : K ⟶ nerve RigidBraided) (θ : K ⟶ (E.obj (1 : ℕ)).core) : Prop where
  /-- `E` is a symmetric monoidal (∞,3)-category with duals. -/
  source : IsSymmetricMonoidalComplete E ∧ HasDuals E
  /-- `D` is a symmetric monoidal (∞,3)-category with duals. -/
  target : IsSymmetricMonoidalComplete D ∧ HasDuals D
  /-- The class is closed under equivalence. -/
  isPathComponentInclusion : IsPathComponentInclusion i
  /-- `θ` is an equivalence onto a union of path components of the objects of `E`. -/
  isComponentEquivalence : IsComponentEquivalence θ
  /-- Each category is naturally equivalent to the 2-endomorphisms of its object. -/
  exists_equivalence : ∃ (M : K.Elements ⥤ NUpleSimplicialSpace.{1} 3)
    (a : CategoryOfElements.map i ⋙ firstObject RigidBraided ⋙ liftedDiagram ⟶ M)
    (b : CategoryOfElements.map θ ⋙ twoEndomorphismFamilies (π.app (1 : ℕ)) ⟶ M),
    (∀ x k, IsWeakEquivalence ((a.app x).app k)) ∧ ∀ x k, IsWeakEquivalence ((b.app x).app k)

end Supplements

end
