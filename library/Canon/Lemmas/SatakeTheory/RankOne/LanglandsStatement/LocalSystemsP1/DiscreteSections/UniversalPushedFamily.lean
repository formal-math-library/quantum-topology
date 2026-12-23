import Canon.Lemmas.HigherCat.FullSubcomplexComparison
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.MapOverHomotopy
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.FirstOrder
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FormalPoincare
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.LiftTrivialisation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.CurriedSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilySections

/-!
# The family of the universal connection at small vectors

Let `c` be a family of torsors on the de Rham overlap over a prestack under `[g/G]` that there is
the universal connection along the coordinate.  At the points of `[g/G]` over an algebra `A`
pushed to the values of the points of the overlap, the family is that of the torsors of the
universal connection, lifted by the coordinate.  Let `f : A → T` have a kernel of square zero.
Then it is a weak equivalence between the components reached by the points whose vector is killed
by `f`, as soon as these points are the points of the source there.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite InfinityCat InfinityCat.CatTransfer InfinityCat.mappingFibration
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HigherCat (restrictFull liftFull reached)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

/-- A transformation over the identity of a diagram of algebras gives naturally equivalent maps
over animated algebras. -/
theorem areNaturallyEquivalentOver_of_natTrans {k : Type u} [CommRing k] {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (p : D ⥤ CommAlgCat.{u} k)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (ψ : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W) {F G : C ⥤ D}
    (α : F ⟶ G) {d : C ⥤ CommAlgCat.{u} k} (hF : F ⋙ p = d) (hG : G ⋙ p = d)
    (hα : Functor.whiskerRight α p = eqToHom (hF.trans hG.symm)) :
    AreNaturallyEquivalentOver W.hom (nerveMap F ≫ ψ.left) (nerveMap G ≫ ψ.left) := by
  have := animatedAlgebras.quasicategory k
  subst hF
  refine SSet.areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (nerveMap (F ⋙ p) ≫ animatedAlgebras.ofAlgebraFunctor k)) hW
    (nerveHomotopy α ≫ ψ.left)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.left) (ι₀_nerveHomotopy α)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.left) (ι₁_nerveHomotopy α))) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy α ≫ ·) (Over.w ψ)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ?_).trans (Category.assoc _ _ _))
  refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight α p).trans ?_
  rw [hα]
  clear hα
  generalize G ⋙ p = X at hG ⊢
  subst hG
  rw [eqToHom_refl]
  exact nerveHomotopy_id _

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

end
