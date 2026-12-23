import Canon.Lemmas.DerivedGeometry.MappingPrestack.PushedPairs
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TransformationTriples
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Evaluation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.DeRhamPoints

/-!
# The sections of a family

A family of maps out of a chart given on the points of a category over animated algebras has, on a
category of points over one algebra `A`, sections over the values in `A` of the points of the chart.
Up to homotopy over the base these are its adjunct at the points pushed to the values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

open _root_.DerivedGeometry _root_.DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] (A : CommAlgCat.{u} k)

variable {P C : Type (u + 1)} [Category.{u} P] [Category.{u} C] (p : P ⥤ CommAlgCat.{u} k)
  (x : C ⥤ P) {X : Over (animatedAlgebras k : SSet.{u + 1})}
  (η : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ X)
  (hx : nerveMap (x ⋙ p) ≫ animatedAlgebras.ofAlgebraFunctor k = SSet.const
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))

/-- The points of `X` at `A` of the category of points over `A`. -/
def fibreFamily : nerve C ⟶ pullback X.hom
    (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
  pullback.lift (nerveMap x ≫ η.left) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, Over.w η, SSet.comp_const]
    exact (Category.assoc _ _ _).symm.trans hx)

/-- The family over the point, as a map out of its cylinder. -/
def fibreCylinder :
    cylinderOver (Over.mk (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm A)) : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) (nerve C) ⟶
      Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  Over.homMk (snd _ _ ≫ nerveMap x) (by
    change (snd _ _ ≫ nerveMap x) ≫ nerveMap p ≫ _ = fst _ _ ≫ SSet.const _
    rw [Category.assoc, SSet.comp_const]
    exact (congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans hx)).trans
      (SSet.comp_const _ _))

/-- The points at `A` of the family are its cylinder, curried. -/
theorem curry_fibreCylinder_pointIso_hom {Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (g : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y) :
    mapOver.curry _ Y.hom (fibreCylinder A p x hx ≫ g).left
          (Over.w (fibreCylinder A p x hx ≫ g)) ≫
        (mapOver.pointIso Y.hom _).hom =
      fibreFamily A p x g hx := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ((Category.assoc _ _ _).trans (congrArg (mapOver.curry _ Y.hom _ _ ≫ ·)
    (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
  set h := mapOver.curry _ Y.hom (fibreCylinder A p x hx ≫ g).left
    (Over.w (fibreCylinder A p x hx ≫ g))
  have hl : lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ h =
      h ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun u ↦ u ≫ mapOver.ev _ Y.hom) hl.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (lift _ _ ≫ ·) (mapOver.whiskerLeft_curry_ev _ _ _ _))))).trans ?_
  exact (congrArg (lift _ _ ≫ ·) (Category.assoc (snd _ _) (nerveMap x) _)).trans
    ((lift_snd_assoc _ _ _).trans (Category.id_comp _))

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
