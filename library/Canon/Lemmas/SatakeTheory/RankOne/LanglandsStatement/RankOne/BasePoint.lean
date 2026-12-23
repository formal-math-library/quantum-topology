import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.FibreProductRange
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# The base scheme, its point and the trivial line bundle

The de Rham prestack of `Spec k` has a section, local systems with values in the point have one,
and the structure sheaf of a prestack is its own powers; the zero sheaf is connective.

## Main results

* `LanglandsStatement.BasePoint.baseSection`: the point of `(Spec k)_dR`.
* `LanglandsStatement.BasePoint.isTensorOf_structureSheaf`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement.BasePoint

open _root_.LanglandsStatement

variable {k : Type u} [CommRing k]

/-- The functor that gives each algebra its point of `Spec k`. -/
def pointFunctor (k : Type u) [CommRing k] :
    CommAlgCat.{u} k ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj
      (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))))).Elements where
  obj R := ⟨R, Over.mkIdTerminal.from _⟩
  map g := CategoryOfElements.homMk _ _ g (Over.mkIdTerminal.hom_ext _ _)
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

variable (k) in
/-- The points of `Spec k` over reduced algebras lie over them. -/
theorem range_pointFunctor_le : Subcomplex.range
    (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (pointFunctor k)) (𝟙 _)) ≤
      fibreProduct (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
        (Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))))).pointsProjection
        (animatedAlgebras.reducedPiZero k) :=
  range_lift_le_fibreProduct _ _ ((Category.assoc _ _ _).trans
    ((congrArg (animatedAlgebras.reducedPiZero k ≫ ·) rfl).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

variable (k) in
/-- The point of the de Rham prestack of `Spec k`. -/
def baseSection : point k ⟶ schemeDeRham (Over.mk
    (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k)))) :=
  ObjectProperty.homMk (Over.homMk
    (Subcomplex.lift (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (pointFunctor k)) (𝟙 _))
      (range_pointFunctor_le k))
    rfl)

variable [Algebra ℚ k]

/-- A tensor product of copies of the structure sheaf is the structure sheaf. -/
theorem isTensorOf_structureSheaf (Y : Prestack k) {n : ℕ}
    (x : Fin n → (QCohTensor Y : SSet.{u + 1}) _⦋0⦌) (hx : ∀ i, x i = (structureSheaf Y).1) :
    InfinityCat.IsTensorOf (qcohProj Y) x (structureSheaf Y).1 := by
  have := quasicategory_dgAlgebra k
  refine (congrArg (fun y => InfinityCat.IsTensorOf (qcohProj Y) y _) ?_).mp
    ((isUnitVertex_structureSheaf Y).isTensorOf_const
      (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
        Y).isCoCartesianFibration n)
  exact funext fun i => (hx i).symm

end SatakeTheory.RankOne.LanglandsStatement.BasePoint

end
