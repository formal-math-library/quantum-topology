import Canon.ClassicalLanglands.Curve
import Canon.DerivedGeometry.PointPrestack
import Canon.LanglandsStatement.RanPrestack
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Constant tuples of points of a curve

A curve has a rational point, which gives a point of the tuples of its points, for any labels.

## Main results

* `SatakeTheory.Tori.nonempty_curvePoint`
* `SatakeTheory.Tori.nonempty_tuplePoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite DerivedGeometry ClassicalLanglands
  LanglandsStatement
open DerivedGeometry.Prestack (point)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **A curve over an algebraically closed field has a rational point.** -/
theorem nonempty_curvePoint : Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X.left)).exists_closed_singleton Set.univ_nonempty
  exact ⟨Over.homMk (pointOfClosedPoint X.hom x hx) (pointOfClosedPoint_comp X.hom x hx)⟩

/-- **The tuples of points of a curve have a point.** -/
theorem nonempty_tuplePoint (ι : Type u) : Nonempty (point k ⟶ tuplesDeRham X ι) := by
  obtain ⟨x⟩ := nonempty_curvePoint X
  let F : CommAlgCat.{u} k ⥤ (tupleFunctor X ι).Elements :=
    { obj := fun R => ⟨R, ⟨fun _ => Over.mkIdTerminal.from _ ≫ x⟩⟩
      map := fun f => ⟨f, ULift.ext _ _ (funext fun _ => (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ x) (Over.mkIdTerminal.hom_ext _ _)))⟩ }
  have h : nerveMap F ≫ nerveMap (CategoryOfElements.π (tupleFunctor X ι)) = 𝟙 _ := rfl
  exact ⟨ObjectProperty.homMk (Over.homMk (pullback.lift (𝟙 _)
    (animatedAlgebras.reducedPiZero k ≫ nerveMap F) ((Category.id_comp _).trans
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)).trans (Category.comp_id _)).symm))
        (pullback.lift_fst _ _ _))⟩

end SatakeTheory.Tori
