import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.UniversalTransport
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal

/-!
# The de Rham prestack of a scheme sees its points of finite type

The de Rham prestack of a separated scheme of finite type over a field of characteristic zero
receives universally its points over discrete algebras of finite type: a point over a reduced
algebra comes from a subalgebra of finite type, uniquely.  So maps out of it into left fibrations
are maps out of these points.

## Main results

* `LanglandsStatement.isLocalAlong_dgPoints_schemeDeRham`
* `LanglandsStatement.isUniversalMapTo_restrictedPoints_schemeDeRham`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- **The dg points of the de Rham prestack of a scheme are generated over the resolutions of the
algebras of finite type.** -/
theorem isLocalAlong_dgPoints_schemeDeRham (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] {V : Over (DGAlgebra k)}
    (hV : SSet.leftFibrations V.hom) :
    SSet.IsLocalAlong
      (Over.homMk (Limits.pullback.fst (Prestack.dgPoints.algebra (schemeDeRham X))
          (RanContractible.resolutionPoints k)) :
        Over.mk (Limits.pullback.fst (Prestack.dgPoints.algebra (schemeDeRham X))
            (RanContractible.resolutionPoints k) ≫ Prestack.dgPoints.algebra (schemeDeRham X)) ⟶
          Over.mk (Prestack.dgPoints.algebra (schemeDeRham X))) V := by
  let N := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  have hW := ((Prestack.isPullback_dgPoints N.deRham).paste_horiz
    (isPullback_fibreProduct N.pointsProjection (animatedAlgebras.reducedPiZero k))).flip
  exact ReducedPoints.isLocalAlong_resolutionPoints N.leftFibrations_pointsProjection (𝟙 _)
    (by rw [Category.comp_id]; exact hW) ReducedPoints.isCofinal_sliceToIndex
    (fun S y hy ↦ by
      rw [Category.comp_id]
      exact ReducedPoints.isContractible_conePoints_of_descends _ _
        (fun t ↦ ReducedPoints.exists_algebraPoints_descends X _ t)
        (fun S' ↦ ReducedPoints.injective_algebraPoints_map X _ S') hy) hV

/-- **The points of finite type generate the de Rham prestack of a scheme.** Every left fibration
over animated algebras is local along the inclusion of the points over discrete algebras of finite
type. -/
theorem isUniversalMapTo_restrictedPoints_schemeDeRham
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] :
    let i := nerveMap (ObjectProperty.ι fun B : CommAlgCat.{u} k => Algebra.FiniteType k B) ≫
      animatedAlgebras.ofAlgebraFunctor k
    SSet.IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point (schemeDeRham X) i)
          (Prestack.restrictedPoints.point_proj (schemeDeRham X) i) :
        Over.mk (Prestack.restrictedPoints.base (schemeDeRham X) i ≫ i) ⟶
          Over.mk (schemeDeRham X).proj) := by
  exact Prestack.isUniversalMapTo_restrictedPoints_of_dgPoints hT (schemeDeRham X) fun _ hV ↦
    isLocalAlong_dgPoints_schemeDeRham X hV

end SatakeTheory.RankOne.LanglandsStatement
