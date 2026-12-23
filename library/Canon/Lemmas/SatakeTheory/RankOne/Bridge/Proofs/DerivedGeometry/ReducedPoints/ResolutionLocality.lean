import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.OverSliceLocality
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DeRhamPoints
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.LeftBaseChange.CofinalOverSlices

/-!
# Points in reduced quotients are determined on the resolutions

Let `W` be the left fibration over dg algebras of the points of a left fibration `p` in the
reduced quotient of `π₀`.  The over-slice of a vertex of `W` along the resolutions has the paths
over the reduced algebras of finite type as model, by cofinality of the index.  So left
fibrations are local along the restriction of `W` to the resolutions as soon as these paths are
weakly contractible, which they are for a prestack locally almost of finite type.

## Main results

* `ReducedPoints.isLocalAlong_resolutionPoints`: the general statement.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  SatakeTheory.RankOne.SSet
open DerivedGeometry InfinityCat

namespace SatakeTheory.RankOne.ReducedPoints

open _root_.ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Locality along the resolutions.**  If the slices of the resolutions have cofinal indices and
the paths in `p` over the indices are weakly contractible, left fibrations are local along the
restriction to the resolutions of the points of `p` in reduced quotients. -/
theorem isLocalAlong_resolutionPoints {Z Y' W : SSet.{u + 1}} {p : Y' ⟶ Z}
    (hp : leftFibrations p) (g : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ Z)
    {wX : W ⟶ DGAlgebra k} {wY : W ⟶ Y'}
    (hW : IsPullback wX wY (toAnimated k ≫ animatedAlgebras.reducedPiZero k ≫ g) p)
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (sliceToIndex S))
    (hM : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : Y' _⦋0⦌),
      p.app _ y = g.app (op ⦋0⦌) (nerveEquiv.symm (sliceTarget S)) →
        IsContractible
          (Eventual.conePoints p (nerveCocone (indexForgetCocone (sliceTarget S)) ≫ g) y))
    {V : Over (DGAlgebra k)} (hV : leftFibrations V.hom) :
    IsLocalAlong (Over.homMk (pullback.fst wX (RanContractible.resolutionPoints k)) :
      Over.mk (pullback.fst wX (RanContractible.resolutionPoints k) ≫ wX) ⟶ Over.mk wX) V := by
  have hwX : leftFibrations wX :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hW.flip hp
  have := quasicategory_dgAlgebra k
  have := hwX.innerFibration
  have : Quasicategory (Over.mk wX).left := quasicategory_of_innerFibration wX
  refine isLocalAlong_of_isContractible_overSlices _ (fun w => ?_) hV
  have hy : p.app _ (wY.app _ w) =
      g.app (op ⦋0⦌) (nerveEquiv.symm (sliceTarget (wX.app _ w))) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hW.w (op ⦋0⦌)) w).symm.trans
      (congrArg (g.app _) (nerveEquiv.symm_apply_apply _).symm)
  refine isContractible_overSlice_of_cofinal hp hW
    (IsPullback.of_hasPullback wX (RanContractible.resolutionPoints k)).flip w
    (hcof (wX.app _ w)) (nerveCocone (indexForgetCocone (sliceTarget (wX.app _ w))) ≫ g) ?_ ?_
    (hM _ _ hy)
  · rw [← Category.assoc, sliceToIndex_cocone]
    simp only [sliceCocone, Category.assoc]
  · refine (ι₁_nerveCocone_assoc _ _).trans ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const (congrArg (g.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _))

end SatakeTheory.RankOne.ReducedPoints
