import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClosedPoint

/-!
# The self-intersection of a point of the affine line is a derived point

The self-intersection by paths of a point of the affine line is affine, the pushforward of its
structure sheaf is the sum of the unit and its shift by one, and its diagonal gives it a point
over the ground field.

## Main results

* `LanglandsSpectral.RankOne.nonempty_derivedPoint_pointSelfIntersection`
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityFoundations
  CommDGAlgCat DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The self-intersection of a point of the affine line is a derived point.** -/
theorem nonempty_derivedPoint_pointSelfIntersection
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : SSet.leftFibrations V.hom)
    (o : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ V)
    {x : V.left _⦋0⦌} (hx : IsStronglyInitial x)
    (hxB : V.hom.app _ x = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k (Polynomial k)))) :
    Nonempty (DerivedPoint hm (pointSelfIntersection hV o)) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated (k := k)
  obtain ⟨P, z, hz, hzP, -⟩ := exists_isStronglyInitial_selfIntersection_affineLine hT hV hx hxB o
  let c : (dgPoints (pointSelfIntersection hV o) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(z, algebraVertex P), hzP.trans (congrArg ((toAnimated k).app _)
      (CoherentNerve.eq_vertexOf_obj (algebraVertex P)).symm)⟩
  let s : Prestack.point k ⟶ pointSelfIntersection hV o := ObjectProperty.homMk
    (InfinityCat.pathFibreProduct.lift (T := Over.mk (𝟙 _)) (𝟙 _) (𝟙 _) rfl)
  obtain ⟨A, hA⟩ := animatedAlgebras.exists_isStronglyInitial k
  refine ⟨{
    point := (Hom.points s).app _ A
    initial_proj := ?_
    affine := isAffineMorphism_pointSelfIntersection hV o hx hxB
    splits := unitPushforwardSplits_pointSelfIntersection hV o hx hxB hm
    exists_initial := ⟨z, hz⟩
    dgPoint := c
    isStronglyInitial_dgPoint := isStronglyInitial_dgPoint_of_point hT _ hz
    algebra := P
    algebra_eq := rfl }⟩
  convert hA using 1
  exact congrArg (fun m => m.app (op ⦋0⦌) A) (Over.w s.hom)

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
