import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.CartesianPoints
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.PointTuples

/-!
# Cartesian values of complexes supported in an open

The crystal family of a K-flat complex supported in an affine open sends the universal map of a
classical point to the points in the open to a Cartesian edge.

## Main results

* `SatakeTheory.SmoothCrystalsLight.ReductionPoint.isCartesianEdge_crystalFamily`.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  InfinityCat SSet
open SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals (CrystalPoint)

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry

/-- An edge of single modules that is Cartesian in the family of modules is Cartesian over semifree
algebras. -/
theorem isCartesianEdge_moduleOneProj_of_val {k : Type u} [CommRing k]
    {e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (moduleFamilyProj k) e.1) :
    SSet.IsCartesianEdge (moduleOneProj k) e := by
  have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he ⊢
  exact IsCoCartesianEdge.of_isPullback ((isPullback_moduleOneProj (k := k)).map opFunctor) he

end SatakeTheory.RankOne.SmoothCrystalsLight

namespace SatakeTheory.RankOne.SmoothCrystalsLight.ReductionPoint

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry.ReductionPoint

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (X : P.FullSubcategory)

/-- **Supported complexes are Cartesian along restriction to the points in the open.** -/
theorem isCartesianEdge_crystalFamily {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory)
    (hK : ∀ n, IsAffineOpen.IsSupported W (((forgetActionComplex X.obj).obj K.obj).X n))
    {z : ReductionPoint X.obj} {N : (landsIn W).FullSubcategory}
    {η : z ⟶ (landsIn W).ι.obj N} (hη : (landsIn W).ι.IsUniversalArrowTo η) :
    SSet.IsCartesianEdge (moduleFamilyProj k) ((crystalFamily X).app (op ⦋1⦌)
      (ComposableArrows.mk₁
        ((η, 𝟙 K) : ((z, K) : ReductionPoint X.obj × _) ⟶ ((landsIn W).ι.obj N, K)))) := by
  let g : ((z, K) : ReductionPoint X.obj × _) ⟶ ((landsIn W).ι.obj N, K) := (η, 𝟙 K)
  have : IsOpenImmersion ((crystalPoint X).map g).source.left :=
    isOpenImmersion_of_isUniversalArrowTo hW hη
  have ht : ((crystalPoint X).map g).tuple = 𝟙 ((DModuleTuple.single X).obj K) :=
    (DModuleTuple.single X).map_id K
  refine CrystalPoint.isCartesianEdge_affineFamily_crystalTuples (crystalPoint X) (crystalBase X)
    (crystalTuple_proj X) g ?_ (ha := rfl) ?_ hW (fun _ n => hK n) ?_
  · let p := Scheme.KFlatTuple.proj.{u} (P := P)
    have h : p.IsStronglyCocartesian (p.map (DModuleTuple.forget.map
        (𝟙 ((DModuleTuple.single X).obj K))))
        (DModuleTuple.forget.map (𝟙 ((DModuleTuple.single X).obj K))) := by
      rw [CategoryTheory.Functor.map_id]
      infer_instance
    exact ht ▸ h
  · rw [ht]
    rfl
  · exact TopologicalSpace.Opens.ext
      (range_of_isUniversalArrowTo hW hη (reductionInclusion_lift z))

end SatakeTheory.RankOne.SmoothCrystalsLight.ReductionPoint

end
