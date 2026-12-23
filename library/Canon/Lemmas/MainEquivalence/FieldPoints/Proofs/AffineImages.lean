import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OpenCharts
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence

/-!
# Direct images along maps from affine prestacks

A map from an affine prestack to a prestack is, up to an equivalence, the map from the spectrum of a
point.  So direct images along it are direct images from the spectrum of this point.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEquivalence_comp_toBase`: maps from affine prestacks.
* `SatakeTheory.MainEquivalence.pointImages_obj`: direct images.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack

open InfinityCat hiding IsInvertibleEdge

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [CommRing k] {T Y : Prestack k}

/-- A map out of an affine prestack is, up to an equivalence, the map from the affine of a point. -/
theorem exists_isEquivalence_comp_toBase (σ : T ⟶ Y) {z : T.points _⦋0⦌} (hz : IsStronglyInitial z)
    {y : Y.points _⦋0⦌} (e : SSet.Edge y ((Hom.points σ).app _ z))
    (he : Y.points.IsInvertibleEdge e.edge) :
    ∃ E : T ⟶ pointSlice Y y, E ≫ pointSlice.toBase Y y = σ ∧
      InfinityCat.IsEquivalence (Hom.points E) := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y y)
  have hl := pointSlice.leftFibrations_points Y y
  obtain ⟨d, hd₁, hd⟩ := hl.exists_lift_edge (pointSlice.identityPoint Y y) e.edge
    (e.src_eq.trans (pointSlice.toBase_identityPoint Y y).symm)
  obtain ⟨I⟩ := hl.isInvertibleEdge_of_map (e := d) (hd ▸ he)
  have hw : IsStronglyInitial ((pointSlice Y y).points.δ 0 d) :=
    (hd₁ ▸ HomInitial.isStronglyInitial_identity y : IsStronglyInitial
      ((pointSlice Y y).points.δ 1 d)).of_invStruct I
  obtain ⟨f, hf, hfz⟩ := hl.exists_map_of_isStronglyInitial (Hom.points σ) hz
    ((pointSlice Y y).points.δ 0 d)
    ((δ_naturality_apply (Hom.points (pointSlice.toBase Y y)) 0 d).trans
      ((congrArg _ hd).trans e.tgt_eq))
  have hf' : f ≫ (pointSlice Y y).proj = T.proj := by
    rw [← Hom.points_proj (pointSlice.toBase Y y), ← Category.assoc, hf, Hom.points_proj]
  refine ⟨ObjectProperty.homMk (Over.homMk f hf'), ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf)
  · exact leftFibrations.isEquivalence_of_isStronglyInitial T.property (pointSlice Y y).property f
      hf' hz (hfz ▸ hw)

end

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- Direct images along a map from an affine prestack are direct images from a point. -/
theorem pointImages_obj {T Y : Prestack k} {σ : T ⟶ Y} {z : T.points _⦋0⦌}
    (hz : IsStronglyInitial z) {y : Y.points _⦋0⦌} (e : SSet.Edge y ((Hom.points σ).app _ z))
    (he : Y.points.IsInvertibleEdge e.edge)
    {G : StableHomotopy (isStableCategory_qcoh T) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (adj : sheafMap (underlyingPullback σ) ⊣ G) (M : StableHomotopy (isStableCategory_qcoh T)) :
    pointImages Y y (G.obj M) := by
  obtain ⟨E, rfl, hE⟩ := exists_isEquivalence_comp_toBase σ hz e he
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  let F := sheafMap (underlyingPullback E)
  have : F.IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_underlyingPullback_of_isEquivalence E hE)
  let P := sheafMap (underlyingPullback (pointSlice.toBase Y y))
  have h : sheafMap (underlyingPullback (E ≫ pointSlice.toBase Y y)) = P ⋙ F :=
    (congrArg sheafMap (underlyingPullback_comp E _)).trans (StableHomotopy.map_comp _ _)
  let a : P ⊣ F ⋙ G := ((adj.ofNatIsoLeft (eqToIso h)).comp
    F.asEquivalence.symm.toAdjunction).ofNatIsoLeft (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft P F.asEquivalence.unitIso.symm ≪≫ P.rightUnitor)
  exact ⟨F ⋙ G, a, F.inv.obj M, ⟨G.mapIso (F.asEquivalence.counitIso.app M).symm⟩⟩

end SatakeTheory.MainEquivalence
