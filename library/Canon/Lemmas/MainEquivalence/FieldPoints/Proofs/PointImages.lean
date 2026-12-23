import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DerivedHeart

/-!
# Direct images from the spectrum of a point

The sheaves on the spectrum of a point of a prestack are the modules over the algebra of a dg point
equivalent to it.  So the direct images of these sheaves are the images of modules under the right
adjoint of the value at the dg point.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pointImages`: the direct images.
* `SatakeTheory.MainEquivalence.exists_pointSlice_equivalence`: sheaves as modules.
* `SatakeTheory.MainEquivalence.pointImages_iff`: in terms of modules.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- The direct images of the sheaves on the spectrum of a point. -/
def pointImages (Y : Prestack k) (z : Y.points _⦋0⦌) :
    ObjectProperty (StableHomotopy (isStableCategory_qcoh Y)) := fun N =>
  ∃ (G : StableHomotopy (isStableCategory_qcoh (pointSlice Y z)) ⥤
      StableHomotopy (isStableCategory_qcoh Y))
    (_ : StableHomotopy.map _ _ (underlyingPullback (pointSlice.toBase Y z)) ⊣ G) (M : _),
    Nonempty (N ≅ G.obj M)

variable {Y : Prestack k} {z : Y.points _⦋0⦌} {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (ε : SSet.Edge z v.1.1) (hε : Nonempty ε.InvStruct)

include hε

/-- A dg point equivalent to a point is an initial point of the spectrum of the point. -/
theorem exists_isStronglyInitial_pointSlice :
    ∃ a : (dgPoints (pointSlice Y z) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial a ∧
      (dgPointsMap (pointSlice.toBase Y z)).app _ a = v := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨x, -, hx, hxv, -⟩ :=
    (pointSlice.leftFibrations_points Y z).exists_isStronglyInitial_of_invertible
      (HomInitial.isStronglyInitial_identity z) (pointSlice.toBase_identityPoint Y z) ε hε
  exact ⟨⟨(x, v.1.2), (congrArg (Y.proj.app _) hxv).trans v.2⟩,
    isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) _ hx,
    Subtype.ext (Prod.ext hxv rfl)⟩

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hv : (dgPoints.algebra Y).app _ v = algebraVertex R)
  {N : StableHomotopy (isStableCategory_qcoh Y)}

/-- **Sheaves on the spectrum of a point are modules.** -/
theorem exists_pointSlice_equivalence :
    ∃ V : StableHomotopy (isStableCategory_qcoh (pointSlice Y z)) ⥤
      StableHomotopy (isStableCategory_moduleCategory R), V.IsEquivalence ∧
        V.obj (hoObj (structureSheaf (pointSlice Y z))) = freeModule R ∧
          StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh _)
            (underlyingPullback (pointSlice.toBase Y z)) ⋙ V =
              StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_moduleCategory R)
                (pointValue hv) := by
  obtain ⟨a, ha, hav⟩ := exists_isStronglyInitial_pointSlice ε hε
  have ha' : (dgPoints.algebra (pointSlice Y z)).app _ a = algebraVertex R := by
    rw [← hv, ← hav, ← dgPointsMap_algebra (pointSlice.toBase Y z)]
    rfl
  exact ⟨StableHomotopy.map _ _ (pointValue ha'), StableHomotopy.isEquivalence_map
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 ha' ha),
    congrArg hoObj (pointValue_structureSheaf ha'), (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ ha' hav hv))⟩

/-- **Direct images are images of modules.** -/
theorem pointImages_iff : pointImages Y z N ↔
    ∃ (G : StableHomotopy (isStableCategory_moduleCategory R) ⥤
        StableHomotopy (isStableCategory_qcoh Y))
      (_ : StableHomotopy.map _ _ (pointValue hv) ⊣ G) (M : _), Nonempty (N ≅ G.obj M) := by
  obtain ⟨V, _, -, h⟩ := exists_pointSlice_equivalence ε hε hv
  constructor
  · rintro ⟨G, adj, M, ⟨i⟩⟩
    refine ⟨V.inv ⋙ G, (adj.comp V.asEquivalence.toAdjunction).ofNatIsoLeft (eqToIso h), V.obj M,
      ⟨i ≪≫ G.mapIso (V.asEquivalence.unitIso.app M)⟩⟩
  · rintro ⟨G, adj, M, ⟨i⟩⟩
    refine ⟨V ⋙ G, ((adj.ofNatIsoLeft (eqToIso h.symm)).comp
      V.asEquivalence.symm.toAdjunction).ofNatIsoLeft ?_, V.inv.obj M,
        ⟨i ≪≫ G.mapIso (V.asEquivalence.counitIso.symm.app M)⟩⟩
    exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ V.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _

end SatakeTheory.MainEquivalence
