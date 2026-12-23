import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.UnitObject
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.ImageFunctor
import Canon.Lemmas.MainEquivalence.Reducible.InitialFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# The ring of a point acts on the sheaves on the slice

The slice of a prestack `Y` under a point is the spectrum of the algebra of the point. So the ring
of the point acts on all sheaves there, and it is the ring of the endomorphisms of the structure
sheaf. A map of points gives a map of slices over `Y`, and pullback along it goes with the map of
rings.

## Main results

* `MainEquivalence.exists_sliceMap_toDGRing`: maps of slices and maps of rings.
* `MainEquivalence.exists_sliceScalars`: the action.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory SatakeTheory SatakeTheory.CoarseFunctor

namespace MainEquivalence

/-- **Maps of slices go with the maps of rings.** -/
theorem exists_sliceMap_toDGRing {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
    {z z' : Y.points _⦋0⦌} (e : Edge z z')
    {v : (dgPoints (pointSlice Y z) : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    {v' : (dgPoints (pointSlice Y z') : SSet.{u + 1}) _⦋0⦌}
    {f : Edge (pointSlice.identityPoint Y z) ((dgPoints.point _).app _ v)}
    {f' : Edge (pointSlice.identityPoint Y z') ((dgPoints.point _).app _ v')}
    {i : Edge z ((dgPoints.point Y).app _ ((dgPointsMap (pointSlice.toBase Y z)).app _ v))}
    {i' : Edge z' ((dgPoints.point Y).app _ ((dgPointsMap (pointSlice.toBase Y z')).app _ v'))}
    (hi : i.edge = (Hom.points (pointSlice.toBase Y z)).app _ f.edge)
    (hi' : i'.edge = (Hom.points (pointSlice.toBase Y z')).app _ f'.edge) :
    ∃ (m : pointSlice Y z' ⟶ pointSlice Y z) (E : Edge v ((dgPointsMap m).app _ v'))
      (φ : (algebraOf ((dgPoints.algebra Y).app _
          ((dgPointsMap (pointSlice.toBase Y z)).app _ v))).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _
          ((dgPointsMap (pointSlice.toBase Y z')).app _ v'))).1),
      m ≫ pointSlice.toBase Y z = pointSlice.toBase Y z' ∧
      (dgPoints.algebra (pointSlice Y z)).app _ E.edge = (algebraEdge φ).edge ∧
      ∀ c, CommDGAlgCat.zeroHomologyMap φ (toDGRing i c) =
        toDGRing i' ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom c) := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨m, hm, hm'⟩ := SatakeTheory.MainEquivalence.exists_sliceMap e
  obtain ⟨e', he⟩ := SatakeTheory.MainEquivalence.liesOverEdge_of_app_eq e hm'
  obtain ⟨E⟩ := hv.nonempty_edge ((dgPointsMap m).app _ v')
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((E.map (dgPoints.algebra (pointSlice Y z))).ofEq
    (algebraVertex_slice v) (algebraVertex_slice v'))
  have hd : (dgPointsMap (pointSlice.toBase Y z)).app (op ⦋0⦌) ((dgPointsMap m).app (op ⦋0⦌) v') =
      (dgPointsMap (pointSlice.toBase Y z')).app (op ⦋0⦌) v' := by
    rw [← hm, dgPointsMap_comp]
    rfl
  refine ⟨m, E, φ, hm, hφ.symm, zeroHomologyMap_toDGRing
    ((E.map (dgPointsMap (pointSlice.toBase Y z))).ofEq rfl hd) ?_ ?_⟩
  · refine Eq.trans ?_ hφ.symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra _) (op ⦋1⦌)) E.edge
  · refine pointMap_square _ Y.proj (p := Hom.points (pointSlice.toBase Y z))
      (HomInitial.isStronglyInitial_identity z) (g := E.map (dgPoints.point _))
      (g' := f'.map (Hom.points m)) hi rfl he.symm (hi'.trans ?_)
    rw [← hm]
    rfl

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

/-- **The ring of a point acts on the sheaves on the slice under it**, naturally in the point. -/
theorem exists_sliceScalars :
    ∃ a : ∀ z (K : StableHomotopy (isStableCategory_qcoh (pointSlice Y z))),
        pointRing (animatedAlgebras.piZero k) Y.proj z →+* End K,
      (∀ z K, Nonempty (K ≅ CoarseFunctor.unitObject _) → Function.Bijective (a z K)) ∧
      ∀ {z z'} (e : Edge z z'), ∃ m : pointSlice Y z' ⟶ pointSlice Y z,
        m ≫ pointSlice.toBase Y z = pointSlice.toBase Y z' ∧ ∀ K c, (hoPull m).map (a z K c) =
          a z' _ ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom c) := by
  choose v f i hv hi hfi using exists_initialDGPoint (isEquivalence_toAnimated k) Y
  let _ z : Preadditive (qcohHo.obj (op (pointSlice Y z))) :=
    inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_qcoh (pointSlice Y z))))
  refine ⟨fun z K => (scalarHom (algebraVertex_slice (v z)) (hv z) K).comp
    (toDGRing (i z)).toRingHom, fun z K ⟨j⟩ => ?_, fun {z z'} e => ?_⟩
  · have hU : HasUnitValue (algebraVertex_slice (v z)) (hoObj (structureSheaf (pointSlice Y z))) :=
      ⟨eqToIso (congrArg SSet.hoObj (pointValue_structureSheaf (algebraVertex_slice (v z)))) ≪≫
        unitShiftZeroIso⟩
    have hK : HasUnitValue (algebraVertex_slice (v z)) K :=
      hU.map fun ε => (Prestack.valueFunctor (algebraVertex_slice (v z))).mapIso j ≪≫ ε
    exact (bijective_scalarHom _ (hv z) hK).comp (bijective_toDGRing (hi z))
  · obtain ⟨m, E, φ, hm, hE, h⟩ := exists_sliceMap_toDGRing e (hv z) (hfi z) (hfi z')
    exact ⟨m, hm, fun K c => (map_scalarAction _ (hv z) _ (hv z') m E hE _ K).trans
      (congrArg (fun x => scalarAction _ (hv z') x ((hoPull m).obj K)) (h c))⟩

end MainEquivalence
