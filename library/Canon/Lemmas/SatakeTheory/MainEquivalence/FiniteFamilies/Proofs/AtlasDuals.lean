import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AtlasBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalDuals
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.DualDegrees

/-!
# Duals of sheaves on an atlas

A sheaf on an Artin stack has a dual in degrees at most `n` as soon as its pullbacks to the members
of a smooth atlas have one: connectivity and the existence of duals are local on atlases of any
size, as each of them has a small part that is still an atlas.

## Main results

* `DerivedGeometry.Prestack.IsSmoothAtlas.exists_small`: small parts of an atlas.
* `SatakeTheory.MainEquivalence.hasDualLE_of_isSmoothAtlas`: duals in bounded degrees.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} {ι : Type (u + 1)} {y : ι → Y.points _⦋0⦌}

/-- **A smooth atlas has a small part that is an atlas**, if there is a small atlas at all. -/
theorem IsSmoothAtlas.exists_small {κ : Type (u + 1)} [Small.{u} κ] {v : κ → Y.points _⦋0⦌}
    (hv : IsSmoothAtlas Y v) (hy : IsSmoothAtlas Y y) :
    ∃ J : Set ι, Small.{u} J ∧ IsSmoothAtlas Y fun j : J => y j := by
  have := pointSlice.quasicategory_base Y
  choose i z e d h using fun q : Σ j, PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj
    (v j)) => hy.2 (v q.1) q.2
  refine ⟨Set.range i, inferInstance, fun j => hy.1 j, fun x =>
    isCoverDetected_coveredLocus x fun p => ?_⟩
  obtain ⟨j, w, f, g, hp⟩ := hv.2 x p
  exact ⟨w, f, coveredLocus_forward Y.2 g fun r =>
    ⟨⟨_, ⟨j, r⟩, rfl⟩, z ⟨j, r⟩, e ⟨j, r⟩, d ⟨j, r⟩, h ⟨j, r⟩⟩, hp⟩

/-- A dg point under a point comes from the affine of this point. -/
theorem exists_dgPointsMap_toBase {x : Y.points _⦋0⦌} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {z : (altSlice (SSet.const x : Δ[0] ⟶ Y.points)) _⦋0⦌}
    (hz : (altSlice.forget (SSet.const x : Δ[0] ⟶ Y.points)).app _ z = w.1.1) :
    ∃ w', (dgPointsMap (pointSlice.toBase Y x)).app _ w' = w :=
  ⟨⟨(z, w.1.2), (congrArg (Y.proj.app _) hz).trans w.2⟩, Subtype.ext (Prod.ext hz rfl)⟩

end DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

section Atlas

variable {ι : Type (u + 1)} {y : ι → Y.points _⦋0⦌}

/-- **Connectivity is local** on a smooth atlas. -/
theorem connectiveHo_of_isSmoothAtlas (hy : IsSmoothAtlas Y y)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    (h : ∀ i, connectiveHo _ ((hoPull (pointSlice.toBase Y (y i))).obj M)) : connectiveHo Y M := by
  have := pointSlice.quasicategory_base Y
  refine (connectiveSheaves_eq_atlasConnective hy).superset fun i => ?_
  obtain ⟨w, e, he⟩ := exists_dgPoint_model (isEquivalence_toAnimated k) (y i)
  obtain ⟨z, hz, -⟩ := exists_slicePointEdge_eq e
  obtain ⟨w', hw⟩ := exists_dgPointsMap_toBase hz
  exact ⟨w, nonempty_iso_of_isInvertibleEdge e he, fun a n hn =>
    (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
      ((valueTuple_pullback _ M.as.as w').trans (congrArg _ hw))).mp (fun a => h i w' a n hn) a⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The existence of duals is local** on a smooth atlas. -/
theorem exists_exactPairing_of_isSmoothAtlas (hY : IsArtinStack Y) (hy : IsSmoothAtlas Y y)
    {N : ColoursQCoh hm Y}
    (h : ∀ i, ∃ P, Nonempty (ExactPairing
      ((pullbackColourMap hm (pointSlice.toBase Y (y i))).obj N) P)) :
    ∃ P, Nonempty (ExactPairing N P) := by
  have := quasicategory_dgPoints Y
  obtain ⟨-, -, κ, _, v, hv⟩ := hY
  obtain ⟨J, _, hJ⟩ := hv.exists_small hy
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm Y) N
  suffices hx : IsDualisable (qcohProj Y) x by
    obtain ⟨P, ⟨_⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm Y)).1 hx
    exact ⟨P, ⟨exactPairingCongrLeft i.symm⟩⟩
  refine isDualisable_of_descends_along (fun _ _ h => h.isDualisable) Y _ (descends_coveredPoints
    (fun _ _ _ hφ => isEquivalence_restrict_levelInclusion hφ) Y _ fun x R hR =>
      ⟨J, exists_smooth_cover (isEquivalence_toAnimated k) Y _ hJ x hR⟩) fun w => ?_
  obtain ⟨⟨⟨⟨l, z⟩, w'⟩, hz⟩, hw⟩ := (vertex_mem_fullSubcomplex_iff w.1).1 w.2
  obtain ⟨a, ha⟩ := exists_dgPointsMap_toBase (x := y l) (w := w') hz
  let t := pointSlice.toBase Y (y l)
  obtain ⟨P, ⟨_⟩⟩ := h l
  let j := (underlyingToColoursIso (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm (pointSlice Y (y l))) (isSymMonFunctor_pullback hm t)).app (hoObj x)
  have hd := (isDualisable_iff_exactPairing (C := qcohMonoidal hm (pointSlice Y (y l)))
    (x := (underlyingPullback t).app _ x)).2
      ⟨P, ⟨exactPairingCongrLeft (j.symm ≪≫ (pullbackColourMap hm t).mapIso i)⟩⟩
  have hp := isPerfect_evaluation_dgPointsMap t (isPerfectObject_of_isDualisable _ hd) a
  rw [ha.trans hw] at hp
  exact hp

end Atlas

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {n : ℤ}
  {M : StableHomotopy (isStableCategory_qcoh Y)}

/-- All duals of a sheaf are in the same degrees. -/
theorem HasDualLE.connectiveHo {D : StableHomotopy (isStableCategory_qcoh Y)}
    (h : HasDualLE hm n M) (p : ExactPairing ((toColours hm Y).obj M) ((toColours hm Y).obj D)) :
    connectiveHo Y (D⟦n⟧ : StableHomotopy (isStableCategory_qcoh Y)) := by
  obtain ⟨M', hM', ⟨q⟩⟩ := h
  let i : (M'⟦n⟧ : StableHomotopy (isStableCategory_qcoh Y)) ≅ D⟦n⟧ :=
    (shiftFunctor _ n).mapIso ((toColours hm Y).preimageIso (rightDualIso q p))
  exact (LanglandsSpectral.connectiveHo Y).prop_of_iso i hM'

variable (hm) in
/-- **Duals in bounded degrees** are seen on a smooth atlas. -/
theorem hasDualLE_of_isSmoothAtlas (hY : IsArtinStack Y) {ι : Type (u + 1)}
    {y : ι → Y.points _⦋0⦌} (hy : IsSmoothAtlas Y y)
    (h : ∀ i, HasDualLE hm n ((hoPull (pointSlice.toBase Y (y i))).obj M)) : HasDualLE hm n M := by
  obtain ⟨P, ⟨_⟩⟩ := exists_exactPairing_of_isSmoothAtlas hY hy (N := (toColours hm Y).obj M)
    fun i => by
      obtain ⟨M', -, ⟨p⟩⟩ := h i
      exact ⟨_, ⟨@exactPairingCongrLeft _ _ _ _ _ _ p ((toColoursPull hm _).app M).symm⟩⟩
  let D := (toColours hm Y).objPreimage P
  let p : ExactPairing ((toColours hm Y).obj M) ((toColours hm Y).obj D) :=
    exactPairingCongrRight ((toColours hm Y).objObjPreimageIso P)
  refine ⟨D, connectiveHo_of_isSmoothAtlas hy fun i => ?_, ⟨p⟩⟩
  let t := pointSlice.toBase Y (y i)
  let q : ExactPairing ((toColours hm Y ⋙ pullbackColourMap hm t).obj M)
      ((toColours hm Y ⋙ pullbackColourMap hm t).obj D) :=
    Functor.Monoidal.mapExactPairing (pullbackColourMap hm t) _ _
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh (pointSlice Y (y i)))
    (preservesSmallColimits_underlyingPullback_field t)
  let r : (hoPull t).obj (D⟦n⟧) ≅ ((hoPull t).obj D)⟦n⟧ := ((hoPull t).commShiftIso n).app D
  exact (connectiveHo (pointSlice Y (y i))).prop_of_iso r.symm ((h i).connectiveHo
    (exactPairingCongr ((toColoursPull hm t).app M) ((toColoursPull hm t).app D)))

end SatakeTheory.MainEquivalence
