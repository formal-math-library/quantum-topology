import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ArcSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CellWallExists
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EndAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridImmersion
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellRetraction
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SideStructure
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.WallChart

/-!
# Straightening one-handles

An open embedding of space that is regular at the end of the one-handle gives, through a periodic
immersion of the side plane, smooth walls about the centres of a grid and thickened discs between
them in a line times a torus. Their lifts make a map near the frontiers of the pieces of space cut
by the grid; filled in, it is a homeomorphism of space at a bounded distance from the identity,
the identity at the ends, that makes the embedding regular along the axis, which straightens it.

## Main results

* `Canon.Smoothing.handleStraightens_one`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open embedding of the shell that is regular at the ends has a cell wall. -/
theorem exists_cellWall {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N] {e : E3 → N}
    (he : IsOpenEmbedding (shellCylinder.domRestrict e))
    (hreg : ∀ x ∈ shellCylinder, 1 ≤ |x 0| → x ∈ regularSet e) : Nonempty (CellWall e) := by
  obtain ⟨H, hH, hreg0, hend, ⟨δ, hδ0, hδ⟩, hconn, -, -, hπ⟩ := exists_endAnnulus he hreg
  obtain ⟨η, w, hη, hη2, hw, hwreg, hwS, hwend, hwH, hwA⟩ :=
    exists_wallChart he hreg hend hH hreg0 hδ0 hδ hconn fun s => (hπ s).1
  exact nonempty_cellWall_of_chart he hH hend hδ0 hδ hη hη2 hw hwreg hwS hwend hwH hwA

/-- One-handles in space can be straightened. -/
theorem handleStraightens_one : HandleStraightens 1 := by
  intro h hh hreg
  obtain ⟨F, hper, hF, hFid⟩ := exists_gridImmersion
  obtain ⟨cs, hcs, q, hq, hqx⟩ := exists_pullbackStructure hh hper hF
  have hqx' : ∀ x ∈ holeFree, q (holeQuot x) = h (Cone.join (x 0, F (Cone.planeProj x))) :=
    fun x hx => by
      rw [holeQuot, dif_pos hx]
      exact hqx x (sideQuot_mem_holeFreeTorus.2 hx)
  have hregq : ∀ x ∈ holeFree, 1 ≤ |x 0| → x ∈ regularSet holeQuot := fun x hx ht =>
    mem_regularSet_holeQuot hq hreg hF hqx' hx ht
  have : LocallyCompactSpace holeFreeTorus := ChartedSpace.locallyCompactSpace E3 holeFreeTorus
  have : SigmaCompactSpace holeFreeTorus :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨W, hW⟩ := exists_periodicWalls cellMap_add_two_mul fun k =>
    exists_cellWall (isOpenEmbedding_cellMap k) fun x hx ht => mem_regularSet_cellMap hregq k hx ht
  obtain ⟨U, g, C, hU, hfr, hEU, hgc, hgi, hend, hslab, hbd, haxis⟩ :=
    exists_gridFrame_of_walls hW hregq
  obtain ⟨G, C', hC', hGend, hGaxis⟩ :=
    exists_homeomorph_of_frame hU hfr hEU hgc hgi hend hslab hbd
  refine exists_straightened_of_bounded hh hreg G (by norm_num : (1 : ℝ) ≤ 4) hC' hGend
    fun x hx => ?_
  have hx0 := planeProj_eq_zero_of_mem_handleCore hx
  have hr : cylinderRadius (x - cellVec gridCentre 0) = 3 / 2 := by
    rw [cylinderRadius_sub_cellVec, hx0, zero_sub, norm_neg, norm_gridCentre_zero]
  have hband : x - cellVec gridCentre 0 ∈ wallBand (W 0).width :=
    roundWall_subset_wallBand (W 0).width_pos hr
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := h ∘ gridChart gridCentre W) ?_
    (((hGaxis x hx0).trans (haxis x hx0)).fun_comp h)
  have ho : x ∈ gridOutside := fun l => by
    rcases eq_or_ne l 0 with rfl | hne
    · rw [hr]; norm_num
    · by_contra hl
      exact hne (eq_of_near gridCentre_pairwise ((not_lt.1 hl).trans_lt (by norm_num))
        (hr.trans_lt (by norm_num)))
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := q ∘ holeQuot ∘ gridChart gridCentre W)
    ((mem_regularSet_holeQuot_gridChart hregq (.inr ⟨0, hband⟩) ho).comp (g := q)
      (hg := hq _)) ?_
  have hopen : IsOpen ((fun y : E3 => y - cellVec gridCentre 0) ⁻¹' wallBand (W 0).width) :=
    (isOpen_wallBand _).preimage (continuous_id.sub continuous_const)
  filter_upwards [hopen.mem_nhds hband] with y hy
  have hi := (W 0).mapsTo_chart hy
  rw [comp_apply, comp_apply, comp_apply, gridChart_band gridCentre_pairwise W hy,
    hqx' _ (add_cellVec_mem_holeFree hi 0), hFid, id, Cone.join_planeProj]
  rw [mem_ball, dist_eq_norm, ← cylinderRadius_sub_cellVec, add_sub_cancel_right]
  exact hi.2.trans (by norm_num)

end Canon.Smoothing

end
