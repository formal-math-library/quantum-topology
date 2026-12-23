/-
The first surface of a closed Haken manifold, flat in its list.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.InjectiveCoordinates
import Canon.Lemmas.NormalSurfaces.Haken.Realise
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutGluing
import Canon.Manifold3.Hierarchy.Proofs.First.DoubleGluing
import Canon.Manifold3.Hierarchy.Proofs.First.SeamFreeSurface
import Canon.Manifold3.Hierarchy.Proofs.InputPieces
import Canon.Manifold3.Hierarchy.Proofs.SummandWitness
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCase
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Coordinates

/-!
# The first surface of a closed manifold

A closed Haken manifold has a connected witness that is injective on fundamental groups, hence
coordinates of a connected two-sided injective surface, no sphere, in the gluing of its list.  The
flat surface of these coordinates is a connected witness in the list.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_first_surface_of_closed`.
-/

open Set Topology Metric NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- **The first surface of a closed Haken manifold, flat in its list.** -/
theorem exists_first_surface_of_closed {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hH : IsTopologicalHaken (tetrahedraSpace d))
    (hb : TopManifold.boundary 3 (tetrahedraSpace d) = ∅) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ IsTopologicalHaken.IsWitness (flatSet V y) ∧
      IsConnected (flatSet V y) := by
  obtain ⟨hcpt, hcon, hM, ⟨o⟩, hirr, W, hW⟩ := id hH
  have := hM.t2Space
  have hdc : IsTriangulatedClosedManifold d :=
    ⟨hd, TopManifold.isClosedManifold_iff_isTopologicalManifold.2 ⟨hM, hcpt, hb⟩⟩
  obtain ⟨V, hlab, hVi, hset, htwo, hconn, hspace⟩ := exists_listedTetrahedra hdc
  obtain ⟨g, hg⟩ := exists_isPairingOf hVi htwo
  obtain ⟨e₀, he₀⟩ := hg.exists_homeomorph hVi htwo hconn
  let e : g.space ≃ₜ tetrahedraSpace d := e₀.trans (Homeomorph.setCongr hspace.symm)
  have he : ∀ t z, (e (Quot.mk g.Glued ⟨t, z⟩) : Fin (d.1 + 1) → ℝ) = placeMap V t z := fun t z =>
    (he₀ ⟨t, z⟩).trans (toRealisation_eq_placeMap t z)
  have hcl : TopManifold.IsClosedManifold 3 g.space := hdc.2.of_homeomorph e.symm
  have hin : IsHakenInput g :=
    ⟨e.symm.surjective.connectedSpace e.symm.continuous, hcl,
      (nonempty_orientation_congr e).2 ⟨o⟩,
      hirr.of_isOpenEmbedding_of_isClosed_range e.isOpenEmbedding
        e.isClosedEmbedding.isClosed_range⟩
  have hor := isOrientableManifold_of_orientation hM o
  -- the connected injective witness
  have hbg := hcl.boundary_eq_empty
  have hgM := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hcl).1
  have hgo := hor.of_homeomorph e.symm
  have hPi : Manifold3.IsPi1Haken g.space := by
    have hW' := isWitness_image_of_isOpenEmbedding hW e.symm.isOpenEmbedding
      e.symm.isClosedEmbedding.isClosed_range hgM
    have hinj := isPi1Injective_of_isWitness hgM hW'
    obtain ⟨hp, h2, -, hS, hSb', hScl, ⟨z, hz⟩, hsph, hproj, -⟩ := hW'
    have := hcl.1
    refine ⟨hcl.1, hin.connected, hgM, hin.orientable, hin.irreducible, _,
      isWitness_of_sufficientlyLarge (isWitness_connectedComponentIn hgM hScl.isCompact
        (h2.toOther hgM hS) hS.toOther (eq_empty_of_forall_notMem fun y hy => ?_) hinj hz
        (not_nonempty_iff.1 (hsph z hz)) ⟨fun φ => hproj z hz
          (Canon.nonempty_homeomorph_realProjectivePlane_iff.1 ⟨φ⟩)⟩)⟩
    have := hSb' y (hS.boundary_eq_other ▸ hy)
    rw [hbg] at this
    exact this
  -- the coordinates
  have := hin.connected
  have := g.t2Space_space
  have := g.compactSpace_space
  have := hgM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace g.space).toNonempty
  have hnum : g.numberList = listedGluing d :=
    hg.numberList_eq_listedGluing hlab hVi htwo
  obtain ⟨x, hx⟩ := exists_isLeastDeveloping_of_isPi1Haken g hdc hnum hin hPi x₀
  have hrev := g.hasNoReversedEdge_of_isClosedManifold hcl
  obtain ⟨y, hy, hycon, hyco, hyne, -, hyinj⟩ := exists_injective_coordinates hrev x₀
    (fun a ha => hin.eq_one_of_mul_self hPi ha) hx.matching hx.compatible hx.octagonFree
    hx.develops hx.not_spherical
  refine ⟨V, y, fun t b => (hlab t).2 b, hg.isLabelledNumbers hVi htwo hconn hy hset, ?_⟩
  -- the surface
  obtain ⟨ν, hν⟩ := hyco
  obtain ⟨C, hC, -⟩ := exists_flatCut hy hν
  have hS : g.HasPieceCoordinates C.surface y :=
    hC.symm ▸ Retriangulate.hasPieceCoordinates_flatSurface hy
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1
    (isConnected_of_hasPieceCoordinates hS hycon fun t => by simp [hy.octagon])
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  choose ch hch using exists_planeChart_of_hasPieceCoordinates hS
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
    { atlas := univ
      chartAt := fun z => (ch z).symm.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun z => ⟨hch z, mem_univ _⟩
      chart_mem_atlas := fun _ => mem_univ _ }
  have hrange : (range fun z : C.surface => C.collar (z, 0)) = flatSurface y g := by
    simp only [C.collar_zero, Subtype.range_coe, hC]
  have h := isWitness_of_collar hgo C.isOpenEmbedding (hbg ▸ disjoint_empty _)
    (fun h => hyne ((nonempty_sphere_iff_of_candidate hcl
      (Finset.sum_eq_zero fun t _ => by simp [hy.octagon]) hycon hS).1 h))
    (by rw [hrange]; exact hyinj _ (hC ▸ hS))
  rw [hrange] at h
  have hflat : flatSet V y = e '' flatSurface y g := by
    ext p
    simp only [flatSet, mem_ofPred_eq, flatSurface, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, z, ⟨k, j, hj, hz⟩, hp⟩
      exact ⟨_, ⟨t, k, j, hj, z, mem_flatPiece_iff.2 (sub_eq_zero.1 hz), rfl⟩,
        Subtype.ext ((he t z).trans hp)⟩
    · rintro ⟨_, ⟨t, k, j, hj, z, hz, rfl⟩, rfl⟩
      exact ⟨t, z, ⟨k, j, hj, sub_eq_zero.2 (mem_flatPiece_iff.1 hz)⟩, (he t z).symm⟩
  rw [hflat]
  exact ⟨isWitness_image_of_isOpenEmbedding h.1 e.isOpenEmbedding
      e.isClosedEmbedding.isClosed_range hM,
    h.2.image _ e.continuous.continuousOn⟩

end NormalSurfaces.Haken.Hierarchy
