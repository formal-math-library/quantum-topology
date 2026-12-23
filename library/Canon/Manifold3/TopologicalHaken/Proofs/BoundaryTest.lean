/-
Recognition of Haken manifolds with boundary from lists.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.SphereComponents
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryCriterion
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold

/-!
# Recognition with boundary

A manifold of the promise with boundary is Haken exactly when it is no ball, that is, when some
boundary component is no sphere, that is, when some edge cocycle mod 2 on the sides is not exact.

## Main results

* `NormalSurfaces.Haken.hasSideList_iff_boundary_nonempty`.
* `NormalSurfaces.Haken.isPi1Haken_iff_hasExactSidesList`.
-/

open Set Topology Metric Manifold3

namespace NormalSurfaces.Haken

variable {c : ℕ × List (List ℕ)}

/-- There is a side exactly when the manifold has boundary. -/
theorem hasSideList_iff_boundary_nonempty
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) :
    hasSideList c = true ↔ (TopManifold.boundary 3 (tetrahedraSpace c)).Nonempty := by
  obtain ⟨e⟩ := nonempty_homeomorph_sideSpace hM
  rw [hasSideList_iff]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.1
      (show 0 < u.card by rw [(Canon.TriangleSurface.mem_boundaryTriangles.1 hu).1]; norm_num)
    have h : Canon.unitVertex v ∈ (spanComplex (↑(Canon.TriangleSurface.boundaryTriangles
        (quadSets c)) : Set (Finset (Fin (c.1 + 1))))).space := by
      rw [space_spanComplex, mem_iUnion₂]
      exact ⟨u, Finset.mem_coe.2 hu, single_mem_stdSimplex ℝ v, fun w hw => by
        simp [Canon.unitVertex_apply, show w ≠ v from fun h => hw (h ▸ hv)]⟩
    exact ⟨_, (e.symm ⟨_, h⟩).2⟩
  · rintro ⟨x, hx⟩
    have h := (e ⟨x, hx⟩).2
    have h' := space_spanComplex.subset h
    rw [mem_iUnion₂] at h'
    obtain ⟨u, hu, -⟩ := h'
    exact ⟨u, Finset.mem_coe.1 hu⟩

/-- Homeomorphisms carry components to components. -/
theorem image_connectedComponent_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (x : X) : h '' connectedComponent x = connectedComponent (h x) := by
  simpa only [connectedComponentIn_univ, image_univ, h.range_coe] using
    h.image_connectedComponentIn (mem_univ x)

/-- **With boundary, Haken is the failure of exactness on the sides.** -/
theorem isPi1Haken_iff_hasExactSidesList
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    [ConnectedSpace (tetrahedraSpace c)]
    (ho : Nonempty (TopManifold.Orientation 3 (tetrahedraSpace c)))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace c)) (hside : hasSideList c = true) :
    IsPi1Haken (tetrahedraSpace c) ↔ hasExactSidesList c = false := by
  have : CompactSpace (tetrahedraSpace c) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [← space_spanComplex_members]
    exact finite_faces_spanComplex.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull ℝ
  have hb := (hasSideList_iff_boundary_nonempty hM).1 hside
  obtain ⟨e⟩ := nonempty_homeomorph_sideSpace hM
  let e' := (Homeomorph.setCongr hM.boundary_eq_other.symm).trans e
  have hS : Canon.IsClosedTopologicalManifold 2
      (spanComplex (↑(Canon.TriangleSurface.boundaryTriangles (quadSets c)) :
        Set (Finset (Fin (c.1 + 1))))).space := by
    have hb₀ := hM.toOther.isClosedTopologicalManifold_boundary (m := 1)
    have := hb₀.compactSpace
    have := hb₀.t2Space
    have := hb₀.secondCountable
    refine ⟨e'.compactSpace, e'.t2Space, e'.symm.secondCountableTopology,
      Canon.manifoldBoundary_eq_empty_iff.1 ?_⟩
    rw [← Canon.image_manifoldBoundary e', Canon.manifoldBoundary_eq_empty_iff.2
      hb₀.interior_eq_univ,
      image_empty]
  let D := TopManifold.boundary 3 (tetrahedraSpace c)
  rw [isPi1Haken_iff_exists_component_not_sphere hM ho hirr hb, ← Bool.not_eq_true,
    hasExactSidesList_iff, hasExactCocycles_iff_spheres finite_faces_spanComplex hS]
  have hcomp : ∀ x : D, Nonempty (connectedComponentIn D x.1 ≃ₜ connectedComponent (e x)) :=
    fun x => ⟨(Homeomorph.setCongr (connectedComponentIn_eq_image x.2)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
        ((e.image _).trans (Homeomorph.setCongr (image_connectedComponent_homeomorph e x))))⟩
  constructor
  · rintro ⟨x, hx, hxs⟩ h
    obtain ⟨f⟩ := hcomp ⟨x, hx⟩
    obtain ⟨g⟩ := h (e ⟨x, hx⟩)
    exact hxs.false (f.trans g)
  · intro h
    obtain ⟨y, hy⟩ := not_forall.1 h
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f⟩ := hcomp x
    exact ⟨x.1, x.2, ⟨fun g => hy ⟨f.symm.trans g⟩⟩⟩

end NormalSurfaces.Haken
