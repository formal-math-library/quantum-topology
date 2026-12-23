import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Discs
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Space

/-!
# The faces of the surfaces of a layout

The triangles over a layout fall into the white and the black faces, two of which share no
triangle.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.mem_triangles_iff`: the faces take up all triangles.
* `Canon.UnorientedDiagram.Layout.IsValid.sameRegion_of_mem_mem`: two faces share no triangle.
-/

noncomputable section

namespace Canon.UnorientedDiagram.Layout

open Finset TriangleSurface Canon.Flyping

variable {D : UnorientedDiagram} {P : D.Layout}

/-- The triangles of one region are triangles of the surfaces. -/
theorem regionTriangles_subset (s : ℤ × ℤ) : P.regionTriangles s ⊆ P.triangles := by
  classical
  exact union_subset_union (image_subset_image (filter_subset _ _))
    (image_subset_image (filter_subset _ _))

/-- The triangles over a region do not depend on the square that names it. -/
theorem regionTriangles_congr {s s' : ℤ × ℤ} (e : P.SameRegion s s') :
    P.regionTriangles s = P.regionTriangles s' := by
  classical
  have : ∀ x, P.SameRegion x s ↔ P.SameRegion x s' :=
    fun x => ⟨fun g => g.trans e, fun g => g.trans e.symm⟩
  simp only [regionTriangles, this]

namespace IsValid

variable (hP : P.IsValid)
include hP

omit hP in
/-- The middle vertex of a triangle over a region lies over that region. -/
theorem exists_hub_mem {s : ℤ × ℤ} {t : Finset (Spot D)} (ht : t ∈ P.regionTriangles s) :
    ∃ u, hub D u ∈ t ∧ P.SameRegion u s ∧ ∀ y ∈ t, y.IsHub → y = hub D u := by
  simp only [regionTriangles, mem_union, mem_image, mem_filter, mem_univ, true_and] at ht
  rcases ht with ⟨a, ⟨-, hr⟩, rfl⟩ | ⟨k, hr, rfl⟩
  · refine ⟨a.1, by simp [sideTriangle], hr, fun y hy hh => ?_⟩
    simp only [sideTriangle, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [rfl, absurd hh (not_isHub_spotAt _ _), absurd hh (not_isHub_spotAt _ _)]
  · refine ⟨squareAt (P.crossingPoint k.1) k.2, by simp [wallTriangle], hr, fun y hy hh => ?_⟩
    simp only [wallTriangle, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    exacts [rfl, hh.elim, hh.elim]

/-- Two squares with one middle vertex are in one region. -/
theorem sameRegion_of_hub_eq {u u' : ℤ × ℤ} (e : hub D u = hub D u') : P.SameRegion u u' := by
  by_cases hu : u ∈ box D
  · rw [hub_eq_hub hu e.symm]; exact .refl u
  by_cases hu' : u' ∈ box D
  · rw [hub_eq_hub hu' e]; exact .refl u'
  exact hP.sameRegion_outside hu hu'

/-- **Two faces share no triangle.** -/
theorem sameRegion_of_mem_mem {s s' : ℤ × ℤ} {t : Finset (Spot D)}
    (ht : t ∈ P.regionTriangles s) (ht' : t ∈ P.regionTriangles s') : P.SameRegion s s' := by
  obtain ⟨u, hu, hus, huniq⟩ := exists_hub_mem ht
  obtain ⟨u', hu', hus', -⟩ := exists_hub_mem ht'
  exact hus.symm.trans ((hP.sameRegion_of_hub_eq (huniq _ hu' (isHub_hub u')).symm).trans hus')

/-- The regions are told apart by their triangles. -/
theorem regionTriangles_eq_iff {s s' : ℤ × ℤ} :
    P.regionTriangles s = P.regionTriangles s' ↔ P.SameRegion s s' := by
  refine ⟨fun e => ?_, regionTriangles_congr⟩
  obtain ⟨t, ht⟩ := (hP.isConnected_cutRegion s).1
  have hm : t.image Prod.fst ∈ P.regionTriangles s := by
    rw [regionTriangles_eq_image]; exact mem_image_of_mem _ ht
  exact hP.sameRegion_of_mem_mem hm (e ▸ hm)

omit hP in
/-- A vertex over a lattice point with no drawn side lies over one region. -/
theorem sameRegion_of_forall_not_isSide {v : ℤ × ℤ} (hv : ∀ d, ¬P.IsSide v d) (q q' : Fin 4) :
    P.SameRegion (squareAt v q) (squareAt v q') := by
  have := sameRegion_tag (P := P) v q
  have h' := sameRegion_tag (P := P) v q'
  rw [show P.tag v q = P.tag v q' by simp [tag, hv]] at this
  exact this.trans h'.symm

variable (h : D.IsAlternating)

/-- **The white and black faces take up all triangles.** -/
theorem mem_triangles_iff (hn : 0 < D.numCrossings) {t : Finset (Spot D)} :
    t ∈ P.triangles ↔ ∃ k, t ∈ P.whiteFace k ∨ t ∈ P.blackFace k := by
  classical
  refine ⟨fun ht => ?_, fun ⟨k, hk⟩ => hk.elim (fun g => regionTriangles_subset _ g)
    fun g => regionTriangles_subset _ g⟩
  obtain ⟨u, hu⟩ : ∃ u, t ∈ P.regionTriangles u := by
    rcases mem_union.1 ht with ht | ht
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
      exact ⟨a.1, mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨ha, .refl _⟩))⟩
    · obtain ⟨k, -, rfl⟩ := mem_image.1 ht
      exact ⟨squareAt (P.crossingPoint k.1) k.2,
        mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, .refl _⟩))⟩
  obtain ⟨x, hx⟩ := hP.exists_sameRegion_sector hn u
  obtain ⟨k, hk⟩ := exists_corner_square x
  rw [regionTriangles_congr hx] at hu
  exact ⟨k, hk.imp (fun e => by rw [whiteFace, ← e]; exact hu)
    fun e => by rw [blackFace, ← e]; exact hu⟩

variable (hsph : (Frame.ofDiagram h).IsSpherical)
include hsph

/-- **The white faces are the orbits of the white corners.** -/
theorem whiteFace_eq_iff {k l : Fin D.numCrossings × Bool} :
    P.whiteFace k = P.whiteFace l ↔
      Relation.EqvGen (fun a b => (Frame.ofDiagram h).whiteNext a = b) k l :=
  hP.regionTriangles_eq_iff.trans (hP.sameRegion_whiteSquare_iff h hsph)

/-- **The black faces are the orbits of the black corners.** -/
theorem blackFace_eq_iff {k l : Fin D.numCrossings × Bool} :
    P.blackFace k = P.blackFace l ↔
      Relation.EqvGen (fun a b => (Frame.ofDiagram h).under a = b) k l :=
  hP.regionTriangles_eq_iff.trans (hP.sameRegion_blackSquare_iff h hsph)

end IsValid

end Canon.UnorientedDiagram.Layout
