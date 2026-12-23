import Canon.Manifold3.TopologicalHaken.Proofs.ClosedInput
import Canon.Manifold3.VirtualFibringCriterion.Proofs.TriangulationExists

/-!
# A list for a manifold

The simplices of a finite triangulation, with the vertices moved up by one, are the members of a
list with the same space; keeping the members with four labels gives a list of tetrahedra.

## Main results

* `LowDimensionalTopology.exists_isTetrahedronList_homeomorph`.
-/

open Set Topology AbstractSimplicialComplex
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces.Haken (shiftLabels isEmbedding_shiftLabels quadList)

namespace LowDimensionalTopology

/-- Putting a zero before the coordinates carries a face to the face of the moved vertices. -/
theorem image_shiftLabels_closedFace {N : ℕ} (s : Finset (Fin N)) :
    shiftLabels '' closedFace s = closedFace (s.map (Fin.succEmb N)) := by
  refine subset_antisymm (image_subset_iff.2 fun x hx => ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩)
    fun y hy => ⟨fun i => y i.succ, ⟨⟨fun i => hy.1.1 _, ?_⟩, fun i hi => hy.2 _ (by simpa)⟩,
      funext fun i => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [shiftLabels]
    · simpa [shiftLabels] using hx.1.1 j
  · simpa [shiftLabels, Fin.sum_univ_succ] using hx.1.2
  · revert hi
    refine Fin.cases (fun _ => by simp [shiftLabels]) (fun j hj => ?_) i
    simp only [shiftLabels, Fin.cons_succ]
    exact hx.2 j (by simpa using hj)
  · have h := hy.1.2
    rwa [Fin.sum_univ_succ, hy.2 0 (by simp [Fin.succ_ne_zero]), zero_add] at h
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [shiftLabels] using (hy.2 0 (by simp [Fin.succ_ne_zero])).symm
    · simp [shiftLabels]

/-- **A compact 3-manifold is the space of a list of tetrahedra.** -/
theorem exists_isTetrahedronList_homeomorph {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ P, IsTetrahedronList P ∧ Nonempty (tetrahedraSpace P ≃ₜ M) := by
  classical
  obtain ⟨T⟩ := Manifold3.nonempty_triangulationB hM
  let c : ℕ × List (List ℕ) := (T.numVertices, (T.faces.toFinite.toFinset.toList).map
    fun s => ((s.map (Fin.succEmb T.numVertices)).toList).map Fin.val)
  have himage : shiftLabels '' (⋃ s ∈ T.faces, closedFace s) = tetrahedraSpace c := by
    have hfilter : ∀ s : Finset (Fin T.numVertices),
        (Finset.univ.filter fun v : Fin (T.numVertices + 1) =>
          (v : ℕ) ∈ ((s.map (Fin.succEmb T.numVertices)).toList).map Fin.val) =
          s.map (Fin.succEmb T.numVertices) := fun s => by
      ext v
      simp [Fin.val_inj]
    simp only [image_iUnion, image_shiftLabels_closedFace]
    ext x
    simp only [mem_iUnion₂, tetrahedraSpace, c, List.mem_map, Finset.mem_toList,
      Finite.mem_toFinset]
    constructor
    · rintro ⟨s, hs, hx⟩
      exact ⟨_, ⟨s, hs, rfl⟩, by rwa [hfilter]⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      exact ⟨s, hs, by rwa [hfilter] at hx⟩
  let e : tetrahedraSpace c ≃ₜ M := ((Homeomorph.setCongr himage.symm).trans
    (isEmbedding_shiftLabels.homeomorphImage _).symm).trans T.toHomeomorph
  obtain ⟨q⟩ := NormalSurfaces.Haken.nonempty_homeomorph_quadList
    (hM.of_homeomorph e.symm)
  exact ⟨quadList c, NormalSurfaces.Haken.isTetrahedronList_quadList, ⟨q.trans e⟩⟩

end LowDimensionalTopology
