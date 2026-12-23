/-
Triangulations by ideal triangles come from triangulations by closed triangles.
-/
import Canon.Lemmas.QuantumTrace.Components.FaceChainReindex
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# Closing the triangles of an ideal triangulation

Closed triangles glued onto a surface give an ideal triangulation of the surface without their
corners (`Surface.PuncturedIdealTriangulation.toIdealTriangulation`).  On a compact surface every
ideal triangulation of the complement of finitely many points arises in this way.

## Main result

* `Surface.IdealTriangulation.exists_toIdealTriangulation_eq`
-/

open Set Topology

namespace Surface.IdealTriangulation

variable {K F E : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K}

/-- **Ideal triangles close up.**  Every triangulation by ideal triangles of a compact surface
without finitely many points comes from closed triangles glued onto the surface. -/
theorem exists_toIdealTriangulation_eq (hP : P.Finite) (T : IdealTriangulation (Pᶜ : Set K) F E) :
    ∃ T' : PuncturedIdealTriangulation K P F E, T'.toIdealTriangulation = T := by
  have := T.finite_faces
  have hj : IsOpenEmbedding fun z => (T.toHomeomorph z : K) :=
    hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding
  have hr : range (fun z => (T.toHomeomorph z : K)) = Pᶜ :=
    (T.toHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe
  obtain ⟨T', hs, hf⟩ := IdealRealization.exists_puncturedIdealTriangulation_of_isOpenEmbedding
    T.side_le_two T.side_surjective hP hj hr (by rw [hr]; exact dense_compl_of_finite hP)
    (IdealRealization.ncard_eq_card_quot_cornerGlued T.side_le_two hP hj hr).ge
  exact ⟨T', ext_faceMap hs fun f x => Subtype.ext (hf f x)⟩

end Surface.IdealTriangulation
