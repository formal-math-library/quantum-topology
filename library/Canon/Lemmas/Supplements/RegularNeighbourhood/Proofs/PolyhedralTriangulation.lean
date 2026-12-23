/-
Triangulations of a space embedded in a compact polyhedron.
-/
import Canon.Bridge.Proofs.PL.FaceHull
import Canon.Bridge.Proofs.PiecewiseLinear.CommonTriangulation
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Punctured
import Canon.Lemmas.Knot.SphereBridge
import Canon.FurtherTheorems.CurvedNeighbourhood
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Triangulations from an embedding in a compact polyhedron

Let `i` be an embedding of a space `M` onto a compact polyhedron without finitely many of its
points.  Every subset of `M` that `i` carries onto a compact polyhedron is a finite subcomplex of a
triangulation of `M`.

## Main results

* `Supplements.RegularNeighbourhood.nonempty_subcomplexTriangulation`.
* `Supplements.RegularNeighbourhood.nonempty_subcomplexTriangulation_onePoint`: the case of
  three-space and of the 3-sphere, for a homeomorphism from the one-point compactification of
  three-space onto a compact polyhedron.
-/

open Set Geometry Geometry.SimplicialComplex Topology

namespace Supplements.RegularNeighbourhood

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- If `i` embeds `M` onto a compact polyhedron without finitely many of its points, then a subset
of `M` whose image is a compact polyhedron is a finite subcomplex of a triangulation of `M`. -/
theorem nonempty_subcomplexTriangulation {S : Set F} {V : Finset F} (hS : IsCompactPolyhedron S)
    (hV : ↑V ⊆ S) {i : M → F} (hi : IsEmbedding i) (hr : range i = S \ V) {X : Set M}
    (hX : IsCompactPolyhedron (i '' X)) : Nonempty (SubcomplexTriangulation X F) := by
  have hXr : i '' X ⊆ S \ V := hr ▸ image_subset_range i X
  obtain ⟨K, hK, rfl, hB⟩ := Canon.CommonTriangulation.exists_triangulation hS
    (B := fun o : Option V ↦ o.elim (i '' X) fun v ↦ {v.1})
    (Option.rec hX fun v ↦ by
      simpa using Canon.GluingSpines.isCompactPolyhedron_convexHull (finite_singleton v.1))
    (Option.rec (hXr.trans sdiff_subset) fun v ↦ singleton_subset_iff.2 (hV v.2))
  have hVK : ∀ v ∈ V, {v} ∈ K.faces := fun v hv ↦ by
    obtain ⟨s, ⟨hs, hsv⟩, -⟩ := mem_iUnion₂.1 ((hB (some ⟨v, hv⟩)).ge (mem_singleton v))
    rwa [← (Finset.subset_singleton_iff.1 (Finset.coe_subset.1 (hsv.trans_eq
      (Finset.coe_singleton v).symm))).resolve_left (K.nonempty_of_mem_faces hs).ne_empty]
  obtain ⟨T, hT, hTs, -, hTK, hfin⟩ := Canon.Ends.exists_triangulation_off hK hVK
  choose! U hU hUf using hfin
  -- the faces inside the image cover it
  have hcover : ∀ x ∈ i '' X, ∃ s ∈ T.complex.faces, x ∈ convexHull ℝ (s : Set F) ∧
      convexHull ℝ (s : Set F) ⊆ i '' X := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace T.complex (hTs.ge (hXr hx))
    obtain ⟨r, hr, hsr⟩ := hTK s hs
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 ((hB none).ge hx)
    refine ⟨s, hs, Canon.openFace_subset_convexHull s hxs, fun y hy ↦
      (hB none).le (mem_iUnion₂.2 ⟨t, ht, ?_⟩)⟩
    exact Canon.convexHull_subset_of_openFace_mem hr ht.1 ((subset_convexHull ℝ _).trans hsr)
      hxs hxt hy
  let L : SimplicialComplex ℝ F :=
    { faces := {s ∈ T.complex.faces | convexHull ℝ (s : Set F) ⊆ i '' X}
      isRelLowerSet_faces := fun s hs ↦ ⟨T.complex.nonempty_of_mem_faces hs.1, fun t ht hne ↦
        ⟨T.complex.down_closed hs.1 ht hne, (convexHull_mono (Finset.coe_subset.2 ht)).trans hs.2⟩⟩
      indep := fun hs ↦ T.complex.indep hs.1
      inter_subset_convexHull := fun hs ht ↦ T.complex.inter_subset_convexHull hs.1 ht.1 }
  have hL : L.space = i '' X := by
    refine Subset.antisymm (iUnion₂_subset fun s hs ↦ hs.2) fun x hx ↦ ?_
    obtain ⟨s, hs, hxs, hsX⟩ := hcover x hx
    exact mem_space_iff.2 ⟨s, ⟨hs, hsX⟩, hxs⟩
  let e : ↥(K.space \ (V : Set F)) ≃ₜ M := (hi.toHomeomorph.trans (.setCongr hr)).symm
  refine ⟨{
    complex := T.complex
    homeo := T.homeo.trans e
    isStarFinite := fun v hv ↦ ?_
    subcomplex := L
    subcomplex_le := fun s hs ↦ hs.1
    finite_subcomplex := ?_
    image_subcomplex := ?_ }⟩
  · have hvT : v ∈ T.complex.space := T.complex.vertices_subset_space hv
    exact (hUf v hvT).subset fun s hs ↦
      ⟨hs.1, v, subset_convexHull ℝ _ hs.2, mem_of_mem_nhds (hU v hvT)⟩
  · have hc := Canon.GluingSpines.isCompact_of_isCompactPolyhedron hX
    obtain ⟨t, ht, hXt⟩ := hc.elim_nhds_subcover U fun x hx ↦ hU x (hTs.ge (hXr hx))
    refine (t.finite_toSet.biUnion fun x hx ↦ hUf x (hTs.ge (hXr (ht x hx)))).subset fun s hs ↦ ?_
    obtain ⟨v, hv⟩ := T.complex.nonempty_of_mem_faces hs.1
    have hvs := subset_convexHull ℝ (s : Set F) hv
    obtain ⟨x, hx, hvx⟩ := mem_iUnion₂.1 (hXt (hs.2 hvs))
    exact mem_iUnion₂.2 ⟨x, hx, hs.1, v, hvs, hvx⟩
  · ext x
    have hx : ((T.homeo.trans e).symm x).1 = i x :=
      (hT (T.homeo.symm (e.symm x))).symm.trans (by rw [T.homeo.apply_symm_apply]; rfl)
    rw [(T.homeo.trans e).image_eq_preimage_symm, mem_preimage, mem_ofPred_eq, hx, hL,
      hi.injective.mem_set_image]

/-- Let `Θ` be a homeomorphism from the one-point compactification of three-space onto a compact
polyhedron, and let `X` be a subset of three-space that `Θ` carries onto a compact polyhedron.  Then
`X` is a finite subcomplex of a triangulation of three-space, and its image under inverse
stereographic projection is one of a triangulation of the 3-sphere. -/
theorem nonempty_subcomplexTriangulation_onePoint {S : Set F} (hS : IsCompactPolyhedron S)
    (Θ : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ S) {X : Set (EuclideanSpace ℝ (Fin 3))}
    (hX : IsCompactPolyhedron (Subtype.val '' (Θ '' (OnePoint.some '' X)))) :
    Nonempty (SubcomplexTriangulation X F) ∧
      Nonempty (SubcomplexTriangulation (Knot.stereoInv '' X) F) := by
  let j := Subtype.val ∘ Θ
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp Θ.isEmbedding
  have hr : range j = S := by simp [j, range_comp]
  let ψ := OnePoint.equivOfIsEmbeddingOfRangeEq _ _ Knot.isOpenEmbedding_stereoInv.isEmbedding
    Knot.range_stereoInv_eq_compl_pole
  rw [← image_comp] at hX
  refine ⟨nonempty_subcomplexTriangulation (V := {j OnePoint.infty}) hS ?_
    (hj.comp OnePoint.isOpenEmbedding_coe.isEmbedding) ?_ (image_comp j _ X ▸ hX),
    nonempty_subcomplexTriangulation (V := ∅) hS (by simp) (hj.comp ψ.symm.isEmbedding)
      (by simp [range_comp j, hr]) ?_⟩
  · simp [← hr]
  · rw [← hr, range_comp, ← OnePoint.compl_infty, image_compl_eq_range_sdiff_image hj.injective]
    simp
  · have h : Knot.stereoInv '' X = ψ '' (OnePoint.some '' X) := by rw [image_image]; rfl
    rwa [image_comp, h, ψ.image_eq_preimage_symm, image_preimage_eq _ ψ.symm.surjective]

end Supplements.RegularNeighbourhood
