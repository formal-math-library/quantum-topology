import Canon.Other.Proofs.Lemmas.Manifold.PL.Displace
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Cut

/-!
# The complex of embedded triangles

The faces of embedded triangles make a simplicial complex. In a refinement of such triangles a
face that meets a face of one of them inside lies in it.

## Main definitions

* `Canon.PLDisc.IsEmbedded.complex`

## Main results

* `Canon.PLDisc.IsEmbedded.of_subset_faces`
* `Canon.PLDisc.IsSurfaceRefinement.convexHull_subset_of_mem`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : Finset (Finset E)}

/-- The complex of the faces of embedded triangles. -/
def IsEmbedded.complex (h : IsEmbedded T id) : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ t ∈ T, s ⊆ t}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hu hne => ⟨hne, let ⟨t, ht, hst⟩ := hs.2; ⟨t, ht, hu.trans hst⟩⟩⟩
  indep := fun ⟨_, _, ht, hst⟩ =>
    AffineIndependent.mono (h.affineIndependent _ ht) (coe_subset.2 hst)
  inter_subset_convexHull := by
    rintro s u ⟨-, t, ht, hst⟩ ⟨-, t', ht', hut⟩ z ⟨hzs, hzu⟩
    have inter : ∀ {r : Finset E}, r ∈ T → ∀ {p q : Finset E}, p ⊆ r → q ⊆ r →
        z ∈ convexHull ℝ (p : Set E) → z ∈ convexHull ℝ (q : Set E) →
        z ∈ convexHull ℝ ((p ∩ q : Finset E) : Set E) := fun hr p q hp hq hzp hzq => by
      rw [coe_inter, AffineIndependent.convexHull_inter'
        (AffineIndependent.mono (h.affineIndependent _ hr) (coe_subset.2 (union_subset hp hq)))]
      exact ⟨hzp, hzq⟩
    have hzz : z ∈ convexHull ℝ ((t ∩ t' : Finset E) : Set E) := by
      simpa using h.convexHull_inter t ht t' ht'
        ⟨by simpa using convexHull_mono (coe_subset.2 hst) hzs,
          by simpa using convexHull_mono (coe_subset.2 hut) hzu⟩
    have hzs' := inter ht hst inter_subset_left hzs hzz
    have hfin := inter ht' ((inter_subset_right).trans inter_subset_right) hut hzs' hzu
    rw [← coe_inter]
    exact convexHull_mono (coe_subset.2 (inter_subset_inter_right inter_subset_left)) hfin

/-- The faces of the complex. -/
theorem IsEmbedded.mem_complex {h : IsEmbedded T id} {s : Finset E} :
    s ∈ h.complex.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t := Iff.rfl

/-- The complex is finite. -/
theorem IsEmbedded.finite_complex (h : IsEmbedded T id) : h.complex.faces.Finite :=
  (T.biUnion powerset).finite_toSet.subset fun _ ⟨_, t, ht, hst⟩ =>
    mem_biUnion.2 ⟨t, ht, mem_powerset.2 hst⟩

/-- Triangles among the faces of a simplicial complex are embedded. -/
theorem IsEmbedded.of_subset_faces {K : Geometry.SimplicialComplex ℝ E}
    (h3 : ∀ t ∈ T, t.card = 3) (hT : ∀ t ∈ T, t ∈ K.faces) : IsEmbedded T id :=
  ⟨h3, fun t ht => K.indep (hT t ht), fun s hs t ht => by
    simpa using K.inter_subset_convexHull (hT s hs) (hT t ht)⟩

/-- The complex covers what the triangles cover. -/
theorem IsEmbedded.complex_space (h : IsEmbedded T id) :
    h.complex.space = ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
  ext z
  simp only [Geometry.SimplicialComplex.mem_space_iff, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨_, ⟨_, t, ht, hst⟩, hz⟩ => ⟨t, ht, convexHull_mono (coe_subset.2 hst) hz⟩,
    fun ⟨t, ht, hz⟩ => ⟨t, ⟨card_pos.1 (by rw [h.card_eq t ht]; norm_num), t, ht, subset_rfl⟩, hz⟩⟩

/-- A face has at most three points. -/
theorem IsEmbedded.card_le_of_mem_complex {h : IsEmbedded T id} {s : Finset E}
    (hs : s ∈ h.complex.faces) : s.card ≤ 3 := by
  obtain ⟨-, t, ht, hst⟩ := hs
  exact (card_le_card hst).trans (h.card_eq t ht).le

/-- A part of embedded triangles is embedded. -/
theorem IsEmbedded.subset (h : IsEmbedded T id) {Z : Finset (Finset E)} (hZ : Z ⊆ T) :
    IsEmbedded Z id :=
  ⟨fun t ht => h.card_eq t (hZ ht), fun t ht => h.affineIndependent t (hZ ht),
    fun s hs t ht => h.convexHull_inter s (hZ hs) t (hZ ht)⟩

end Canon.PLDisc

namespace Canon.PLDisc.IsSurfaceRefinement

open Finset TriangleSurface

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E₃] {R T : Finset (Finset E₃)}

/-- The complexes of a refinement and of the triangles it refines cover the same set. -/
theorem complex_space (h : IsSurfaceRefinement R T) (hT : IsEmbedded T id) :
    h.isEmbedded.complex.space = hT.complex.space := by
  rw [h.isEmbedded.complex_space, hT.complex_space]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun s hs => ?_)
    (Set.iUnion₂_subset h.subset_space)
  obtain ⟨t, ht, hst⟩ := h.exists_superset s hs
  exact hst.trans (Set.subset_biUnion_of_mem
    (u := fun t : Finset E₃ => convexHull ℝ (t : Set E₃)) ht)

/-- A face of a refinement with an inner point in a face of the triangles it refines lies in that
face. -/
theorem convexHull_subset_of_mem (h : IsSurfaceRefinement R T) (hT : IsEmbedded T id)
    {a r : Finset E₃} (ha : a ∈ hT.complex.faces)
    (hr : r ∈ h.isEmbedded.complex.faces) {z : E₃} (hzr : z ∈ openFace r)
    (hza : z ∈ convexHull ℝ (a : Set E₃)) :
    convexHull ℝ (r : Set E₃) ⊆ convexHull ℝ (a : Set _) := by
  obtain ⟨-, s, hs, hrs⟩ := hr
  obtain ⟨t, ht, hst⟩ := h.exists_superset s hs
  have hrt := (convexHull_mono (coe_subset.2 hrs)).trans hst
  have hz := hT.complex.inter_subset_convexHull ha
    (show t ∈ hT.complex.faces from
      ⟨card_pos.1 (by rw [hT.card_eq t ht]; norm_num), t, ht, subset_rfl⟩)
    ⟨hza, hrt (openFace_subset_convexHull r hzr)⟩
  rw [← coe_inter] at hz
  obtain ⟨w, hw, hw₁, rfl⟩ := hzr
  exact convexHull_min (fun v hv => convexHull_mono (coe_subset.2 inter_subset_left)
    (mem_face_of_weight_pos (p := fun v => v) (hT.affineIndependent t ht) inter_subset_right
      (fun u hu => (hw u hu).le) hw₁ (fun u hu => hrt (subset_convexHull ℝ _ hu)) hz hv
      (hw v hv))) (convex_convexHull ℝ _)

end Canon.PLDisc.IsSurfaceRefinement
