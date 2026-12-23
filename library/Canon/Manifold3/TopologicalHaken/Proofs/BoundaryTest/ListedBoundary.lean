/-
The sides of a listed manifold fill its boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.BoundaryList
import Canon.Manifold3.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles
import Canon.Other.Proofs.Lemmas.Manifold.PL.TopologicalChart
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Polyhedral

/-!
# The sides of a listed manifold fill its boundary

When the space of a list is a 3-manifold every face lies in a tetrahedron, so the complex of the
sides has the boundary as its space.

## Main results

* `NormalSurfaces.Haken.image_boundary_eq_sideSpace`;
* `NormalSurfaces.Haken.nonempty_homeomorph_sideSpace`.
-/

open Set Topology Canon Canon.TriangleSurface

namespace NormalSurfaces.Haken

variable {c : ℕ × List (List ℕ)}

/-- **The boundary is the space of the sides.** -/
theorem image_boundary_eq_sideSpace
    (hM : TopManifold.IsTopologicalManifold 3 (Manifold3.tetrahedraSpace c)) :
    Subtype.val '' TopManifold.boundary 3 (Manifold3.tetrahedraSpace c) =
      (spanComplex (↑(boundaryTriangles (quadSets c)) : Set (Finset (Fin (c.1 + 1))))).space := by
  classical
  set F := {q : Finset (Fin (c.1 + 1)) | ∃ l ∈ c.2,
      q = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l} with hF
  set K := spanComplex F
  have hK := finite_faces_spanComplex (F := F)
  let h₀ : K.space ≃ₜ Manifold3.tetrahedraSpace c := Homeomorph.setCongr space_spanComplex_members
  have hX := hM.toOther.of_homeomorph h₀.symm
  have hPL := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hX
  have hmemF : ∀ q, q ∈ F ↔ ∃ l ∈ tetraList c,
      q = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l := by
    have hsort : ∀ k : List ℕ,
        (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ sortLabels c.1 k) =
          Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ k := fun k => by
      ext v
      simp [mem_sortLabels, Nat.lt_succ_iff.1 v.isLt]
    intro q
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, mem_tetraList.2 ⟨k, hk, rfl⟩, (hsort k).symm⟩
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hl
      exact ⟨k, hk, hsort k⟩
  have hquad : ∀ s, s ∈ quadSets c ↔ s ∈ F ∧ s.card = 4 := fun s => by
    simp [quadSets, hmemF, eq_comm]
  have htop : topFaces hK 3 = (quadSets c).image (·.map unitVertex) := by
    ext q
    rw [mem_topFaces, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, ⟨hne, t, ht, hst⟩, rfl⟩, hc⟩
      rw [Finset.card_map] at hc
      obtain ⟨q, hq, htq⟩ := exists_topFace_superset hK hPL
        (map_mem_faces_spanComplex.2 ⟨hne.mono hst, t, ht, subset_rfl⟩)
      have ht4 : t.card ≤ 4 := by
        have h := Finset.card_le_card htq
        rw [Finset.card_map] at h
        exact h.trans_eq ((mem_topFaces hK).1 hq).2
      obtain rfl := Finset.eq_of_subset_of_card_le hst (by omega)
      exact ⟨s, (hquad s).2 ⟨ht, hc⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hc⟩ := (hquad s).1 hs
      exact ⟨map_mem_faces_spanComplex.2 ⟨Finset.card_pos.1 (by omega), s, hs, subset_rfl⟩,
        by rw [Finset.card_map, hc]⟩
  have hbd : boundaryTriangles (topFaces hK 3) =
      (boundaryTriangles (quadSets c)).image (·.map unitVertex) := by
    have hdeg : ∀ s : Finset (Fin (c.1 + 1)),
        degree (topFaces hK 3) (s.map unitVertex) = degree (quadSets c) s := fun s => by
      rw [degree, degree, htop, Finset.filter_image,
        Finset.card_image_of_injective _ (Finset.map_injective _)]
      simp
    ext u
    rw [mem_boundaryTriangles, Finset.mem_image]
    constructor
    · rintro ⟨h3, hd⟩
      obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((topFaces hK 3).filter (u ⊆ ·)).card by
        rw [← degree, hd]; exact one_pos)
      obtain ⟨hq, huq⟩ := Finset.mem_filter.1 hq
      rw [htop, Finset.mem_image] at hq
      obtain ⟨s, -, rfl⟩ := hq
      obtain ⟨w, -, rfl⟩ := Finset.subset_map_iff.1 huq
      exact ⟨w, mem_boundaryTriangles.2 ⟨(Finset.card_map _).symm.trans h3, (hdeg w).symm.trans hd⟩,
        rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h3, hd⟩ := mem_boundaryTriangles.1 hw
      exact ⟨by rw [Finset.card_map, h3], (hdeg w).trans hd⟩
  set B := spanComplex (↑(boundaryTriangles (quadSets c)) : Set (Finset (Fin (c.1 + 1))))
  have hspace : B.space = plBoundary 3 K.space := by
    refine subset_antisymm (fun x hx => ?_) fun x hx => ?_
    · rw [space_spanComplex, mem_iUnion₂] at hx
      obtain ⟨w, hw, hxw⟩ := hx
      refine convexHull_subset_plBoundary hK hPL
        (hbd ▸ Finset.mem_image_of_mem _ (Finset.mem_coe.1 hw)) ?_
      rw [convexHull_map_unitVertex]
      exact ⟨hxw.1, hxw.2⟩
    · obtain ⟨_, ⟨s, hs, rfl⟩, hxs⟩ := exists_face_mem_openFace K hx.1
      obtain ⟨u, hu, hsu⟩ :=
        exists_boundaryTriangle_superset hK hPL ⟨s, hs, rfl⟩ hxs hx
      rw [hbd, Finset.mem_image] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      rw [space_spanComplex, mem_iUnion₂]
      refine ⟨w, Finset.mem_coe.2 hw, ?_⟩
      have := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hsu)
        (openFace_subset_convexHull _ hxs)
      rw [convexHull_map_unitVertex] at this
      exact ⟨this.1, this.2⟩
  have himg : Subtype.val '' manifoldBoundary 3 K.space = B.space := by
    rw [hspace]
    refine subset_antisymm (fun x ⟨y, hy, e⟩ =>
      e ▸ (mem_plBoundary_iff_mem_manifoldBoundary hPL y).2 hy) fun x hx => ?_
    exact ⟨⟨x, hx.1⟩, (mem_plBoundary_iff_mem_manifoldBoundary hPL _).1 hx, rfl⟩
  rw [hM.boundary_eq_other, ← himg, ← image_manifoldBoundary h₀.symm, ← image_comp]
  rfl

/-- **The sides fill the boundary.** -/
theorem nonempty_homeomorph_sideSpace
    (hM : TopManifold.IsTopologicalManifold 3 (Manifold3.tetrahedraSpace c)) :
    Nonempty (TopManifold.boundary 3 (Manifold3.tetrahedraSpace c) ≃ₜ
      (spanComplex (↑(boundaryTriangles (quadSets c)) : Set (Finset (Fin (c.1 + 1))))).space) :=
  ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (image_boundary_eq_sideSpace hM))⟩

end NormalSurfaces.Haken
