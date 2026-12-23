/-
The tetrahedra and the boundary of a complex in a realisation.
-/
import Canon.Lemmas.TuraevViro.Simplicial.Cells
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# The boundary of a complex in a realisation

In a realisation of a 3-dimensional complex whose simplices are ordered, the tetrahedra and the
boundary are those of the complex.

## Main results

* `PreAbstractSimplicialComplex.image_mem_boundary_iff`: the simplices on the boundary.
-/

open Geometry

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {φ : V → E} {L : SimplicialComplex ℝ E}

/-- The tetrahedra of a realisation are the images of those of the complex. -/
theorem exists_image_verts_eq (hφ : Set.InjOn φ K.vertices)
    (hL : L.faces = (fun s => s.image φ) '' K.faces) {t : Finset E} (ht : t ∈ L.faces)
    (hc : t.card = 4) : ∃ σ : K.OrdTetrahedron, σ.verts.image φ = t := by
  rw [hL] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  obtain ⟨σ, rfl⟩ := OrdTetrahedron.exists_verts_eq hu
    ((Finset.card_image_of_injOn (hφ.mono (subset_vertices_of_mem hu))).symm.trans hc)
  exact ⟨σ, rfl⟩

omit [K.IsOrdered] [LT V] [DecidableEq V] [AddCommGroup E] [Module ℝ E] in
/-- Inclusions of simplices can be read in a realisation. -/
theorem image_subset_image_iff_of_mem (hφ : Set.InjOn φ K.vertices) {s t : Finset V}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) : s.image φ ⊆ t.image φ ↔ s ⊆ t := by
  rw [← Finset.coe_subset, Finset.coe_image, Finset.coe_image, hφ.image_subset_image_iff
    (subset_vertices_of_mem hs) (subset_vertices_of_mem ht), Finset.coe_subset]

/-- The boundary of a 3-dimensional complex consists of the simplices of the triangles in exactly
one tetrahedron. -/
theorem image_mem_boundary_iff (hφ : Set.InjOn φ K.vertices)
    (hL : L.faces = (fun s => s.image φ) '' K.faces) {s : Finset V} (hs : s ∈ K.faces) :
    s.image φ ∈ (L.boundary 3).faces ↔
      ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 ∧ ∃! σ : K.OrdTetrahedron, t ⊆ σ.verts := by
  have hcard : ∀ {s : Finset V}, s ∈ K.faces → (s.image φ).card = s.card := fun hs =>
    Finset.card_image_of_injOn (hφ.mono (subset_vertices_of_mem hs))
  have hmem : ∀ {u : Finset V}, u ∈ K.faces → u.image φ ∈ L.faces := fun hu => hL ▸ ⟨_, hu, rfl⟩
  constructor
  · rintro ⟨-, u, hu, hsu, hc, w, ⟨hw, huw, hwc⟩, h⟩
    rw [hL] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    obtain ⟨σ, rfl⟩ := exists_image_verts_eq hφ hL hw hwc
    refine ⟨t, ht, (image_subset_image_iff_of_mem hφ hs ht).1 hsu, (hcard ht).symm.trans hc, σ,
      (image_subset_image_iff_of_mem hφ ht σ.verts_mem).1 huw, fun τ hτ => ?_⟩
    have h := h _ ⟨hmem τ.verts_mem, Finset.image_subset_image hτ,
      (hcard τ.verts_mem).trans τ.card_verts⟩
    exact OrdTetrahedron.verts_injective
      (((image_subset_image_iff_of_mem hφ τ.verts_mem σ.verts_mem).1 h.le).antisymm
        ((image_subset_image_iff_of_mem hφ σ.verts_mem τ.verts_mem).1 h.ge))
  · rintro ⟨t, ht, hst, hc, σ, hσ, h⟩
    refine ⟨hmem hs, _, hmem ht, Finset.image_subset_image hst, (hcard ht).trans hc,
      σ.verts.image φ, ⟨hmem σ.verts_mem, Finset.image_subset_image hσ,
        (hcard σ.verts_mem).trans σ.card_verts⟩, ?_⟩
    rintro w ⟨hw, htw, hwc⟩
    obtain ⟨τ, rfl⟩ := exists_image_verts_eq hφ hL hw hwc
    rw [h τ ((image_subset_image_iff_of_mem hφ ht τ.verts_mem).1 htw)]

end PreAbstractSimplicialComplex
