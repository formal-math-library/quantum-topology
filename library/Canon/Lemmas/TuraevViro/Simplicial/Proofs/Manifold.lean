/-
The combinatorial 3-manifold of an oriented triangulated 3-manifold.
-/
import Canon.Lemmas.FurtherNotions.LinkInvariance.BoundaryRule
import Canon.Lemmas.Topology.PiecewiseLinear.EulerBoundary
import Canon.Lemmas.TuraevViro.Simplicial.Links
import Canon.Lemmas.TuraevViro.Simplicial.Proofs.ConnectedLinks

/-!
# The links of the vertices of a triangulated 3-manifold glued from its tetrahedra

The tetrahedra of an oriented triangulated 3-manifold form a combinatorial 3-manifold.
-/

open Geometry Geometry.SimplicialComplex TuraevViro

namespace PreAbstractSimplicialComplex

variable {V : Type} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)

open Classical in
/-- **The link of a vertex of an oriented triangulated 3-manifold** has the Euler characteristic of
a disc on the boundary, and else that of a sphere. -/
theorem twiceLinkEulerChar_cellGluing
    (hK : (onFinsupp (𝕜 := ℝ) K).IsCombinatorialManifoldWithBoundary 3)
    (v : (cellGluing hP).MVertex) :
    ((cellGluing hP).IsBoundaryVertex v → (cellGluing hP).twiceLinkEulerChar v = 2) ∧
      (¬ (cellGluing hP).IsBoundaryVertex v → (cellGluing hP).twiceLinkEulerChar v = 4) := by
  have hfin := hP.2.2.2.1
  have h : ∀ s ∈ K.faces, K.HasConnectedLink s := fun s => hasConnectedLink hfin hK
  have ha : {cellVertex hP v} ∈ K.faces :=
    (bijOn_cellVertex hP fun a ha => h _ ha).mapsTo trivial
  obtain ⟨n, φ, L, hφ, hL⟩ := exists_realisation hfin
  have hLm : L.IsCombinatorialManifoldWithBoundary 3 :=
    (isCombinatorialManifoldWithBoundary_iff_of_image hfin hφ hL).2 hK
  have hmem : ∀ {u : Finset V}, u ∈ K.faces → u.image φ ∈ L.faces := fun hu => hL ▸ ⟨_, hu, rfl⟩
  have hcard : ∀ {u : Finset V}, u ∈ K.faces → (u.image φ).card = u.card := fun hu =>
    Finset.card_image_of_injOn (hφ.mono (subset_vertices_of_mem hu))
  have hl := faces_link_of_image hφ hL ha
  have hlK : (K.link {cellVertex hP v}).faces ⊆ K.faces := fun s hs =>
    mem_faces_of_subset hs.2.2 Finset.subset_union_left hs.1
  have hlfin := hfin.subset hlK
  have hLfin : (L.link {φ (cellVertex hP v)}).faces.Finite := hl ▸ hlfin.image _
  have hsum : ∑ t ∈ hLfin.toFinset, (-1 : ℤ) ^ (t.card - 1) =
      ∑ t ∈ hlfin.toFinset, (-1 : ℤ) ^ (t.card - 1) := by
    have himg : hLfin.toFinset = hlfin.toFinset.image fun s => s.image φ := by
      rw [← Finset.coe_inj, hLfin.coe_toFinset, Finset.coe_image, hlfin.coe_toFinset, hl]
    rw [himg, Finset.sum_image]
    · exact Finset.sum_congr rfl fun t ht => by rw [hcard (hlK (hlfin.mem_toFinset.1 ht))]
    · intro s hs t ht hst
      have hs := hlK (hlfin.mem_toFinset.1 hs)
      have ht := hlK (hlfin.mem_toFinset.1 ht)
      exact ((image_subset_image_iff_of_mem hφ hs ht).1 hst.le).antisymm
        ((image_subset_image_iff_of_mem hφ ht hs).1 hst.ge)
  rw [twiceLinkEulerChar_eq hP h v fun t => hlfin.mem_toFinset, ← hsum]
  have hfree : (cellGluing hP).IsBoundaryVertex v ↔
      (L.link {φ (cellVertex hP v)}).IsCombinatorialBall 2 := by
    have hb := image_mem_boundary_iff hφ hL ha
    simp only [Finset.singleton_subset_iff, Finset.image_singleton] at hb
    rw [isBoundaryVertex_iff hP h, ← hb]
    exact (and_iff_right (hmem ha)).trans
      ((FurtherNotions.LinkInvariance.exists_free_iff_isCombinatorialBall_link hLm
        (s := {φ (cellVertex hP v)}) (hmem ha)).trans (and_iff_right (by simp)))
  rw [hfree]
  have hsb := hLm.2 (φ (cellVertex hP v)) (hmem ha)
  constructor
  · intro hb
    rw [hb.euler_sum hLfin]
    rfl
  · intro hb
    rw [(hsb.resolve_right hb).euler_sum hLfin]
    rfl

end PreAbstractSimplicialComplex
