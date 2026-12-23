/-
The numbers of edges, faces and vertices of an ideal triangulation of a punctured surface.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Lemmas.Surface.IdealRealization.TruncatedType
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Counting edges, faces and vertices of an ideal triangulation

An ideal triangulation of a surface of genus `g` without boundary and with `p` punctures has no
boundary edge, its vertices are the `p` punctures, and it has `6 g - 6 + 3 p` edges.

## Main results

* `Surface.IdealTriangulation.not_isBoundarySide_of_isOfType`: there is no boundary side.
* `Surface.IdealTriangulation.card_vertices_of_isOfType`: there are `p` vertices.
* `Surface.IdealTriangulation.card_edges_add_six_of_isOfType`: `#E + 6 = 6 g + 3 p`.
-/

open scoped Manifold

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {g p : ℕ}

/-- An ideal triangulation of a surface without boundary glues every side to another one. -/
theorem not_isBoundarySide_of_isOfType (T : IdealTriangulation S F E) (h : IsOfType S g 0 p)
    (f : F) (k : Fin 3) : ¬ IdealRealization.IsBoundarySide T.side f k := by
  intro hb
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  let x : idealTriangle := ⟨IdealRealization.cycPoint k (1 / 2) (1 / 2) 0,
    IdealRealization.cycPoint_mem_idealTriangle k (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hbd : IdealRealization.mk T.side f x ∈ (𝓡∂ 2).boundary (IdealRealization T.side) := by
    rw [IdealRealization.boundary_eq]
    exact ⟨f, x, k, rfl, IdealRealization.cycPoint_add_two _ _ _ _, hb⟩
  rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hbd
  exact hbd ((h.of_homeomorph T.toHomeomorph.symm).isPlanarAt _)

/-- **Counting an ideal triangulation.**  On a surface of genus `g` without boundary and with
`p` punctures the vertices of an ideal triangulation are `p` in number and
`2 g + p + #E = 2 #F + 2`, with `3 #F = 2 #E`. -/
theorem card_data_of_isOfType (T : IdealTriangulation S F E) (h : IsOfType S g 0 p) :
    Nat.card (Quot (CornerGlued T.side)) = p ∧
      2 * g + p + Nat.card E = 2 * Nat.card F + 2 ∧ 3 * Nat.card F = 2 * Nat.card E := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have hb := T.not_isBoundarySide_of_isOfType h
  have hR := h.of_homeomorph T.toHomeomorph.symm
  have : ConnectedSpace (IdealRealization T.side) := hR.connectedSpace
  obtain ⟨g', ht, hc⟩ := IdealRealization.exists_isOfType (side := T.side) T.side_le_two
    T.side_surjective fun q => ⟨IdealRealization.partner T.side q.1 q.2,
      IdealRealization.partner_spec (hb q.1 q.2)⟩
  obtain rfl := ht.genus_unique hR
  have hp : Nat.card (Quot (CornerGlued T.side)) = p := by
    have h1 := ht.eulerCharacteristic_eq_of_punctured.symm.trans
      hR.eulerCharacteristic_eq_of_punctured
    omega
  rw [hp] at hc
  refine ⟨hp, by simpa [Nat.card_eq_fintype_card] using hc, ?_⟩
  have h3 := T.three_mul_card_faces
  have he : ∀ e, ¬ T.IsBoundaryEdge e := fun e ⟨q, hq, huniq⟩ =>
    hb q.1 q.2 fun r hr => huniq r (hr.trans hq)
  have : IsEmpty {e : E // T.IsBoundaryEdge e} := ⟨fun e => he e.1 e.2⟩
  rw [Nat.card_of_isEmpty (α := {e : E // T.IsBoundaryEdge e}), add_zero,
    Nat.card_congr (Equiv.subtypeUnivEquiv he)] at h3
  exact h3

/-- The vertices of an ideal triangulation of a punctured surface are as many as the punctures. -/
theorem card_vertices_of_isOfType (T : IdealTriangulation S F E) (h : IsOfType S g 0 p) :
    Nat.card (Quot (CornerGlued T.side)) = p :=
  (T.card_data_of_isOfType h).1

/-- An ideal triangulation of a surface of genus `g` with `p` punctures has `6 g - 6 + 3 p`
edges. -/
theorem card_edges_add_six_of_isOfType (T : IdealTriangulation S F E) (h : IsOfType S g 0 p) :
    Nat.card E + 6 = 6 * g + 3 * p := by
  obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType h
  omega

end IdealTriangulation

end Surface
