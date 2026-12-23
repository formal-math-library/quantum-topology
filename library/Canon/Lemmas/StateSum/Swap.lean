/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Gauge
import Canon.Lemmas.StateSum.Relabel

/-!
# Lowering a vertex in the orders of the simplices

The state sum of a label model on an oriented singular manifold whose simplices are ordered does
not change when one vertex is moved down in the orders of the simplices that contain it, past
any of the vertices below it, provided that the label model has the symmetry
`LabelModel.SwapData` (`StateSum.LabelModel.combSum_map_of_forall_lt`).  The orders are those
of a relation `<` on the vertices that is a strict total order on every simplex and need not be
transitive across simplices; the two families of orders are compared through a map `f` between
two types of vertices, injective on the vertices of the complex.

## Contents

* For a map `f` that is injective on the vertices of a complex `K`, the ordered edges, triangles
  and tetrahedra of `K.map f` correspond to those of `K`
  (`PreAbstractSimplicialComplex.ordEdgeEquivMap`, `ordTriangleEquivMap`,
  `ordTetrahedronEquivMap`): the image of an ordered simplex is the ordered simplex of the image
  complex with the image set of vertices.
* `OrdTetrahedron.map_id`, `map_swap01`, `map_swap12`, `map_swap23`, `map_lower20`,
  `map_lower31`, `map_lower30` list the faces and edges of the image of an ordered tetrahedron
  on which the map is increasing, or moves one vertex down by one, two or three places
  (`OrdTetrahedron.IsLoweringPattern`), and `OrdTetrahedron.map_toFun_mem_iff`,
  `OrdTetrahedron.map_toFun_mem_iff_of_perm` compare the signs.
* `StateSum.mapLabel` and `StateSum.mapState` transport labellings and states; `StateSum.swapB`
  and `StateSum.swapB'` are the dual pairs of families on which the weights of the image are the
  weights of `K` (`StateSum.tetScalar_map`).  A vertex that moves down by two or three places
  passes the vertices below it one at a time, and the symmetry of the label model is applied
  once for every vertex passed (`LabelModel.SwapData.lower20p` and the five identities after
  it).
-/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
  {K : PreAbstractSimplicialComplex V}

/-! ### Ordered simplices with a given set of vertices -/

section Sorted

variable [K.IsOrdered]

/-- The vertices of a face of a complex whose simplices are ordered can be listed in increasing
order. -/
theorem exists_forall_lt_image_eq {s : Finset V} (hs : s ∈ K.faces) {n : ℕ} (hc : s.card = n) :
    ∃ g : Fin n → V, (∀ i j, i < j → g i < g j) ∧ Finset.univ.image g = s := by
  classical
  have hord := IsOrdered.isVertexOrder (K := K) s hs
  let r : {x // x ∈ s} → {x // x ∈ s} → Prop := fun a b => (a : V) < b
  have : IsStrictTotalOrder {x // x ∈ s} r :=
    { irrefl := fun a => hord.1 a a.2
      trans := fun a b c => hord.2.1 a a.2 b b.2 c c.2
      trichotomous := fun a b hab hba => by
        by_contra hne
        rcases hord.2.2 a a.2 b b.2 (fun h => hne (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h }
  let _ : LinearOrder {x // x ∈ s} := linearOrderOfSTO r
  have hcard : (Finset.univ : Finset {x // x ∈ s}).card = n := by
    rw [Finset.card_univ, Fintype.card_coe, hc]
  refine ⟨fun i => ((Finset.univ : Finset {x // x ∈ s}).orderEmbOfFin hcard i : V),
    fun i j hij => ?_, ?_⟩
  · exact ((Finset.univ : Finset {x // x ∈ s}).orderEmbOfFin hcard).strictMono hij
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Finset.univ : Finset {x // x ∈ s}).orderEmbOfFin hcard i).2
    · intro hx
      have hmem : (⟨x, hx⟩ : {x // x ∈ s}) ∈
          Set.range ((Finset.univ : Finset {x // x ∈ s}).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_univ _)
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, congrArg Subtype.val hi⟩

/-- Every face with two vertices is the set of vertices of an ordered edge. -/
theorem OrdEdge.exists_verts_eq {s : Finset V} (hs : s ∈ K.faces) (hc : s.card = 2) :
    ∃ e : K.OrdEdge, e.verts = s := by
  obtain ⟨g, hg, himg⟩ := exists_forall_lt_image_eq hs hc
  have hv : ({g 0, g 1} : Finset V) = s := by
    rw [← himg]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  exact ⟨⟨(g 0, g 1), hg 0 1 (by decide), by rw [hv]; exact hs⟩, hv⟩

/-- Every face with three vertices is the set of vertices of an ordered triangle. -/
theorem OrdTriangle.exists_verts_eq {s : Finset V} (hs : s ∈ K.faces) (hc : s.card = 3) :
    ∃ t : K.OrdTriangle, t.verts = s := by
  obtain ⟨g, hg, himg⟩ := exists_forall_lt_image_eq hs hc
  have hv : ({g 0, g 1, g 2} : Finset V) = s := by
    rw [← himg]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  exact ⟨⟨(g 0, g 1, g 2), hg 0 1 (by decide), hg 1 2 (by decide), by rw [hv]; exact hs⟩, hv⟩

/-- Every face with four vertices is the set of vertices of an ordered tetrahedron. -/
theorem OrdTetrahedron.exists_verts_eq {s : Finset V} (hs : s ∈ K.faces) (hc : s.card = 4) :
    ∃ σ : K.OrdTetrahedron, σ.verts = s := by
  obtain ⟨g, hg, himg⟩ := exists_forall_lt_image_eq hs hc
  have hv : ({g 0, g 1, g 2, g 3} : Finset V) = s := by
    rw [← himg]
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  exact ⟨⟨(g 0, g 1, g 2, g 3), hg 0 1 (by decide), hg 1 2 (by decide), hg 2 3 (by decide),
    by rw [hv]; exact hs⟩, hv⟩

end Sorted

/-! ### Faces of the image of a complex under a map injective on the vertices -/

omit [LT V] [DecidableEq V] [LT W] [DecidableEq W] in
/-- A map that is injective on the vertices is injective on every face. -/
theorem injOn_face {f : V → W} (hf : Set.InjOn f K.vertices) {s : Finset V} (hs : s ∈ K.faces) :
    Set.InjOn f s :=
  hf.mono fun _ hx => subset_vertices_of_mem hs hx

omit [LT V] [DecidableEq V] [LT W] in
/-- Two faces with the same image under a map injective on the vertices are equal. -/
theorem eq_of_image_eq_image {f : V → W} (hf : Set.InjOn f K.vertices) {s t : Finset V}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (h : s.image f = t.image f) : s = t := by
  have key : ∀ {a b : Finset V}, a ∈ K.faces → b ∈ K.faces → a.image f = b.image f → a ⊆ b := by
    intro a b ha hb hab x hx
    have : f x ∈ b.image f := hab ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 this
    have := hf (subset_vertices_of_mem hb hy) (subset_vertices_of_mem ha hx) hxy
    exact this ▸ hy
  exact Finset.Subset.antisymm (key hs ht h) (key ht hs h.symm)

omit [LT V] [DecidableEq V] [LT W] in
/-- A map that is injective on the vertices keeps the number of points of a face. -/
theorem card_image_face {f : V → W} (hf : Set.InjOn f K.vertices) {s : Finset V}
    (hs : s ∈ K.faces) : (s.image f).card = s.card :=
  Finset.card_image_of_injOn (injOn_face hf hs)

/-! ### The order of the image of a face -/

section ImageOrder

variable {f : V → W} [(K.map f).IsOrdered] {s : Finset V} {x y z : V}

omit [LT V] [DecidableEq V] in
/-- The order of the images of the vertices of a face is asymmetric. -/
theorem not_map_lt_of_map_lt (hs : s ∈ K.faces) (hx : x ∈ s) (hy : y ∈ s) (h : f x < f y) :
    ¬ f y < f x :=
  IsOrdered.not_lt_of_lt (mem_faces_map.2 ⟨s, hs, rfl⟩) (Finset.mem_image_of_mem f hx)
    (Finset.mem_image_of_mem f hy) h

omit [LT V] [DecidableEq V] in
/-- The order of the images of the vertices of a face is transitive. -/
theorem map_lt_trans (hs : s ∈ K.faces) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : f x < f y) (hyz : f y < f z) : f x < f z :=
  IsOrdered.lt_trans_of_mem (mem_faces_map.2 ⟨s, hs, rfl⟩) (Finset.mem_image_of_mem f hx)
    (Finset.mem_image_of_mem f hy) (Finset.mem_image_of_mem f hz) hxy hyz

omit [LT V] [DecidableEq V] in
/-- The images of two distinct vertices of a face, under a map that is injective on the
vertices, are comparable. -/
theorem map_lt_or_map_lt (hf : Set.InjOn f K.vertices) (hs : s ∈ K.faces) (hx : x ∈ s)
    (hy : y ∈ s) (hxy : x ≠ y) : f x < f y ∨ f y < f x :=
  IsOrdered.lt_or_gt_of_ne (mem_faces_map.2 ⟨s, hs, rfl⟩) (Finset.mem_image_of_mem f hx)
    (Finset.mem_image_of_mem f hy)
    fun h => hxy (hf (subset_vertices_of_mem hs hx) (subset_vertices_of_mem hs hy) h)

end ImageOrder

/-! ### The ordered simplices of the image -/

section Map

variable [K.IsOrdered] {f : V → W} [(K.map f).IsOrdered] (hf : Set.InjOn f K.vertices)

include hf in
/-- The image of the vertices of an ordered edge is the set of vertices of an ordered edge of the
image complex. -/
theorem OrdEdge.exists_map (e : K.OrdEdge) :
    ∃ e' : (K.map f).OrdEdge, e'.verts = e.verts.image f :=
  OrdEdge.exists_verts_eq (mem_faces_map.2 ⟨_, e.verts_mem, rfl⟩)
    ((card_image_face hf e.verts_mem).trans e.card_verts)

include hf in
/-- The image of the vertices of an ordered triangle is the set of vertices of an ordered
triangle of the image complex. -/
theorem OrdTriangle.exists_map (t : K.OrdTriangle) :
    ∃ t' : (K.map f).OrdTriangle, t'.verts = t.verts.image f :=
  OrdTriangle.exists_verts_eq (mem_faces_map.2 ⟨_, t.verts_mem, rfl⟩)
    ((card_image_face hf t.verts_mem).trans t.card_verts)

include hf in
/-- The image of the vertices of an ordered tetrahedron is the set of vertices of an ordered
tetrahedron of the image complex. -/
theorem OrdTetrahedron.exists_map (σ : K.OrdTetrahedron) :
    ∃ σ' : (K.map f).OrdTetrahedron, σ'.verts = σ.verts.image f :=
  OrdTetrahedron.exists_verts_eq (mem_faces_map.2 ⟨_, σ.verts_mem, rfl⟩)
    ((card_image_face hf σ.verts_mem).trans σ.card_verts)

/-- The ordered edges of a complex correspond to those of its image under a map that is
injective on the vertices: an ordered edge goes to the ordered edge on the image of its
vertices. -/
noncomputable def ordEdgeEquivMap : K.OrdEdge ≃ (K.map f).OrdEdge :=
  Equiv.ofBijective (fun e => (OrdEdge.exists_map hf e).choose) (by
    constructor
    · intro e₁ e₂ h
      have h₁ := (OrdEdge.exists_map hf e₁).choose_spec
      have h₂ := (OrdEdge.exists_map hf e₂).choose_spec
      simp only at h
      rw [h, h₂] at h₁
      exact OrdEdge.verts_injective (eq_of_image_eq_image hf e₁.verts_mem e₂.verts_mem h₁.symm)
    · intro e'
      obtain ⟨s, hs, hse⟩ := mem_faces_map.1 e'.verts_mem
      obtain ⟨e, he⟩ := OrdEdge.exists_verts_eq hs
        ((card_image_face hf hs).symm.trans (hse ▸ e'.card_verts))
      refine ⟨e, OrdEdge.verts_injective ?_⟩
      rw [(OrdEdge.exists_map hf e).choose_spec, he, hse])

/-- The ordered triangles of a complex correspond to those of its image under a map that is
injective on the vertices. -/
noncomputable def ordTriangleEquivMap : K.OrdTriangle ≃ (K.map f).OrdTriangle :=
  Equiv.ofBijective (fun t => (OrdTriangle.exists_map hf t).choose) (by
    constructor
    · intro t₁ t₂ h
      have h₁ := (OrdTriangle.exists_map hf t₁).choose_spec
      have h₂ := (OrdTriangle.exists_map hf t₂).choose_spec
      simp only at h
      rw [h, h₂] at h₁
      exact OrdTriangle.verts_injective
        (eq_of_image_eq_image hf t₁.verts_mem t₂.verts_mem h₁.symm)
    · intro t'
      obtain ⟨s, hs, hst⟩ := mem_faces_map.1 t'.verts_mem
      obtain ⟨t, ht⟩ := OrdTriangle.exists_verts_eq hs
        ((card_image_face hf hs).symm.trans (hst ▸ t'.card_verts))
      refine ⟨t, OrdTriangle.verts_injective ?_⟩
      rw [(OrdTriangle.exists_map hf t).choose_spec, ht, hst])

/-- The ordered tetrahedra of a complex correspond to those of its image under a map that is
injective on the vertices. -/
noncomputable def ordTetrahedronEquivMap : K.OrdTetrahedron ≃ (K.map f).OrdTetrahedron :=
  Equiv.ofBijective (fun σ => (OrdTetrahedron.exists_map hf σ).choose) (by
    constructor
    · intro σ₁ σ₂ h
      have h₁ := (OrdTetrahedron.exists_map hf σ₁).choose_spec
      have h₂ := (OrdTetrahedron.exists_map hf σ₂).choose_spec
      simp only at h
      rw [h, h₂] at h₁
      exact OrdTetrahedron.verts_injective
        (eq_of_image_eq_image hf σ₁.verts_mem σ₂.verts_mem h₁.symm)
    · intro σ'
      obtain ⟨s, hs, hsσ⟩ := mem_faces_map.1 σ'.verts_mem
      obtain ⟨σ, hσ⟩ := OrdTetrahedron.exists_verts_eq hs
        ((card_image_face hf hs).symm.trans (hsσ ▸ σ'.card_verts))
      refine ⟨σ, OrdTetrahedron.verts_injective ?_⟩
      rw [(OrdTetrahedron.exists_map hf σ).choose_spec, hσ, hsσ])

/-- The vertices of the image of an ordered edge are the images of its vertices. -/
theorem verts_ordEdgeEquivMap (e : K.OrdEdge) : (ordEdgeEquivMap hf e).verts = e.verts.image f :=
  (OrdEdge.exists_map hf e).choose_spec

/-- The vertices of the image of an ordered triangle are the images of its vertices. -/
theorem verts_ordTriangleEquivMap (t : K.OrdTriangle) :
    (ordTriangleEquivMap hf t).verts = t.verts.image f :=
  (OrdTriangle.exists_map hf t).choose_spec

/-- The vertices of the image of an ordered tetrahedron are the images of its vertices. -/
theorem verts_ordTetrahedronEquivMap (σ : K.OrdTetrahedron) :
    (ordTetrahedronEquivMap hf σ).verts = σ.verts.image f :=
  (OrdTetrahedron.exists_map hf σ).choose_spec

/-- The image of an ordered edge is the ordered edge of the image with the image vertices. -/
theorem ordEdgeEquivMap_eq {e : K.OrdEdge} {e' : (K.map f).OrdEdge}
    (h : e'.verts = e.verts.image f) : ordEdgeEquivMap hf e = e' :=
  OrdEdge.verts_injective ((verts_ordEdgeEquivMap hf e).trans h.symm)

/-- The image of an ordered triangle is the ordered triangle of the image complex with the image
set of vertices. -/
theorem ordTriangleEquivMap_eq {t : K.OrdTriangle} {t' : (K.map f).OrdTriangle}
    (h : t'.verts = t.verts.image f) : ordTriangleEquivMap hf t = t' :=
  OrdTriangle.verts_injective ((verts_ordTriangleEquivMap hf t).trans h.symm)

/-- The image of an ordered tetrahedron is the ordered tetrahedron of the image complex with the
image set of vertices. -/
theorem ordTetrahedronEquivMap_eq {σ : K.OrdTetrahedron} {σ' : (K.map f).OrdTetrahedron}
    (h : σ'.verts = σ.verts.image f) : ordTetrahedronEquivMap hf σ = σ' :=
  OrdTetrahedron.verts_injective ((verts_ordTetrahedronEquivMap hf σ).trans h.symm)

/-! ### Patterns of a map on an ordered tetrahedron -/

/-- The cyclic permutation `1 ↦ 3 ↦ 2 ↦ 1` of `Fin 4`. -/
def cycle3Last : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv := by decide
  right_inv := by decide

theorem sign_cycle3Last : Equiv.Perm.sign cycle3Last = 1 := by decide

/-- An ordered tetrahedron on which the map is increasing: its image has the image vertices in
the same order, and its faces and edges are the images of the faces and edges. -/
theorem OrdTetrahedron.map_id (σ : K.OrdTetrahedron) (g0 : f σ.1.1 < f σ.1.2.1)
    (g1 : f σ.1.2.1 < f σ.1.2.2.1) (g2 : f σ.1.2.2.1 < f σ.1.2.2.2) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ σ.toFun ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face3.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face0.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face0.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face1.edge1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x0, f x1, f x2, f x3} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x0, f x1, f x2, f x3), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> rfl
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- An ordered tetrahedron on which the map exchanges the order of the first two vertices only:
the faces and edges of its image in terms of the images of its faces and edges. -/
theorem OrdTetrahedron.map_swap01 (σ : K.OrdTetrahedron) (g0 : f σ.1.2.1 < f σ.1.1)
    (g1 : f σ.1.1 < f σ.1.2.2.1) (g2 : f σ.1.2.2.1 < f σ.1.2.2.2) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ Equiv.swap 0 1) ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face3.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face0.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face1.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face0.edge1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x1, f x0, f x2, f x3} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x1, f x0, f x2, f x3), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [OrdTetrahedron.toFun]
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, OrdTetrahedron.face1, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, OrdTetrahedron.face1, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face0, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face0, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- An ordered tetrahedron on which the map exchanges the order of the two middle vertices only:
the faces and edges of its image in terms of the images of its faces and edges. -/
theorem OrdTetrahedron.map_swap12 (σ : K.OrdTetrahedron) (g0 : f σ.1.1 < f σ.1.2.2.1)
    (g1 : f σ.1.2.2.1 < f σ.1.2.1) (g2 : f σ.1.2.1 < f σ.1.2.2.2) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ Equiv.swap 1 2) ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face3.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face0.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face0.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face1.edge1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x0, f x2, f x1, f x3} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x0, f x2, f x1, f x3), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [OrdTetrahedron.toFun, Equiv.swap_apply_def]
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- An ordered tetrahedron on which the map exchanges the order of the last two vertices only:
the faces and edges of its image in terms of the images of its faces and edges. -/
theorem OrdTetrahedron.map_swap23 (σ : K.OrdTetrahedron) (g0 : f σ.1.1 < f σ.1.2.1)
    (g1 : f σ.1.2.1 < f σ.1.2.2.2) (g2 : f σ.1.2.2.2 < f σ.1.2.2.1) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ Equiv.swap 2 3) ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face1.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face0.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face0.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face3.edge1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x0, f x1, f x3, f x2} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x0, f x1, f x3, f x2), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [OrdTetrahedron.toFun, Equiv.swap_apply_def]
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face2, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face2, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1,
      OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1,
      OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- An ordered tetrahedron whose third vertex is moved below the first two by the map: the faces
and edges of its image in terms of the images of its faces and edges. -/
theorem OrdTetrahedron.map_lower20 (σ : K.OrdTetrahedron) (g0 : f σ.1.2.2.1 < f σ.1.1)
    (g1 : f σ.1.1 < f σ.1.2.1) (g2 : f σ.1.2.1 < f σ.1.2.2.2) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ cycle3) ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face3.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face0.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face1.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face0.edge0 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x2, f x0, f x1, f x3} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x2, f x0, f x1, f x3), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [OrdTetrahedron.toFun, cycle3]
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, OrdTetrahedron.face1, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face0, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1,
      OrdTetrahedron.face0, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- An ordered tetrahedron whose last vertex is moved below the two middle ones by the map: the
faces and edges of its image in terms of the images of its faces and edges. -/
theorem OrdTetrahedron.map_lower31 (σ : K.OrdTetrahedron) (g0 : f σ.1.1 < f σ.1.2.2.2)
    (g1 : f σ.1.2.2.2 < f σ.1.2.1) (g2 : f σ.1.2.1 < f σ.1.2.2.1) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ cycle3Last) ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face1.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face0.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face0.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face3.edge1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x0, f x3, f x1, f x2} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x0, f x3, f x1, f x2), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [OrdTetrahedron.toFun, cycle3Last]
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face2, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2,
      OrdTetrahedron.face1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1,
      OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, OrdTetrahedron.face0,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

/-- An ordered tetrahedron whose last vertex is moved below the other three by the map: the
faces and edges of its image in terms of the images of its faces and edges. -/
theorem OrdTetrahedron.map_lower30 (σ : K.OrdTetrahedron) (g0 : f σ.1.2.2.2 < f σ.1.1)
    (g1 : f σ.1.1 < f σ.1.2.1) (g2 : f σ.1.2.1 < f σ.1.2.2.1) :
    (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ cycle4) ∧
    (ordTetrahedronEquivMap hf σ).face0 = ordTriangleEquivMap hf σ.face3 ∧
    (ordTetrahedronEquivMap hf σ).face1 = ordTriangleEquivMap hf σ.face0 ∧
    (ordTetrahedronEquivMap hf σ).face2 = ordTriangleEquivMap hf σ.face1 ∧
    (ordTetrahedronEquivMap hf σ).face3 = ordTriangleEquivMap hf σ.face2 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge2 = ordEdgeEquivMap hf σ.face1.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge1 = ordEdgeEquivMap hf σ.face0.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face3.edge0 = ordEdgeEquivMap hf σ.face3.edge2 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge0 = ordEdgeEquivMap hf σ.face3.edge0 ∧
    (ordTetrahedronEquivMap hf σ).face0.edge1 = ordEdgeEquivMap hf σ.face3.edge1 ∧
    (ordTetrahedronEquivMap hf σ).face1.edge1 = ordEdgeEquivMap hf σ.face0.edge0 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, h01, h12, h23, hm⟩ := σ
  have hm' : ({f x3, f x0, f x1, f x2} : Finset W) ∈ (K.map f).faces :=
    ⟨_, hm, by
      ext w
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind⟩
  have key : ordTetrahedronEquivMap hf ⟨(x0, x1, x2, x3), h01, h12, h23, hm⟩ =
      ⟨(f x3, f x0, f x1, f x2), g0, g1, g2, hm'⟩ :=
    ordTetrahedronEquivMap_eq hf (by
      ext w
      simp only [OrdTetrahedron.verts, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      grind)
  rw [key]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    fin_cases j <;> simp [OrdTetrahedron.toFun, cycle4]
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face0, OrdTetrahedron.face1, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face1, OrdTetrahedron.face2, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordTriangleEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdTriangle.verts, OrdTetrahedron.face2, OrdTetrahedron.face3, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2,
      OrdTetrahedron.face1, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge2, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge1, OrdTetrahedron.face0, OrdTetrahedron.face3,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind
  · refine (ordEdgeEquivMap_eq hf ?_).symm
    ext w
    simp only [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1,
      OrdTetrahedron.face0, OrdTetrahedron.face1,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    grind

omit [K.IsOrdered] in
/-- The images of the vertices of an ordered tetrahedron in an order `a, b, c, d` in which
neighbours are increasing are increasing. -/
theorem OrdTetrahedron.map_lt_of_chain (σ : K.OrdTetrahedron) {a b c d : V} (ha : a ∈ σ.verts)
    (hb : b ∈ σ.verts) (hc : c ∈ σ.verts) (hd : d ∈ σ.verts) (g0 : f a < f b) (g1 : f b < f c)
    (g2 : f c < f d) : f a < f c ∧ f b < f d ∧ f a < f d :=
  ⟨map_lt_trans σ.verts_mem ha hb hc g0 g1, map_lt_trans σ.verts_mem hb hc hd g1 g2,
    map_lt_trans σ.verts_mem ha hb hd g0 (map_lt_trans σ.verts_mem hb hc hd g1 g2)⟩

end Map

/-! ### Orientations of the image -/

section Orientation

variable [K.IsOrdered] {f : V → W} [(K.map f).IsOrdered] (hf : Set.InjOn f K.vertices)
  {P : Set (Fin 4 → V)}

omit [LT V] [LT W] [DecidableEq W] [K.IsOrdered] [(K.map f).IsOrdered] in
include hf in
/-- The image of an ordering of a face is positive for the image orientation exactly when the
ordering is positive. -/
theorem comp_mem_image_comp_iff (hP : ∀ τ ∈ P, Finset.univ.image τ ∈ K.faces) {τ : Fin 4 → V}
    (hτ : Finset.univ.image τ ∈ K.faces) : f ∘ τ ∈ (f ∘ ·) '' P ↔ τ ∈ P := by
  refine ⟨?_, fun h => ⟨τ, h, rfl⟩⟩
  rintro ⟨τ', hτ', he⟩
  have h : τ' = τ := by
    funext i
    exact hf (subset_vertices_of_mem (hP τ' hτ') (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (subset_vertices_of_mem hτ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (congrFun he i)
  exact h ▸ hτ'

/-- If the image of an ordered tetrahedron has the image vertices in the same order, the two
have the same sign. -/
theorem OrdTetrahedron.map_toFun_mem_iff (hP : ∀ τ ∈ P, Finset.univ.image τ ∈ K.faces)
    (σ : K.OrdTetrahedron) (h : (ordTetrahedronEquivMap hf σ).toFun = f ∘ σ.toFun) :
    (ordTetrahedronEquivMap hf σ).toFun ∈ (f ∘ ·) '' P ↔ σ.toFun ∈ P := by
  rw [h]
  exact comp_mem_image_comp_iff hf hP (by rw [σ.image_toFun]; exact σ.verts_mem)

/-- If the image of an ordered tetrahedron has the image vertices in the same order up to a
permutation, the two have the same sign if the permutation is even and opposite signs if it is
odd. -/
theorem OrdTetrahedron.map_toFun_mem_iff_of_perm (hP : K.IsOrientation P) (σ : K.OrdTetrahedron)
    (π : Equiv.Perm (Fin 4))
    (h : (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ π)) :
    (ordTetrahedronEquivMap hf σ).toFun ∈ (f ∘ ·) '' P ↔
      (σ.toFun ∈ P ↔ Equiv.Perm.sign π = 1) := by
  have hm : Finset.univ.image σ.toFun ∈ K.faces := by rw [σ.image_toFun]; exact σ.verts_mem
  rw [h, comp_mem_image_comp_iff hf (fun τ hτ => (hP.1 τ hτ).2) (by rw [image_comp_perm]; exact hm)]
  exact hP.comp_perm_mem_iff σ.toFun_injective hm π

/-- If the image of an ordered tetrahedron has the image vertices in the same order up to an
even permutation, the two have the same sign. -/
theorem OrdTetrahedron.map_toFun_mem_iff_of_even (hP : K.IsOrientation P) (σ : K.OrdTetrahedron)
    (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = 1)
    (h : (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ π)) :
    (ordTetrahedronEquivMap hf σ).toFun ∈ (f ∘ ·) '' P ↔ σ.toFun ∈ P := by
  rw [OrdTetrahedron.map_toFun_mem_iff_of_perm hf hP σ π h, hπ]
  simp

/-- If the image of an ordered tetrahedron has the image vertices in the same order up to an
odd permutation, the two have opposite signs. -/
theorem OrdTetrahedron.map_toFun_mem_iff_of_odd (hP : K.IsOrientation P) (σ : K.OrdTetrahedron)
    (π : Equiv.Perm (Fin 4)) (hπ : Equiv.Perm.sign π = -1)
    (h : (ordTetrahedronEquivMap hf σ).toFun = f ∘ (σ.toFun ∘ π)) :
    (ordTetrahedronEquivMap hf σ).toFun ∈ (f ∘ ·) '' P ↔ σ.toFun ∉ P := by
  rw [OrdTetrahedron.map_toFun_mem_iff_of_perm hf hP σ π h, hπ]
  simp

end Orientation

/-- The map `f` is increasing on the vertices of the ordered tetrahedron `σ`, or it moves one
vertex of `σ` down by one, two or three places and is increasing on the others. -/
def OrdTetrahedron.IsLoweringPattern (f : V → W) (σ : K.OrdTetrahedron) : Prop :=
  (f σ.1.1 < f σ.1.2.1 ∧ f σ.1.2.1 < f σ.1.2.2.1 ∧ f σ.1.2.2.1 < f σ.1.2.2.2) ∨
  (f σ.1.2.1 < f σ.1.1 ∧ f σ.1.1 < f σ.1.2.2.1 ∧ f σ.1.2.2.1 < f σ.1.2.2.2) ∨
  (f σ.1.1 < f σ.1.2.2.1 ∧ f σ.1.2.2.1 < f σ.1.2.1 ∧ f σ.1.2.1 < f σ.1.2.2.2) ∨
  (f σ.1.1 < f σ.1.2.1 ∧ f σ.1.2.1 < f σ.1.2.2.2 ∧ f σ.1.2.2.2 < f σ.1.2.2.1) ∨
  (f σ.1.2.2.1 < f σ.1.1 ∧ f σ.1.1 < f σ.1.2.1 ∧ f σ.1.2.1 < f σ.1.2.2.2) ∨
  (f σ.1.1 < f σ.1.2.2.2 ∧ f σ.1.2.2.2 < f σ.1.2.1 ∧ f σ.1.2.1 < f σ.1.2.2.1) ∨
  (f σ.1.2.2.2 < f σ.1.1 ∧ f σ.1.1 < f σ.1.2.1 ∧ f σ.1.2.1 < f σ.1.2.2.1)

/-- A map that is injective on the vertices and keeps the order of every pair of vertices of a
simplex whose upper vertex is not `v` is increasing on every ordered tetrahedron or moves one of
its vertices, the vertex `v`, down. -/
theorem OrdTetrahedron.isLoweringPattern_of_forall_lt [K.IsOrdered] {f : V → W}
    [(K.map f).IsOrdered] (hf : Set.InjOn f K.vertices) {v : V}
    (hlow : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, x < y → y ≠ v → f x < f y)
    (σ : K.OrdTetrahedron) : σ.IsLoweringPattern f := by
  have h02 := σ.lt02
  have h13 := σ.lt13
  have h03 := σ.lt03
  obtain ⟨n01, n02, n03, n12, n13, n23⟩ := σ.ne_of_verts
  have hs := σ.verts_mem
  have m0 : σ.1.1 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have m1 : σ.1.2.1 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have m2 : σ.1.2.2.1 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have m3 : σ.1.2.2.2 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have h01 := σ.2.1
  have h12 := σ.2.2.1
  have h23 := σ.2.2.2.1
  unfold OrdTetrahedron.IsLoweringPattern
  by_cases c3 : σ.1.2.2.2 = v
  · have e1 : σ.1.2.1 ≠ v := fun e => n13 (e.trans c3.symm)
    have e2 : σ.1.2.2.1 ≠ v := fun e => n23 (e.trans c3.symm)
    have g01 := hlow _ hs _ m0 _ m1 h01 e1
    have g12 := hlow _ hs _ m1 _ m2 h12 e2
    rcases map_lt_or_map_lt hf hs m2 m3 n23 with g | g
    · exact Or.inl ⟨g01, g12, g⟩
    rcases map_lt_or_map_lt hf hs m1 m3 n13 with g' | g'
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g01, g', g⟩)))
    rcases map_lt_or_map_lt hf hs m0 m3 n03 with g'' | g''
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g'', g', g12⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g'', g01, g12⟩)))))
  have g23 := hlow _ hs _ m2 _ m3 h23 c3
  have g13 := hlow _ hs _ m1 _ m3 h13 c3
  by_cases c2 : σ.1.2.2.1 = v
  · have e1 : σ.1.2.1 ≠ v := fun e => n12 (e.trans c2.symm)
    have g01 := hlow _ hs _ m0 _ m1 h01 e1
    rcases map_lt_or_map_lt hf hs m1 m2 n12 with g | g
    · exact Or.inl ⟨g01, g, g23⟩
    rcases map_lt_or_map_lt hf hs m0 m2 n02 with g' | g'
    · exact Or.inr (Or.inr (Or.inl ⟨g', g, g13⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g', g01, g13⟩))))
  have g12 := hlow _ hs _ m1 _ m2 h12 c2
  have g02 := hlow _ hs _ m0 _ m2 h02 c2
  by_cases c1 : σ.1.2.1 = v
  · rcases map_lt_or_map_lt hf hs m0 m1 n01 with g | g
    · exact Or.inl ⟨g, g12, g23⟩
    · exact Or.inr (Or.inl ⟨g, g02, g23⟩)
  · exact Or.inl ⟨hlow _ hs _ m0 _ m1 h01 c1, g12, g23⟩

end PreAbstractSimplicialComplex

namespace StateSum

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  (M : LabelModel.{u, v, w, x} k J I₀)

/-! ### A vertex that passes two or three vertices -/

namespace LabelModel.SwapData

variable {M} (D : M.SwapData)

/-- The third vertex of a positive tetrahedron moved below the first two: the exchange of the
vertices `1, 2` followed by that of the vertices `0, 1`. -/
theorem lower20p (a b c d e f : J) (x1 : M.X e d (D.star c))
    (x3 : M.X a (D.star c) (D.star b)) (y0 : M.Y e f a) (y2 : M.Y f d (D.star b)) :
    M.Wp (D.star b) (D.star c) a e f d x1 x3 y0 y2 =
      M.Wp a b c d e f (D.Ψ₁ d f b y2) (D.Ψ₂ c b a (D.Φ₁ (D.star c) a b x3)) (D.Φ₁ d e c x1)
        y0 :=
  (D.s01n b a (D.star c) e d f x1 x3 y0 y2).trans (D.s12p a b c d e f _ _ _ _)

/-- The third vertex of a negative tetrahedron moved below the first two. -/
theorem lower20n (a b c d e f : J) (x0 : M.X e f a) (x2 : M.X f d (D.star b))
    (y1 : M.Y e d (D.star c)) (y3 : M.Y a (D.star c) (D.star b)) :
    M.Wn (D.star b) (D.star c) a e f d x0 x2 y1 y3 =
      M.Wn a b c d e f (D.Ψ₁ d e c y1) x0 (D.Φ₁ d f b x2)
        (D.Φ₂ c b a (D.Ψ₁ (D.star c) a b y3)) :=
  (D.s01p b a (D.star c) e d f x0 x2 y1 y3).trans (D.s12n a b c d e f _ _ _ _)

/-- The last vertex of a positive tetrahedron moved below the two middle ones: the exchange of
the vertices `2, 3` followed by that of the vertices `1, 2`. -/
theorem lower31p (a b c d e f : J) (x1 : M.X c b a) (x3 : M.X (D.star e) a f)
    (y0 : M.Y c (D.star d) (D.star e)) (y2 : M.Y (D.star d) b f) :
    M.Wp f a (D.star e) c (D.star d) b x1 x3 y0 y2 =
      M.Wp a b c d e f (D.Ψ₂ d f b y2) x1 (D.Φ₂ d e c (D.Ψ₁ (D.star d) c e y0))
        (D.Φ₂ e f a x3) :=
  (D.s12n a f e (D.star d) c b x1 x3 y0 y2).trans (D.s23p a b c d e f _ _ _ _)

/-- The last vertex of a negative tetrahedron moved below the two middle ones. -/
theorem lower31n (a b c d e f : J) (x0 : M.X c (D.star d) (D.star e))
    (x2 : M.X (D.star d) b f) (y1 : M.Y c b a) (y3 : M.Y (D.star e) a f) :
    M.Wn f a (D.star e) c (D.star d) b x0 x2 y1 y3 =
      M.Wn a b c d e f (D.Ψ₂ d e c (D.Φ₁ (D.star d) c e x0)) (D.Ψ₂ e f a y3) (D.Φ₂ d f b x2)
        y1 :=
  (D.s12p a f e (D.star d) c b x0 x2 y1 y3).trans (D.s23n a b c d e f _ _ _ _)

/-- The last vertex of a positive tetrahedron moved below the other three: the exchanges of the
vertices `2, 3`, then `1, 2`, then `0, 1`. -/
theorem lower30p (a b c d e f : J) (x0 : M.X c b a) (x2 : M.X b (D.star d) (D.star f))
    (y1 : M.Y c (D.star d) (D.star e)) (y3 : M.Y a (D.star e) (D.star f)) :
    M.Wn (D.star f) (D.star e) a c b (D.star d) x0 x2 y1 y3 =
      M.Wp a b c d e f (D.Ψ₂ d f b (D.Φ₁ (D.star d) b f x2)) x0
        (D.Φ₂ d e c (D.Ψ₁ (D.star d) c e y1)) (D.Φ₂ e f a (D.Ψ₁ (D.star e) a f y3)) :=
  (D.s01p f a (D.star e) c (D.star d) b x0 x2 y1 y3).trans (D.lower31p a b c d e f _ _ _ _)

/-- The last vertex of a negative tetrahedron moved below the other three. -/
theorem lower30n (a b c d e f : J) (x1 : M.X c (D.star d) (D.star e))
    (x3 : M.X a (D.star e) (D.star f)) (y0 : M.Y c b a) (y2 : M.Y b (D.star d) (D.star f)) :
    M.Wp (D.star f) (D.star e) a c b (D.star d) x1 x3 y0 y2 =
      M.Wn a b c d e f (D.Ψ₂ d e c (D.Φ₁ (D.star d) c e x1))
        (D.Ψ₂ e f a (D.Φ₁ (D.star e) a f x3)) (D.Φ₂ d f b (D.Ψ₁ (D.star d) b f y2)) y0 :=
  (D.s01n f a (D.star e) c (D.star d) b x1 x3 y0 y2).trans (D.lower31n a b c d e f _ _ _ _)

end LabelModel.SwapData

variable {V W : Type*} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

/-! ### Transport of labels and states -/

section Transport

variable {f : V → W} [(K.map f).IsOrdered] (hf : Set.InjOn f K.vertices)

open Classical in
/-- Transport of a labelling of the ordered edges of a complex to its image under a map that is
injective on the vertices: the label of an edge whose order is reversed by the map is replaced
by its image under `star`. -/
noncomputable def mapLabel (star : J ≃ J) : (K.OrdEdge → J) ≃ ((K.map f).OrdEdge → J) :=
  (Equiv.piCongrRight fun e : K.OrdEdge =>
    if f e.1.1 < f e.1.2 then Equiv.refl J else star).trans
    (Equiv.arrowCongr (ordEdgeEquivMap hf) (Equiv.refl J))

open Classical in
/-- The transported label of the image of an edge. -/
theorem mapLabel_map (star : J ≃ J) (ℓ : K.OrdEdge → J) (e : K.OrdEdge) :
    mapLabel hf star ℓ (ordEdgeEquivMap hf e) =
      (if f e.1.1 < f e.1.2 then Equiv.refl J else star) (ℓ e) := by
  simp [mapLabel, Equiv.arrowCongr]

/-- The transported label of an edge whose order is kept. -/
theorem mapLabel_map_of_lt (star : J ≃ J) (ℓ : K.OrdEdge → J) {e : K.OrdEdge}
    (h : f e.1.1 < f e.1.2) : mapLabel hf star ℓ (ordEdgeEquivMap hf e) = ℓ e := by
  rw [mapLabel_map, if_pos h]
  rfl

/-- The transported label of an edge whose order is reversed. -/
theorem mapLabel_map_of_gt (star : J ≃ J) (ℓ : K.OrdEdge → J) {e : K.OrdEdge}
    (h : f e.1.2 < f e.1.1) : mapLabel hf star ℓ (ordEdgeEquivMap hf e) = star (ℓ e) := by
  rw [mapLabel_map, if_neg (not_map_lt_of_map_lt e.verts_mem (by simp [OrdEdge.verts])
    (by simp [OrdEdge.verts]) h)]

/-- Transport of a state of the ordered triangles of a complex to its image under a map that is
injective on the vertices. -/
noncomputable def mapState : (K.OrdTriangle → I₀) ≃ ((K.map f).OrdTriangle → I₀) :=
  Equiv.arrowCongr (ordTriangleEquivMap hf) (Equiv.refl I₀)

omit [Fintype I₀] in
/-- The transported state of the image of a triangle. -/
theorem mapState_map (s : K.OrdTriangle → I₀) (t : K.OrdTriangle) :
    mapState hf s (ordTriangleEquivMap hf t) = s t := by
  simp [mapState, Equiv.arrowCongr]

end Transport

/-! ### The transported dual pairs -/

section Families

variable (D : M.SwapData) (f : V → W) (ℓ : K.OrdEdge → J)

open Classical in
/-- The family of vectors at a triangle `(x, y, z)` with labels `p`, `q`, `r` used to compare the
state sums of a complex and of its image: the chosen family if the map `f` is increasing on the
triangle; the family transported from the covectors of the image triangle if `f` exchanges its
first two or its last two vertices; and the family transported from the vectors of the image
triangle, through the covectors of the triangle in between, if `f` moves its last vertex below
the other two. -/
noncomputable def lowerB (x y z : V) (p q r : J) : I₀ → M.X p q r :=
  if f y < f x then fun i => D.Ψ₁ _ _ _ (M.B' q p (D.star r) i)
  else if f z < f x then fun i => D.Ψ₂ _ _ _ (D.Φ₁ _ _ _ (M.B r (D.star p) (D.star q) i))
  else if f z < f y then fun i => D.Ψ₂ _ _ _ (M.B' (D.star p) r q i)
  else M.B _ _ _

open Classical in
/-- The family of covectors at a triangle `(x, y, z)` with labels `p`, `q`, `r` used to compare
the state sums of a complex and of its image: the chosen family if the map `f` is increasing on
the triangle; the family transported from the vectors of the image triangle if `f` exchanges its
first two or its last two vertices; and the family transported from the covectors of the image
triangle, through the vectors of the triangle in between, if `f` moves its last vertex below the
other two. -/
noncomputable def lowerB' (x y z : V) (p q r : J) : I₀ → M.Y p q r :=
  if f y < f x then fun i => D.Φ₁ _ _ _ (M.B q p (D.star r) i)
  else if f z < f x then fun i => D.Φ₂ _ _ _ (D.Ψ₁ _ _ _ (M.B' r (D.star p) (D.star q) i))
  else if f z < f y then fun i => D.Φ₂ _ _ _ (M.B (D.star p) r q i)
  else M.B' _ _ _

/-- The family of vectors at an ordered triangle of a labelled complex used to compare the state
sums of the complex and of its image. -/
noncomputable def swapB (t : K.OrdTriangle) : I₀ → M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) :=
  lowerB M D f t.1.1 t.1.2.1 t.1.2.2 _ _ _

/-- The family of covectors at an ordered triangle of a labelled complex used to compare the
state sums of the complex and of its image. -/
noncomputable def swapB' (t : K.OrdTriangle) : I₀ → M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) :=
  lowerB' M D f t.1.1 t.1.2.1 t.1.2.2 _ _ _

omit [DecidableEq W] in
/-- The transported families form a dual pair. -/
theorem isDualPair_swapB (t : K.OrdTriangle) :
    IsDualPair (M.pairing (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)) (swapB M D f ℓ t)
      (swapB' M D f ℓ t) := by
  unfold swapB swapB' lowerB lowerB'
  split_ifs
  · exact D.dual₁ _ _ _ _ _ (M.isDualPair _ _ _)
  · exact D.dual₂ _ _ _ _ _ (D.dual₁ _ _ _ _ _ (M.isDualPair _ _ _))
  · exact D.dual₂ _ _ _ _ _ (M.isDualPair _ _ _)
  · exact M.isDualPair _ _ _

variable {f} [(K.map f).IsOrdered]

/-- On a triangle on which the map is increasing, the family of vectors is the chosen one. -/
theorem swapB_of_lt {t : K.OrdTriangle} (h01 : f t.1.1 < f t.1.2.1) (h02 : f t.1.1 < f t.1.2.2)
    (h12 : f t.1.2.1 < f t.1.2.2) : swapB M D f ℓ t = M.B _ _ _ := by
  unfold swapB lowerB
  rw [if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h01),
    if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h02),
    if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h12)]

/-- On a triangle on which the map is increasing, the family of covectors is the chosen one. -/
theorem swapB'_of_lt {t : K.OrdTriangle} (h01 : f t.1.1 < f t.1.2.1)
    (h02 : f t.1.1 < f t.1.2.2) (h12 : f t.1.2.1 < f t.1.2.2) :
    swapB' M D f ℓ t = M.B' _ _ _ := by
  unfold swapB' lowerB'
  rw [if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h01),
    if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h02),
    if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h12)]

omit [DecidableEq W] [(K.map f).IsOrdered] in
/-- The family of vectors on a triangle whose first two vertices are exchanged by the map. -/
theorem swapB_of_gt {t : K.OrdTriangle} (h10 : f t.1.2.1 < f t.1.1) :
    swapB M D f ℓ t =
      fun i => D.Ψ₁ _ _ _ (M.B' (ℓ t.edge1) (ℓ t.edge0) (D.star (ℓ t.edge2)) i) :=
  if_pos h10

omit [DecidableEq W] [(K.map f).IsOrdered] in
/-- The family of covectors on a triangle whose first two vertices are exchanged by the map. -/
theorem swapB'_of_gt {t : K.OrdTriangle} (h10 : f t.1.2.1 < f t.1.1) :
    swapB' M D f ℓ t =
      fun i => D.Φ₁ _ _ _ (M.B (ℓ t.edge1) (ℓ t.edge0) (D.star (ℓ t.edge2)) i) :=
  if_pos h10

/-- The family of vectors on a triangle whose last two vertices are exchanged by the map. -/
theorem swapB_of_lt_of_gt {t : K.OrdTriangle} (h01 : f t.1.1 < f t.1.2.1)
    (h02 : f t.1.1 < f t.1.2.2) (h21 : f t.1.2.2 < f t.1.2.1) : swapB M D f ℓ t =
      fun i => D.Ψ₂ _ _ _ (M.B' (D.star (ℓ t.edge0)) (ℓ t.edge2) (ℓ t.edge1) i) := by
  unfold swapB lowerB
  rw [if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h01),
    if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h02), if_pos h21]

/-- The family of covectors on a triangle whose last two vertices are exchanged by the map. -/
theorem swapB'_of_lt_of_gt {t : K.OrdTriangle} (h01 : f t.1.1 < f t.1.2.1)
    (h02 : f t.1.1 < f t.1.2.2) (h21 : f t.1.2.2 < f t.1.2.1) : swapB' M D f ℓ t =
      fun i => D.Φ₂ _ _ _ (M.B (D.star (ℓ t.edge0)) (ℓ t.edge2) (ℓ t.edge1) i) := by
  unfold swapB' lowerB'
  rw [if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h01),
    if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h02), if_pos h21]

/-- The family of vectors on a triangle whose last vertex is moved below the other two by the
map. -/
theorem swapB_of_lower {t : K.OrdTriangle} (h01 : f t.1.1 < f t.1.2.1)
    (h20 : f t.1.2.2 < f t.1.1) : swapB M D f ℓ t =
      fun i => D.Ψ₂ _ _ _ (D.Φ₁ _ _ _
        (M.B (ℓ t.edge2) (D.star (ℓ t.edge0)) (D.star (ℓ t.edge1)) i)) := by
  unfold swapB lowerB
  rw [if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h01), if_pos h20]

/-- The family of covectors on a triangle whose last vertex is moved below the other two by the
map. -/
theorem swapB'_of_lower {t : K.OrdTriangle} (h01 : f t.1.1 < f t.1.2.1)
    (h20 : f t.1.2.2 < f t.1.1) : swapB' M D f ℓ t =
      fun i => D.Φ₂ _ _ _ (D.Ψ₁ _ _ _
        (M.B' (ℓ t.edge2) (D.star (ℓ t.edge0)) (D.star (ℓ t.edge1)) i)) := by
  unfold swapB' lowerB'
  rw [if_neg (not_map_lt_of_map_lt t.verts_mem (by simp [OrdTriangle.verts])
      (by simp [OrdTriangle.verts]) h01), if_pos h20]

end Families

/-! ### The weight of the image of a tetrahedron -/

section Tetrahedron

variable {f : V → W} [(K.map f).IsOrdered] (hf : Set.InjOn f K.vertices)

/-- The scalar weight of the image of a tetrahedron, for the transported labelling and state, is
the weight of the tetrahedron in the network of the complex on the transported dual pairs. -/
theorem tetScalar_map (D : M.SwapData) {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
    (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀) (σ : K.OrdTetrahedron)
    (hσ : σ.IsLoweringPattern f) :
    tetScalar M.gp M.gn ((f ∘ ·) '' P) (mapLabel hf D.star ℓ) (mapState hf s)
        (ordTetrahedronEquivMap hf σ) =
      M.tetWeight P ℓ σ (fun t => swapB M D f ℓ t (s t)) (fun t => swapB' M D f ℓ t (s t)) := by
  have m0 : σ.1.1 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have m1 : σ.1.2.1 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have m2 : σ.1.2.2.1 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  have m3 : σ.1.2.2.2 ∈ σ.verts := by simp [OrdTetrahedron.verts]
  rcases hσ with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ |
    ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_id hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m0 m1 m2 m3 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff hf (fun τ hτ => (hP.1 τ hτ).2) σ hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge2) g0,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge1) g02,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge0) g1,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge0) g2,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge1) g13,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face1.edge1) g03]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_pos (hsign.2 hσP), if_pos hσP]
      rw [swapB_of_lt M D ℓ (t := σ.face1) g02 g03 g2, swapB_of_lt M D ℓ (t := σ.face3) g0 g02 g1,
        swapB'_of_lt M D ℓ (t := σ.face0) g1 g13 g2, swapB'_of_lt M D ℓ (t := σ.face2) g0 g03 g13]
      rfl
    · rw [if_neg (fun h => hσP (hsign.1 h)), if_neg hσP]
      rw [swapB_of_lt M D ℓ (t := σ.face0) g1 g13 g2, swapB_of_lt M D ℓ (t := σ.face2) g0 g03 g13,
        swapB'_of_lt M D ℓ (t := σ.face1) g02 g03 g2, swapB'_of_lt M D ℓ (t := σ.face3) g0 g02 g1]
      rfl
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_swap01 hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m1 m0 m2 m3 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff_of_odd hf hP σ (Equiv.swap 0 1)
      (Equiv.Perm.sign_swap (by decide)) hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_gt hf D.star ℓ (e := σ.face3.edge2) g0,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge1) g1,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge0) g02,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge0) g2,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge1) g03,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face1.edge1) g13]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_neg (fun h => hsign.1 h hσP), if_pos hσP]
      rw [swapB_of_lt M D ℓ (t := σ.face1) g1 g13 g2, swapB_of_gt M D ℓ (t := σ.face3) g0,
        swapB'_of_lt M D ℓ (t := σ.face0) g02 g03 g2, swapB'_of_gt M D ℓ (t := σ.face2) g0]
      exact D.s01p _ _ _ _ _ _ _ _ _ _
    · rw [if_pos (hsign.2 hσP), if_neg hσP]
      rw [swapB_of_lt M D ℓ (t := σ.face0) g02 g03 g2, swapB_of_gt M D ℓ (t := σ.face2) g0,
        swapB'_of_lt M D ℓ (t := σ.face1) g1 g13 g2, swapB'_of_gt M D ℓ (t := σ.face3) g0]
      exact D.s01n _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_swap12 hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m0 m2 m1 m3 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff_of_odd hf hP σ (Equiv.swap 1 2)
      (Equiv.Perm.sign_swap (by decide)) hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge2) g02,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge1) g0,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face3.edge0) g1,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge0) g13,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge1) g2,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face1.edge1) g03]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_neg (fun h => hsign.1 h hσP), if_pos hσP]
      rw [swapB_of_lt M D ℓ (t := σ.face1) g0 g03 g13,
        swapB_of_lt_of_gt M D ℓ (t := σ.face3) g02 g0 g1, swapB'_of_gt M D ℓ (t := σ.face0) g1,
        swapB'_of_lt M D ℓ (t := σ.face2) g02 g03 g2]
      exact D.s12p _ _ _ _ _ _ _ _ _ _
    · rw [if_pos (hsign.2 hσP), if_neg hσP]
      rw [swapB_of_gt M D ℓ (t := σ.face0) g1, swapB_of_lt M D ℓ (t := σ.face2) g02 g03 g2,
        swapB'_of_lt M D ℓ (t := σ.face1) g0 g03 g13,
        swapB'_of_lt_of_gt M D ℓ (t := σ.face3) g02 g0 g1]
      exact D.s12n _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_swap23 hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m0 m1 m3 m2 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff_of_odd hf hP σ (Equiv.swap 2 3)
      (Equiv.Perm.sign_swap (by decide)) hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge2) g0,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge1) g03,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge0) g13,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face0.edge0) g2,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge1) g1,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face1.edge1) g02]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_neg (fun h => hsign.1 h hσP), if_pos hσP]
      rw [swapB_of_lt_of_gt M D ℓ (t := σ.face1) g03 g02 g2,
        swapB_of_lt M D ℓ (t := σ.face3) g0 g03 g13,
        swapB'_of_lt_of_gt M D ℓ (t := σ.face0) g13 g1 g2,
        swapB'_of_lt M D ℓ (t := σ.face2) g0 g02 g1]
      exact D.s23p _ _ _ _ _ _ _ _ _ _
    · rw [if_pos (hsign.2 hσP), if_neg hσP]
      rw [swapB_of_lt_of_gt M D ℓ (t := σ.face0) g13 g1 g2,
        swapB_of_lt M D ℓ (t := σ.face2) g0 g02 g1,
        swapB'_of_lt_of_gt M D ℓ (t := σ.face1) g03 g02 g2,
        swapB'_of_lt M D ℓ (t := σ.face3) g0 g03 g13]
      exact D.s23n _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_lower20 hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m2 m0 m1 m3 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff_of_even hf hP σ cycle3
      sign_cycle3 hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge2) g1,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face3.edge1) g0,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face3.edge0) g02,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge0) g03,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face0.edge1) g2,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face1.edge1) g13]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_pos (hsign.2 hσP), if_pos hσP]
      rw [swapB_of_gt M D ℓ (t := σ.face1) g0, swapB_of_lower M D ℓ (t := σ.face3) g1 g0,
        swapB'_of_gt M D ℓ (t := σ.face0) g02, swapB'_of_lt M D ℓ (t := σ.face2) g1 g13 g2]
      exact D.lower20p _ _ _ _ _ _ _ _ _ _
    · rw [if_neg (fun h => hσP (hsign.1 h)), if_neg hσP]
      rw [swapB_of_gt M D ℓ (t := σ.face0) g02, swapB_of_lt M D ℓ (t := σ.face2) g1 g13 g2,
        swapB'_of_gt M D ℓ (t := σ.face1) g0, swapB'_of_lower M D ℓ (t := σ.face3) g1 g0]
      exact D.lower20n _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_lower31 hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m0 m3 m1 m2 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff_of_even hf hP σ cycle3Last
      sign_cycle3Last hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge2) g02,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge1) g03,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge0) g2,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face0.edge0) g13,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face0.edge1) g1,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face1.edge1) g0]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_pos (hsign.2 hσP), if_pos hσP]
      rw [swapB_of_lt_of_gt M D ℓ (t := σ.face1) g03 g0 g13,
        swapB_of_lt M D ℓ (t := σ.face3) g02 g03 g2, swapB'_of_lower M D ℓ (t := σ.face0) g2 g1,
        swapB'_of_lt_of_gt M D ℓ (t := σ.face2) g02 g0 g1]
      exact D.lower31p _ _ _ _ _ _ _ _ _ _
    · rw [if_neg (fun h => hσP (hsign.1 h)), if_neg hσP]
      rw [swapB_of_lower M D ℓ (t := σ.face0) g2 g1,
        swapB_of_lt_of_gt M D ℓ (t := σ.face2) g02 g0 g1,
        swapB'_of_lt_of_gt M D ℓ (t := σ.face1) g03 g0 g13,
        swapB'_of_lt M D ℓ (t := σ.face3) g02 g03 g2]
      exact D.lower31n _ _ _ _ _ _ _ _ _ _
  · obtain ⟨hto, hf0, hf1, hf2, hf3, he01, he02, he12, he23, he13, he03⟩ :=
      σ.map_lower30 hf g0 g1 g2
    obtain ⟨g02, g13, g03⟩ := σ.map_lt_of_chain m3 m0 m1 m2 g0 g1 g2
    have hsign := OrdTetrahedron.map_toFun_mem_iff_of_odd hf hP σ cycle4
      sign_cycle4 hto
    unfold tetScalar LabelModel.tetWeight weight
    rw [he01, he02, he12, he23, he13, he03, hf0, hf1, hf2, hf3]
    rw [mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge2) g1,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge1) g13,
      mapLabel_map_of_lt hf D.star ℓ (e := σ.face3.edge0) g2,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face0.edge0) g03,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face0.edge1) g02,
      mapLabel_map_of_gt hf D.star ℓ (e := σ.face1.edge1) g0]
    simp only [mapState_map]
    by_cases hσP : σ.toFun ∈ P
    · rw [if_neg (fun h => hsign.1 h hσP), if_pos hσP]
      rw [swapB_of_lower M D ℓ (t := σ.face1) g13 g0, swapB_of_lt M D ℓ (t := σ.face3) g1 g13 g2,
        swapB'_of_lower M D ℓ (t := σ.face0) g2 g02, swapB'_of_lower M D ℓ (t := σ.face2) g1 g0]
      exact D.lower30p _ _ _ _ _ _ _ _ _ _
    · rw [if_pos (hsign.2 hσP), if_neg hσP]
      rw [swapB_of_lower M D ℓ (t := σ.face0) g2 g02, swapB_of_lower M D ℓ (t := σ.face2) g1 g0,
        swapB'_of_lower M D ℓ (t := σ.face1) g13 g0, swapB'_of_lt M D ℓ (t := σ.face3) g1 g13 g2]
      exact D.lower30n _ _ _ _ _ _ _ _ _ _

end Tetrahedron

/-! ### The state sum of the image -/

section Sum

variable {f : V → W} [(K.map f).IsOrdered] {P : Set (Fin 4 → V)}

/-- The state sum of a label model with a swap symmetry takes the same value on an oriented
singular manifold and on its image under a map that is injective on the vertices and that, on
every ordered tetrahedron, is increasing or moves one vertex down. -/
theorem LabelModel.combSum_map_of_isLoweringPattern (D : M.SwapData)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (hf : Set.InjOn f K.vertices)
    (hpat : ∀ σ : K.OrdTetrahedron, σ.IsLoweringPattern f) :
    M.combSum (K.map f) ((f ∘ ·) '' P) = M.combSum K P := by
  unfold LabelModel.combSum StateSum.combSum
  rw [← finsum_comp_equiv (mapLabel hf D.star)]
  refine finsum_congr fun ℓ => ?_
  congr 1
  · rw [← M.finsum_finprod_tetWeight_eq hK hP ℓ (swapB M D f ℓ) (swapB' M D f ℓ)
      (isDualPair_swapB M D f ℓ), ← finsum_comp_equiv (mapState hf)]
    refine finsum_congr fun s => ?_
    rw [← finprod_comp_equiv (ordTetrahedronEquivMap hf)]
    exact finprod_congr fun σ => tetScalar_map M hf D hP ℓ s σ (hpat σ)
  · rw [← finprod_comp_equiv (ordEdgeEquivMap hf)]
    refine finprod_congr fun e => ?_
    rcases map_lt_or_map_lt hf e.verts_mem (by simp [OrdEdge.verts]) (by simp [OrdEdge.verts])
      (IsOrdered.ne_of_lt e.verts_mem (by simp [OrdEdge.verts]) e.2.1) with h | h
    · rw [mapLabel_map_of_lt hf D.star ℓ h]
    · rw [mapLabel_map_of_gt hf D.star ℓ h, D.d_star]

/-- **Lowering a vertex.**  The state sum of a label model with a swap symmetry takes the same
value on an oriented singular manifold and on its image under a map `f` that is injective on
the vertices and keeps the order of every pair of vertices of a simplex whose upper vertex is
not `v`: in the orders of the image the vertex `v` has been moved down, in every simplex, past
some of the vertices below it. -/
theorem LabelModel.combSum_map_of_forall_lt (D : M.SwapData) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (hf : Set.InjOn f K.vertices) {v : V}
    (hlow : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, x < y → y ≠ v → f x < f y) :
    M.combSum (K.map f) ((f ∘ ·) '' P) = M.combSum K P :=
  M.combSum_map_of_isLoweringPattern D hK hP hf
    fun σ => OrdTetrahedron.isLoweringPattern_of_forall_lt hf hlow σ

end Sum

end StateSum
