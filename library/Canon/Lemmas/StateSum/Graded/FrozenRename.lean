/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.Positional
import Canon.Lemmas.StateSum.LocalOrder
import Canon.Lemmas.TensorNetwork.Frozen

/-!
# Renaming the vertices in a positional state sum

The positional state sum of a label model with the symmetry `LabelModel.SwapData` on an oriented
singular manifold does not change when the vertices are renamed by an injective map `f`, the
weights of the reversed edges being read through the label of the reversed edge, provided that
every triangle either keeps its order or has weight one and lies in no tetrahedron with a ghost
vertex (`StateSum.LabelModel.positionalSum_map`).  So the bases of the triangles that carry
weights or lie against ghosts are never changed.

The weights of the renamed complex are related to those of the complex by
`StateSum.IsRenamedWeights`.
-/

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*}
  {V W : Type*} [LT V] [DecidableEq V] [LT W] [DecidableEq W]

/-- The weights and ghosts `Q'`, `de'`, `wt'` of the image of a complex under `f` are those `Q`,
`de`, `wt` of the complex: a reversed edge reads the label of the reversed edge, and a triangle
keeps its order or has weight one and lies in no tetrahedron with a ghost vertex. -/
structure IsRenamedWeights (K : PreAbstractSimplicialComplex V) [K.IsOrdered] (f : V → W)
    (star : J ≃ J) (Q : Set V) (Q' : Set W) (de : V → V → J → k) (de' : W → W → J → k)
    (wt : V → V → V → I₀ → k) (wt' : W → W → W → I₀ → k) : Prop where
  mem_ghosts : ∀ x ∈ K.vertices, f x ∈ Q' ↔ x ∈ Q
  edge_lt : ∀ e : K.OrdEdge, f e.1.1 < f e.1.2 → ∀ j, de' (f e.1.1) (f e.1.2) j = de e.1.1 e.1.2 j
  edge_gt : ∀ e : K.OrdEdge, f e.1.2 < f e.1.1 →
    ∀ j, de' (f e.1.2) (f e.1.1) (star j) = de e.1.1 e.1.2 j
  triangle : ∀ t : K.OrdTriangle,
    (f t.1.1 < f t.1.2.1 ∧ f t.1.2.1 < f t.1.2.2 ∧
        wt' (f t.1.1) (f t.1.2.1) (f t.1.2.2) = wt t.1.1 t.1.2.1 t.1.2.2) ∨
      ((∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i = 1) ∧
        (∀ t' : (K.map f).OrdTriangle, t'.verts = t.verts.image f →
          ∀ i, wt' t'.1.1 t'.1.2.1 t'.1.2.2 i = 1) ∧
        ∀ σ : K.OrdTetrahedron, t.verts ⊆ σ.verts → ∀ i, σ.toFun i ∉ Q)

omit [LT W] [DecidableEq W] in
/-- Equal complexes with equal orientations have equal positional sums. -/
theorem positionalSum_congr {A B : PreAbstractSimplicialComplex V} [A.IsOrdered] [B.IsOrdered]
    {gp gn : TetWeights k J I₀} {q : Set V} {d : V → V → J → k} {g : V → V → V → I₀ → k}
    {RA RB : Set (Fin 4 → V)} (hA : A = B) (hR : RA = RB) :
    positionalSum gp gn q d g A RA = positionalSum gp gn q d g B RB := by
  subst hA hR
  rfl

section Slot

open Classical

variable {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}

omit [LT W] [DecidableEq W] in
/-- A tetrahedron takes its vectors from triangles in it. -/
theorem verts_subset_of_isVectorSlot {σ : K.OrdTetrahedron} {t : K.OrdTriangle}
    (h : IsVectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P) OrdTetrahedron.face0
      OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t) :
    t.verts ⊆ σ.verts := by
  unfold IsVectorSlot at h
  split_ifs at h <;> rcases h with rfl | rfl <;>
    simp [OrdTriangle.verts, OrdTetrahedron.verts, OrdTetrahedron.face0, OrdTetrahedron.face1,
      OrdTetrahedron.face2, OrdTetrahedron.face3, Finset.insert_subset_iff]

omit [LT W] [DecidableEq W] in
/-- A tetrahedron takes its covectors from triangles in it. -/
theorem verts_subset_of_isCovectorSlot {σ : K.OrdTetrahedron} {t : K.OrdTriangle}
    (h : IsCovectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P) OrdTetrahedron.face0
      OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3 σ t) :
    t.verts ⊆ σ.verts := by
  unfold IsCovectorSlot at h
  split_ifs at h <;> rcases h with rfl | rfl <;>
    simp [OrdTriangle.verts, OrdTetrahedron.verts, OrdTetrahedron.face0, OrdTetrahedron.face1,
      OrdTetrahedron.face2, OrdTetrahedron.face3, Finset.insert_subset_iff]

end Slot

section Orders

/-- The weights of the labels on a copy of the vertices with other orders. -/
noncomputable def orderedEdgeWeight (star : J ≃ J) (de : V → V → J → k) (r : V → V → Prop) :
    OrderCopy r → OrderCopy r → J → k :=
  fun x y j =>
    haveI := Classical.propDecidable (OrderCopy.val x < OrderCopy.val y)
    if OrderCopy.val x < OrderCopy.val y then de (OrderCopy.val x) (OrderCopy.val y) j
    else de (OrderCopy.val y) (OrderCopy.val x) (star.symm j)

/-- The weights of the states on a copy of the vertices with other orders. -/
noncomputable def orderedTriangleWeight (wt : V → V → V → I₀ → k) (r : V → V → Prop) :
    OrderCopy r → OrderCopy r → OrderCopy r → I₀ → k :=
  fun x y z =>
    haveI := Classical.propDecidable
      (OrderCopy.val x < OrderCopy.val y ∧ OrderCopy.val y < OrderCopy.val z)
    if OrderCopy.val x < OrderCopy.val y ∧ OrderCopy.val y < OrderCopy.val z then
      wt (OrderCopy.val x) (OrderCopy.val y) (OrderCopy.val z)
    else fun _ => 1

variable {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {r : V → V → Prop}

omit [LT V] [K.IsOrdered] in
/-- A face of a copy gives a face of the complex. -/
theorem mem_faces_of_mem_map_of {s : Finset (OrderCopy r)}
    (hs : s ∈ (K.map (OrderCopy.of r)).faces) : s.image OrderCopy.val ∈ K.faces := by
  obtain ⟨t, ht, rfl⟩ := mem_faces_map.1 hs
  rw [Finset.image_image]
  exact (Finset.image_id' (s := t)).symm ▸ ht

omit [LT V] [K.IsOrdered] in
/-- The vertices of a triangle of a copy span a face of the complex. -/
theorem val_mem_of_ordTriangle (t : (K.map (OrderCopy.of r)).OrdTriangle) :
    ({OrderCopy.val t.1.1, OrderCopy.val t.1.2.1, OrderCopy.val t.1.2.2} : Finset V) ∈ K.faces := by
  simpa [Finset.image_insert] using mem_faces_of_mem_map_of t.2.2.2

omit [LT W] [DecidableEq W] in
/-- A triangle of a copy is a triangle of the complex, possibly in another order. -/
theorem exists_triangle_of_map (t : (K.map (OrderCopy.of r)).OrdTriangle)
    [(K.map (OrderCopy.of r)).IsOrdered] :
    ∃ u : K.OrdTriangle,
      u.verts = {OrderCopy.val t.1.1, OrderCopy.val t.1.2.1, OrderCopy.val t.1.2.2} := by
  refine OrdTriangle.exists_verts_eq (val_mem_of_ordTriangle t) ?_
  have := t.card_verts
  rw [OrdTriangle.verts] at this
  exact this

omit [Field k] [DecidableEq V] in
/-- The weight of an edge that has the order of the complex. -/
theorem orderedEdgeWeight_of_lt {de : V → V → J → k} {star : J ≃ J} {x y : OrderCopy r} {j : J}
    (h : OrderCopy.val x < OrderCopy.val y) :
    orderedEdgeWeight star de r x y j = de (OrderCopy.val x) (OrderCopy.val y) j := by
  simp [orderedEdgeWeight, h]

omit [Field k] [DecidableEq V] in
/-- The weight of a reversed edge. -/
theorem orderedEdgeWeight_of_gt {de : V → V → J → k} {star : J ≃ J} {x y : OrderCopy r} {j : J}
    {s : Finset V} (hs : s ∈ K.faces) (hx : OrderCopy.val x ∈ s) (hy : OrderCopy.val y ∈ s)
    (h : OrderCopy.val y < OrderCopy.val x) :
    orderedEdgeWeight star de r x y j = de (OrderCopy.val y) (OrderCopy.val x) (star.symm j) := by
  simp [orderedEdgeWeight, IsOrdered.not_lt_of_lt hs hy hx h]

end Orders


section Chain

variable {V W : Type*} [LT V] [DecidableEq V] [LinearOrder W]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {f : V → W} {star : J ≃ J}
  {Q : Set V} {Q' : Set W} {de : V → V → J → k} {de' : W → W → J → k}
  {wt : V → V → V → I₀ → k} {wt' : W → W → W → I₀ → k}
  (h : IsRenamedWeights K f star Q Q' de de' wt wt')

include h

/-- From a copy of the vertices to one in which more pairs have the order of `f`. -/
theorem IsRenamedWeights.orderCopy_orderCopy {r r' : V → V → Prop} (hK' : K.IsVertexOrder r')
    [(K.map (OrderCopy.of r)).IsOrdered]
    (hr : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, r x y → x < y ∨ f x < f y)
    (hr' : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, r' x y → x < y ∨ f x < f y)
    (hmono : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, r x y → r' y x → x < y) :
    IsRenamedWeights (K.map (OrderCopy.of r)) (fun x => OrderCopy.of r' (OrderCopy.val x)) star
      (OrderCopy.val ⁻¹' Q) (OrderCopy.val ⁻¹' Q) (orderedEdgeWeight star de r)
      (orderedEdgeWeight star de r') (orderedTriangleWeight wt r)
      (orderedTriangleWeight wt r') where
  mem_ghosts _ _ := Iff.rfl
  edge_lt _ _ _ := rfl
  edge_gt e he j := by
    have hs : ({OrderCopy.val e.1.1, OrderCopy.val e.1.2} : Finset V) ∈ K.faces := by
      simpa [Finset.image_insert] using mem_faces_of_mem_map_of e.2.2
    have hlt : OrderCopy.val e.1.1 < OrderCopy.val e.1.2 :=
      hmono _ hs _ (by simp) _ (by simp) e.2.1 he
    show orderedEdgeWeight star de r' (OrderCopy.of r' (OrderCopy.val e.1.2))
      (OrderCopy.of r' (OrderCopy.val e.1.1)) (star j) = _
    rw [orderedEdgeWeight_of_lt hlt, orderedEdgeWeight_of_gt (K := K) hs
      (x := OrderCopy.of r' (OrderCopy.val e.1.2)) (y := OrderCopy.of r' (OrderCopy.val e.1.1))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (Finset.mem_insert_self _ _) hlt,
      Equiv.symm_apply_apply]
    rfl
  triangle t := by
    obtain ⟨u, hu⟩ := exists_triangle_of_map t
    set a := OrderCopy.val t.1.1
    set b := OrderCopy.val t.1.2.1
    set c := OrderCopy.val t.1.2.2
    have ha : a ∈ u.verts := by simp [hu]
    have hb : b ∈ u.verts := by simp [hu]
    have hc : c ∈ u.verts := by simp [hu]
    rcases h.triangle u with ⟨h01, h12, -⟩ | ⟨hw, -, hQ⟩
    · -- the triangle keeps its order
      have key : ∀ x ∈ u.verts, ∀ y ∈ u.verts, x < y → f x < f y := by
        have h02 := h01.trans h12
        intro x hx y hy hxy
        simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne := IsOrdered.ne_of_lt u.verts_mem (by simp [OrdTriangle.verts, hx]) hxy
        have hgt : ∀ {p q}, p ∈ u.verts → q ∈ u.verts → p < q → ¬ q < p :=
          fun hp hq => IsOrdered.not_lt_of_lt u.verts_mem hp hq
        have m0 : u.1.1 ∈ u.verts := by simp [OrdTriangle.verts]
        have m1 : u.1.2.1 ∈ u.verts := by simp [OrdTriangle.verts]
        have m2 : u.1.2.2 ∈ u.verts := by simp [OrdTriangle.verts]
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
            | exact absurd rfl hne
            | assumption
            | exact absurd hxy (hgt m0 m1 u.2.1)
            | exact absurd hxy (hgt m1 m2 u.2.2.1)
            | exact absurd hxy (hgt m0 m2
                (IsOrdered.lt_trans_of_mem u.verts_mem m0 m1 m2 u.2.1 u.2.2.1))
      have back : ∀ {r₀ : V → V → Prop}, (∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, r₀ x y →
          x < y ∨ f x < f y) → ∀ x ∈ u.verts, ∀ y ∈ u.verts, x ≠ y → r₀ x y → x < y := by
        intro r₀ hr₀ x hx y hy hne hxy
        rcases hr₀ _ u.verts_mem x hx y hy hxy with h' | h'
        · exact h'
        · exact (IsOrdered.lt_or_gt_of_ne u.verts_mem hx hy hne).resolve_right
            fun h'' => lt_asymm h' (key y hy x hx h'')
      have hne : a ≠ b ∧ b ≠ c := by
        constructor <;> intro e
        · exact IsOrdered.ne_of_lt t.verts_mem (by simp [OrdTriangle.verts]) t.2.1 e
        · exact IsOrdered.ne_of_lt t.verts_mem (by simp [OrdTriangle.verts]) t.2.2.1 e
      have hab : a < b := back hr a ha b hb hne.1 t.2.1
      have hbc : b < c := back hr b hb c hc hne.2 t.2.2.1
      have keep : ∀ x ∈ u.verts, ∀ y ∈ u.verts, x < y → r' x y := by
        intro x hx y hy hxy
        have hne := IsOrdered.ne_of_lt u.verts_mem hx hxy
        refine ((hK' _ u.verts_mem).2.2 x hx y hy hne).resolve_right fun h' => ?_
        exact IsOrdered.not_lt_of_lt u.verts_mem hx hy hxy (back hr' y hy x hx hne.symm h')
      exact Or.inl ⟨keep a ha b hb hab, keep b hb c hc hbc, rfl⟩
    · have hone : ∀ x y z : V, ({x, y, z} : Finset V) = u.verts → x < y → y < z → ∀ i,
          wt x y z i = 1 := by
        intro x y z he hxy hyz i
        have e : (⟨(x, y, z), hxy, hyz, Eq.mpr (congrArg (· ∈ K.faces) he) u.verts_mem⟩ :
            K.OrdTriangle) = u :=
          OrdTriangle.verts_injective he
        have h' := hw i
        rw [← e] at h'
        exact h'
      refine Or.inr ⟨fun i => ?_, fun t' ht' i => ?_, fun σ hσ i => ?_⟩
      · unfold orderedTriangleWeight
        split_ifs with hh
        · exact hone _ _ _ hu.symm hh.1 hh.2 i
        · rfl
      · unfold orderedTriangleWeight
        split_ifs with hh
        · refine hone _ _ _ ?_ hh.1 hh.2 i
          have ht'' := congrArg (Finset.image OrderCopy.val) ht'
          rw [Finset.image_image] at ht''
          simp only [OrdTriangle.verts, Finset.image_insert, Finset.image_singleton] at ht''
          exact ht''.trans hu.symm
        · rfl
      · have hσf := mem_faces_of_mem_map_of σ.verts_mem
        obtain ⟨σ₀, hσ₀⟩ := OrdTetrahedron.exists_verts_eq hσf
          ((Finset.card_image_of_injective _ fun _ _ e => e).trans σ.card_verts)
        have hsub : u.verts ⊆ σ₀.verts := by
          rw [hu, hσ₀]
          have := Finset.image_subset_image (f := OrderCopy.val) hσ
          simpa [OrdTriangle.verts, Finset.image_insert, a, b, c] using this
        have : OrderCopy.val (σ.toFun i) ∈ σ₀.verts := by
          rw [hσ₀, ← σ.image_toFun]
          exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        rw [← σ₀.image_toFun] at this
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
        intro hi
        exact hQ σ₀ hsub j (hj ▸ hi)

omit [LinearOrder W] h in
/-- From the complex to the copy with the same orders. -/
theorem isRenamedWeights_orderCopy {r : V → V → Prop}
    (hr : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, (r x y ↔ x < y)) :
    IsRenamedWeights K (OrderCopy.of r) star Q (OrderCopy.val ⁻¹' Q) de
      (orderedEdgeWeight star de r) wt (orderedTriangleWeight wt r) where
  mem_ghosts _ _ := Iff.rfl
  edge_lt e _ j := orderedEdgeWeight_of_lt e.2.1
  edge_gt e he _ := absurd ((hr _ e.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _
      (Finset.mem_insert_self _ _)).1 he)
    (IsOrdered.not_lt_of_lt e.2.2 (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e.2.1)
  triangle t := by
    refine Or.inl ⟨(hr _ t.2.2.2 _ (Finset.mem_insert_self _ _) _
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2 t.2.1,
      (hr _ t.2.2.2 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) _
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
          t.2.2.1, ?_⟩
    exact if_pos ⟨t.2.1, t.2.2.1⟩

/-- From a copy whose orders are those of `f` to the image. -/
theorem IsRenamedWeights.from_orderCopy {r : V → V → Prop} [(K.map (OrderCopy.of r)).IsOrdered]
    (hr : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, r x y → f x < f y) :
    IsRenamedWeights (K.map (OrderCopy.of r)) (fun x => f (OrderCopy.val x)) star
      (OrderCopy.val ⁻¹' Q) Q' (orderedEdgeWeight star de r) de'
      (orderedTriangleWeight wt r) wt' where
  mem_ghosts z hz := by
    rw [vertices_map] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    exact h.mem_ghosts z hz
  edge_lt e he j := by
    have hs : ({OrderCopy.val e.1.1, OrderCopy.val e.1.2} : Finset V) ∈ K.faces := by
      simpa [Finset.image_insert] using mem_faces_of_mem_map_of e.2.2
    rcases IsOrdered.lt_or_gt_of_ne hs (by simp) (by simp)
      (fun e' => he.ne (congrArg f e')) with hlt | hgt
    · rw [orderedEdgeWeight_of_lt hlt]
      exact h.edge_lt ⟨(_, _), hlt, hs⟩ he j
    · rw [orderedEdgeWeight_of_gt (K := K) hs (by simp) (by simp) hgt,
        ← h.edge_gt ⟨(OrderCopy.val e.1.2, OrderCopy.val e.1.1), hgt,
          by rw [Finset.pair_comm]; exact hs⟩ he (star.symm j),
        Equiv.apply_symm_apply]
  edge_gt e he _ := by
    have hs : ({OrderCopy.val e.1.1, OrderCopy.val e.1.2} : Finset V) ∈ K.faces := by
      simpa [Finset.image_insert] using mem_faces_of_mem_map_of e.2.2
    exact absurd he (lt_asymm (hr _ hs _ (by simp) _ (by simp) e.2.1))
  triangle t := by
    obtain ⟨u, hu⟩ := exists_triangle_of_map t
    have hf01 := hr _ (val_mem_of_ordTriangle t) _ (Finset.mem_insert_self _ _) _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) t.2.1
    have hf12 := hr _ (val_mem_of_ordTriangle t) _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) t.2.2.1
    refine Or.inl ⟨hf01, hf12, funext fun i => ?_⟩
    unfold orderedTriangleWeight
    rcases h.triangle u with ⟨h01, h12, hw⟩ | ⟨hw, hw', -⟩
    · have himg : ({f (OrderCopy.val t.1.1), f (OrderCopy.val t.1.2.1),
          f (OrderCopy.val t.1.2.2)} : Finset W) = {f u.1.1, f u.1.2.1, f u.1.2.2} := by
        have := congrArg (Finset.image f) hu.symm
        simpa [OrdTriangle.verts, Finset.image_insert] using this
      have ht' : (⟨(_, _, _), hf01, hf12, mem_faces_map.2 ⟨_, val_mem_of_ordTriangle t,
          by simp [Finset.image_insert]⟩⟩ : (K.map f).OrdTriangle) =
          ⟨(f u.1.1, f u.1.2.1, f u.1.2.2), h01, h12,
            mem_faces_map.2 ⟨_, u.2.2.2, by simp [Finset.image_insert]⟩⟩ :=
        OrdTriangle.verts_injective himg
      have e1 := congrArg (fun p => p.1.1) ht'
      have e2 := congrArg (fun p => p.1.2.1) ht'
      have e3 := congrArg (fun p => p.1.2.2) ht'
      simp only at e1 e2 e3
      have hi : ∀ x ∈ u.verts, ∀ y ∈ u.verts, f x = f y → x = y := by
        intro x hx y hy
        simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton] at hx hy
        have h02 := h01.trans h12
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> intro e <;>
          first
            | rfl
            | exact absurd e h01.ne
            | exact absurd e h12.ne
            | exact absurd e h02.ne
            | exact absurd e h01.ne'
            | exact absurd e h12.ne'
            | exact absurd e h02.ne'
      have q1 := hi _ (by simp [hu]) _ (by simp [OrdTriangle.verts]) e1
      have q2 := hi _ (by simp [hu]) _ (by simp [OrdTriangle.verts]) e2
      have q3 := hi _ (by simp [hu]) _ (by simp [OrdTriangle.verts]) e3
      rw [q1, q2, q3, if_pos ⟨u.2.1, u.2.2.1⟩, hw]
    · rw [hw' ⟨(f (OrderCopy.val t.1.1), f (OrderCopy.val t.1.2.1), f (OrderCopy.val t.1.2.2)),
        hf01, hf12, mem_faces_map.2 ⟨_, val_mem_of_ordTriangle t, by simp [Finset.image_insert]⟩⟩
        (by rw [hu]; simp [OrdTriangle.verts, Finset.image_insert]) i]
      split_ifs with hh
      · have : (⟨(_, _, _), hh.1, hh.2, val_mem_of_ordTriangle t⟩ : K.OrdTriangle) = u :=
          OrdTriangle.verts_injective hu.symm
        subst this
        exact (hw i).symm
      · rfl

end Chain

namespace LabelModel

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  (M : LabelModel.{u, v, w, x} k J I₀)
  {V W : Type*} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered] {P : Set (Fin 4 → V)}
  {f : V → W} [(K.map f).IsOrdered] {Q : Set V} {Q' : Set W} {de : V → V → J → k}
  {de' : W → W → J → k} {wt : V → V → V → I₀ → k} {wt' : W → W → W → I₀ → k}

/-- The positional state sum is unchanged by a renaming that, on every ordered tetrahedron, is
increasing or moves one vertex down. -/
theorem positionalSum_map_of_isLoweringPattern (D : M.SwapData) (hK : K.IsSingularManifold)
    (hP : K.IsOrientation P) (hf : Set.InjOn f K.vertices)
    (hpat : ∀ σ : K.OrdTetrahedron, σ.IsLoweringPattern f)
    (h : IsRenamedWeights K f D.star Q Q' de de' wt wt') :
    positionalSum M.gp M.gn Q' de' wt' (K.map f) ((f ∘ ·) '' P) =
      positionalSum M.gp M.gn Q de wt K P := by
  classical
  have : Finite K.OrdTriangle := finite_ordTriangle hK.1
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  let : Fintype K.OrdTriangle := Fintype.ofFinite _
  let : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  -- the weights of the triangles
  have hwt : ∀ (t : K.OrdTriangle) (i : I₀),
      wt' (ordTriangleEquivMap hf t).1.1 (ordTriangleEquivMap hf t).1.2.1
        (ordTriangleEquivMap hf t).1.2.2 i = wt t.1.1 t.1.2.1 t.1.2.2 i := by
    intro t i
    rcases h.triangle t with ⟨h01, h12, hw⟩ | ⟨hw, hw', -⟩
    · rw [ordTriangleEquivMap_eq hf (t' := ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), h01, h12,
        mem_faces_map.2 ⟨_, t.2.2.2, by simp [Finset.image_insert]⟩⟩)
        (by simp [OrdTriangle.verts, Finset.image_insert])]
      exact congrFun hw i
    · rw [hw i, hw' _ (verts_ordTriangleEquivMap hf t) i]
  -- the ghost tetrahedra
  have hghost : ∀ σ : K.OrdTetrahedron,
      (∃ i, (ordTetrahedronEquivMap hf σ).toFun i ∈ Q') ↔ ∃ i, σ.toFun i ∈ Q := by
    intro σ
    have hv : ∀ x ∈ σ.verts, (f x ∈ Q' ↔ x ∈ Q) := fun x hx =>
      h.mem_ghosts x (subset_vertices_of_mem σ.verts_mem (Finset.mem_coe.2 hx))
    constructor
    · rintro ⟨i, hi⟩
      have : (ordTetrahedronEquivMap hf σ).toFun i ∈ σ.verts.image f := by
        rw [← verts_ordTetrahedronEquivMap hf σ, ← OrdTetrahedron.image_toFun]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨x, hx, hxi⟩ := Finset.mem_image.1 this
      rw [← hxi, hv x hx] at hi
      rw [← σ.image_toFun] at hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨j, hi⟩
    · rintro ⟨i, hi⟩
      have hx : σ.toFun i ∈ σ.verts := by
        rw [← σ.image_toFun]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have : f (σ.toFun i) ∈ (ordTetrahedronEquivMap hf σ).verts := by
        rw [verts_ordTetrahedronEquivMap hf σ]
        exact Finset.mem_image_of_mem _ hx
      rw [← OrdTetrahedron.image_toFun] at this
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
      exact ⟨j, hj ▸ (hv _ hx).2 hi⟩
  let F : K.OrdTriangle → Prop := fun t => f t.1.1 < f t.1.2.1 ∧ f t.1.2.1 < f t.1.2.2
  have hnot : ∀ t, ¬ F t → (∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i = 1) ∧
      ∀ σ : K.OrdTetrahedron, t.verts ⊆ σ.verts → ∀ i, σ.toFun i ∉ Q := by
    intro t ht
    rcases h.triangle t with ⟨h01, h12, -⟩ | ⟨hw, -, hQ⟩
    · exact absurd ⟨h01, h12⟩ ht
    · exact ⟨hw, hQ⟩
  unfold positionalSum
  rw [← finsum_comp_equiv (mapLabel hf D.star)]
  refine finsum_congr fun ℓ => ?_
  congr 1
  · rw [← finsum_comp_equiv (mapState hf)]
    let Θ := {σ : K.OrdTetrahedron // ∀ i, σ.toFun i ∉ Q}
    have hslot : ∀ (R : K.OrdTetrahedron → K.OrdTriangle → Prop) (t : K.OrdTriangle), ¬ F t →
        (∀ σ, R σ t → t.verts ⊆ σ.verts) → (∃! σ, R σ t) →
        ∃! σ : Θ, R σ.1 t := by
      rintro R t ht hR ⟨σ, hσ, huniq⟩
      exact ⟨⟨σ, (hnot t ht).2 σ (hR σ hσ)⟩, hσ, fun σ' hσ' => Subtype.ext (huniq σ'.1 hσ')⟩
    have key := sum_prod_weight_mul_eq_of_forall_frozen (k := k) (T := K.OrdTriangle) (Θ := Θ) F
      (X := fun t => M.X (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (Y := fun t => M.Y (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (fun σ : Θ => σ.1.toFun ∈ P) (fun σ => σ.1.face0) (fun σ => σ.1.face1) (fun σ => σ.1.face2)
      (fun σ => σ.1.face3)
      (fun σ => M.Wp (ℓ σ.1.face3.edge2) (ℓ σ.1.face3.edge1) (ℓ σ.1.face3.edge0)
        (ℓ σ.1.face0.edge0) (ℓ σ.1.face0.edge1) (ℓ σ.1.face1.edge1))
      (fun σ => M.Wn (ℓ σ.1.face3.edge2) (ℓ σ.1.face3.edge1) (ℓ σ.1.face3.edge0)
        (ℓ σ.1.face0.edge0) (ℓ σ.1.face0.edge1) (ℓ σ.1.face1.edge1))
      (fun σ => ⟨σ.1.face0_ne_face2, σ.1.face1_ne_face3⟩)
      (fun t ht => hslot (IsVectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3)
        t ht (fun σ hσ => verts_subset_of_isVectorSlot hσ) (existsUnique_vectorSlot hK hP t))
      (fun t ht => hslot (IsCovectorSlot (fun σ : K.OrdTetrahedron => σ.toFun ∈ P)
          OrdTetrahedron.face0 OrdTetrahedron.face1 OrdTetrahedron.face2 OrdTetrahedron.face3)
        t ht (fun σ hσ => verts_subset_of_isCovectorSlot hσ) (existsUnique_covectorSlot hK hP t))
      (fun t => M.pairing (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (swapB M D f ℓ) (swapB' M D f ℓ)
      (fun t => M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (fun t => M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
      (fun t _ => isDualPair_swapB M D f ℓ t)
      (fun t _ => M.isDualPair _ _ _)
      (fun t ht => by
        have h02 : f t.1.1 < f t.1.2.2 := map_lt_trans t.verts_mem (by simp [OrdTriangle.verts])
          (by simp [OrdTriangle.verts]) (by simp [OrdTriangle.verts]) ht.1 ht.2
        exact ⟨swapB_of_lt M D ℓ ht.1 h02 ht.2, swapB'_of_lt M D ℓ ht.1 h02 ht.2⟩)
      (fun t i => wt t.1.1 t.1.2.1 t.1.2.2 i) (fun t ht => (hnot t ht).1)
    have hprod : ∀ (g : K.OrdTetrahedron → k),
        ∏ᶠ σ : K.OrdTetrahedron, (if ∃ i, σ.toFun i ∈ Q then 1 else g σ) = ∏ σ : Θ, g σ.1 := by
      intro g
      rw [finprod_eq_prod_of_fintype, Finset.prod_ite, Finset.prod_const_one, one_mul]
      exact Finset.prod_subtype _ (fun σ => by simp) g
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans (key.trans
      (Finset.sum_congr rfl fun s _ => ?_))
    · rw [← finprod_comp_equiv (ordTetrahedronEquivMap hf),
        ← finprod_comp_equiv (ordTriangleEquivMap hf)]
      congr 1
      · refine Eq.trans ?_ (hprod fun σ => M.tetWeight P ℓ σ (fun t => swapB M D f ℓ t (s t))
          (fun t => swapB' M D f ℓ t (s t)))
        refine finprod_congr fun σ => ?_
        by_cases hσ : ∃ i, σ.toFun i ∈ Q
        · rw [if_pos ((hghost σ).2 hσ), if_pos hσ]
        · rw [if_neg (mt (hghost σ).1 hσ), if_neg hσ]
          exact tetScalar_map M hf D hP ℓ s σ (hpat σ)
      · rw [finprod_eq_prod_of_fintype]
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [mapState_map, hwt]
    · congr 1
      · rw [hprod]
        exact Finset.prod_congr rfl fun σ _ => (M.tetScalar_eq_tetWeight P ℓ s σ.1).symm
      · rw [finprod_eq_prod_of_fintype]
  · rw [← finprod_comp_equiv (ordEdgeEquivMap hf)]
    refine finprod_congr fun e => ?_
    rcases map_lt_or_map_lt hf e.verts_mem (by simp [OrdEdge.verts]) (by simp [OrdEdge.verts])
      (IsOrdered.ne_of_lt e.verts_mem (by simp [OrdEdge.verts]) e.2.1) with hlt | hgt
    · rw [mapLabel_map_of_lt hf D.star ℓ hlt, ordEdgeEquivMap_eq hf (e' := ⟨(f e.1.1, f e.1.2),
        hlt, mem_faces_map.2 ⟨_, e.2.2, by simp [Finset.image_insert]⟩⟩)
        (by simp [OrdEdge.verts, Finset.image_insert])]
      exact h.edge_lt e hlt _
    · rw [mapLabel_map_of_gt hf D.star ℓ hgt, ordEdgeEquivMap_eq hf (e' := ⟨(f e.1.2, f e.1.1),
        hgt, mem_faces_map.2 ⟨_, e.2.2, by rw [Finset.image_insert, Finset.image_singleton,
          Finset.pair_comm]⟩⟩)
        (by simp [OrdEdge.verts, Finset.image_insert, Finset.pair_comm])]
      exact h.edge_gt e hgt _

/-- **Renaming the vertices.**  The positional state sum of a label model with the symmetry
`LabelModel.SwapData` on an oriented singular manifold is unchanged by an injective renaming of
the vertices into a linear order that keeps the order of every triangle that carries a weight or
lies in a tetrahedron with a ghost vertex. -/
theorem positionalSum_map {W : Type*} [LinearOrder W] {f : V → W} {Q' : Set W}
    {de' : W → W → J → k} {wt' : W → W → W → I₀ → k} (D : M.SwapData)
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (hf : Set.InjOn f K.vertices)
    (h : IsRenamedWeights K f D.star Q Q' de de' wt wt') :
    positionalSum M.gp M.gn Q' de' wt' (K.map f) ((f ∘ ·) '' P) =
      positionalSum M.gp M.gn Q de wt K P := by
  have hfin : K.vertices.Finite := finite_vertices hK.1
  have hcompat : ∀ T : Set V, ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, loweredLT f T x y →
      x < y ∨ f x < f y := fun T _ _ _ _ _ _ h' => h'.elim (Or.inr ·.2) (Or.inl ·.2.2)
  have step : ∀ (n : ℕ) (T : Set V), T ⊆ K.vertices →
      (∀ x ∈ T, ∀ y ∈ K.vertices, y ∉ T → f x < f y) → (K.vertices \ T).ncard = n →
      ∀ hO : (K.map (OrderCopy.of (loweredLT f T))).IsOrdered,
        positionalSum M.gp M.gn Q' de' wt' (K.map f) ((f ∘ ·) '' P) =
          positionalSum M.gp M.gn (OrderCopy.val ⁻¹' Q)
            (orderedEdgeWeight D.star de (loweredLT f T))
            (orderedTriangleWeight wt (loweredLT f T))
            (K.map (OrderCopy.of (loweredLT f T)))
            ((OrderCopy.of (loweredLT f T) ∘ ·) '' P) := by
    intro n
    induction n with
    | zero =>
      intro T hTK hT hn hO
      have hall : K.vertices ⊆ T := by
        rw [← Set.sdiff_eq_empty]
        exact (Set.ncard_eq_zero (hfin.subset Set.sdiff_subset)).1 hn
      let c := OrderCopy.of (loweredLT f T)
      let g : OrderCopy (loweredLT f T) → W := fun x => f (OrderCopy.val x)
      have hc : Set.InjOn c K.vertices := (OrderCopy.of_injective _).injOn
      have hinc : ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, loweredLT f T x y → f x < f y := by
        rintro s hs x hx y hy (⟨-, h'⟩ | ⟨hxT, -, -⟩)
        · exact h'
        · exact absurd (hall (subset_vertices_of_mem hs (Finset.mem_coe.2 hx))) hxT
      have hgc : Set.InjOn g (K.map c).vertices := by
        rw [vertices_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h'
        exact congrArg c (hf hx hy h')
      have hO' : ((K.map c).map g).IsOrdered := isOrdered_of_linearOrder _
      have key := M.positionalSum_map_of_isLoweringPattern (K := K.map c) (f := g) D
        (hK.map_of_injOn hc) (hP.map_of_injOn hc) hgc
        (fun σ => OrdTetrahedron.isLoweringPattern_of_forall_lt hgc (v := σ.1.1) (by
          rintro s hs x hx y hy hxy -
          exact hinc _ (mem_faces_of_mem_map_of hs) _ (Finset.mem_image_of_mem _ hx) _
            (Finset.mem_image_of_mem _ hy) hxy) σ)
        (h.from_orderCopy hinc)
      exact (positionalSum_congr (map_map K c g).symm (Set.image_image _ _ _).symm).trans key
    | succ n ih =>
      intro T hTK hT hn hO
      have hfin' : (K.vertices \ T).Finite := hfin.subset Set.sdiff_subset
      have hne : (K.vertices \ T).Nonempty := by
        rw [← Set.ncard_pos hfin', hn]
        exact Nat.succ_pos n
      obtain ⟨v, hv, hmin⟩ := Set.exists_min_image (K.vertices \ T) f hfin' hne
      have hT'K : insert v T ⊆ K.vertices := Set.insert_subset hv.1 hTK
      have hlt : ∀ y ∈ K.vertices, y ∉ T → y ≠ v → f v < f y := fun y hy hyT hyv =>
        lt_of_le_of_ne (hmin y ⟨hy, hyT⟩) fun e => hyv (hf hy hv.1 e.symm)
      have hT' : ∀ x ∈ insert v T, ∀ y ∈ K.vertices, y ∉ insert v T → f x < f y := by
        rintro x (rfl | hx) y hy hyT'
        · exact hlt y hy (fun h => hyT' (Set.mem_insert_of_mem _ h))
            (fun h => hyT' (h ▸ Set.mem_insert _ _))
        · exact hT x hx y hy fun h => hyT' (Set.mem_insert_of_mem _ h)
      have hcard : (K.vertices \ insert v T).ncard = n := by
        have e : K.vertices \ insert v T = (K.vertices \ T) \ {v} := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          tauto
        rw [e, Set.ncard_sdiff_singleton_of_mem hv, hn]
        rfl
      have hV' := isVertexOrder_loweredLT hf hT'
      have hO₁ : (K.map (OrderCopy.of (loweredLT f (insert v T)))).IsOrdered :=
        isOrdered_map_of hV'
      rw [ih (insert v T) hT'K hT' hcard hO₁]
      let c := OrderCopy.of (loweredLT f T)
      let c' := OrderCopy.of (loweredLT f (insert v T))
      let g : OrderCopy (loweredLT f T) → OrderCopy (loweredLT f (insert v T)) :=
        fun x => c' (OrderCopy.val x)
      have hc : Set.InjOn c K.vertices := (OrderCopy.of_injective _).injOn
      have hO' : ((K.map c).map g).IsOrdered := by
        rw [show (K.map c).map g = K.map c' from map_map K c g]
        exact hO₁
      have : (K.map (g ∘ c)).IsOrdered := hO₁
      have hgc : Set.InjOn g (K.map c).vertices := fun x _ y _ h' => h'
      have key := M.positionalSum_map_of_isLoweringPattern (K := K.map c) (f := g) D
        (hK.map_of_injOn hc) (hP.map_of_injOn hc) hgc
        (fun σ => OrdTetrahedron.isLoweringPattern_of_forall_lt hgc (v := c v) (by
          rintro s hs x hx y hy hxy hyv
          obtain ⟨s', hs', rfl⟩ := mem_faces_map.1 hs
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
          have hy'v := subset_vertices_of_mem hs' (Finset.mem_coe.2 hy')
          have hy'v' : y' ≠ v := fun e => hyv (congrArg c e)
          rcases hxy with ⟨hm, h'⟩ | ⟨hxT, hyT, h'⟩
          · exact Or.inl ⟨hm.imp (Set.mem_insert_of_mem _) (Set.mem_insert_of_mem _), h'⟩
          · by_cases hxv : x' = v
            · subst hxv
              exact Or.inl ⟨Or.inl (Set.mem_insert _ _), hlt y' hy'v hyT hy'v'⟩
            · exact Or.inr ⟨fun h'' => (Set.mem_insert_iff.1 h'').elim hxv hxT,
                fun h'' => (Set.mem_insert_iff.1 h'').elim hy'v' hyT, h'⟩) σ)
        (h.orderCopy_orderCopy hV' (hcompat T) (hcompat (insert v T)) (by
          rintro s hs x hx y hy (⟨hm, h'⟩ | ⟨hxT, hyT, h'⟩) (⟨-, h''⟩ | ⟨hyT', hxT', h''⟩)
          · exact absurd h'' (lt_asymm h')
          · rcases hm with hm | hm
            · exact absurd (Set.mem_insert_of_mem _ hm) hxT'
            · exact absurd (Set.mem_insert_of_mem _ hm) hyT'
          · exact h'
          · exact h'))
      exact (positionalSum_congr (map_map K c g).symm (Set.image_image _ _ _).symm).trans key
  have hV₀ := isVertexOrder_loweredLT (K := K) (T := (∅ : Set V)) hf
    fun x hx => absurd hx (Set.notMem_empty x)
  have hO₀ : (K.map (OrderCopy.of (loweredLT f ∅))).IsOrdered := isOrdered_map_of hV₀
  rw [step _ ∅ (Set.empty_subset _) (fun x hx => absurd hx (Set.notMem_empty x)) rfl hO₀]
  exact M.positionalSum_map_of_isLoweringPattern D hK hP (OrderCopy.of_injective _).injOn
    (fun σ => OrdTetrahedron.isLoweringPattern_of_forall_lt (OrderCopy.of_injective _).injOn
      (v := σ.1.1) (fun s hs x hx y hy hxy _ =>
        Or.inr ⟨Set.notMem_empty x, Set.notMem_empty y, hxy⟩) σ)
    (isRenamedWeights_orderCopy fun s hs x hx y hy => ⟨fun h' => h'.elim
      (fun h'' => h''.1.elim (absurd · (Set.notMem_empty x)) (absurd · (Set.notMem_empty y)))
      (·.2.2), fun h' => Or.inr ⟨Set.notMem_empty x, Set.notMem_empty y, h'⟩⟩)

end LabelModel

end StateSum
