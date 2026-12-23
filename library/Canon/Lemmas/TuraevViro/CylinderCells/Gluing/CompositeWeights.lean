/-
The edges, vertices and weights of a composite of two cobordisms.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.Composite
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.PushoutSum
import Canon.TuraevViro.StateSumInvariant

/-!
# The weights of a composite

The edges and vertices of a composite of two cobordisms are those of the two parts, glued along the
edges and vertices of the common surface. So the vertex number and the weights of the edges are
those of the two parts.

## Main results

* `TuraevViro.CombinatorialCobordism.isGluedAlong_edge`, `isGluedAlong_vertex`: the edges and
  vertices of a composite.
* `TuraevViro.CombinatorialCobordism.twiceVertexNumber_trans`, `finprod_edgeWeight_trans`: its
  vertex number and the product of its weights.
-/

open Function

namespace TuraevViro.CombinatorialCobordism

open CellGluing.Seam

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃)

/-- The vertices of the composite. -/
theorem isGluedAlong_vertex : IsGluedAlong (W.seam W').vertexInl (W.seam W').vertexInr
    W.target.vertex W'.source.vertex where
  left_injective := W.vertexInl_injective W'
  right_injective := W.vertexInr_injective W'
  source_injective := W.targetVertex_injective
  target_injective := W'.sourceVertex_injective
  exists_or := W.exists_vertex W'
  eq_iff _ _ := W.vertexInl_eq_vertexInr_iff W'

/-- The edges of the composite. -/
theorem isGluedAlong_edge : IsGluedAlong (W.seam W').edgeInl (W.seam W').edgeInr
    (fun e => (W.target.edge e).1) fun e => (W'.source.edge e).1 where
  left_injective := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.mk_eq_of_mk_inl_eq (W.pushoutClass_sameEdge W') h
  right_injective := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quot.mk_eq_of_mk_inr_eq (W.pushoutClass_sameEdge W') W.targetEdge_injective
      W'.sourceEdge_injective h
  source_injective := W.targetEdge_injective
  target_injective := W'.sourceEdge_injective
  exists_or v := by
    obtain ⟨⟨p | p, w⟩, rfl⟩ := Quot.exists_rep v
    · exact .inl ⟨Quot.mk _ ⟨p, w⟩, rfl⟩
    · exact .inr ⟨Quot.mk _ ⟨p, w⟩, rfl⟩
  eq_iff a b := by
    constructor
    · obtain ⟨x, rfl⟩ := Quot.exists_rep a
      obtain ⟨y, rfl⟩ := Quot.exists_rep b
      exact Quot.exists_of_mk_inl_eq_mk_inr (W.pushoutClass_sameEdge W') W'.sourceEdge_injective
    · rintro ⟨e, rfl, rfl⟩
      obtain ⟨d, rfl⟩ := N₂.edge_surjective e
      have h₁ : (W.seam W').cells.edgeOf (inl _ _ ((W.seam W').left d)) =
          (W.seam W').cells.edgeOf ((W.seam W').glue (inl _ _ ((W.seam W').left d))) :=
        Quot.sound ⟨_, (W.seam W').isInterior_inl.2 (.inr ⟨d, rfl⟩), rfl, rfl⟩
      rw [(W.seam W').glue_left] at h₁
      have h₂ : (W'.source.edge (N₂.edge d)).1 =
          W'.manifold.toCellGluing.edgeOf ((W.seam W').right d) := by
        rw [← N₂.edge_flip_eq]
        exact congrArg Subtype.val (W'.source.edge_apply (N₂.flip d))
      have h₃ : (W.target.edge (N₂.edge d)).1 =
          W.manifold.toCellGluing.edgeOf ((W.seam W').left d) :=
        congrArg Subtype.val (W.target.edge_apply d)
      rw [h₂, h₃]
      exact h₁

/-- The vertices of the common surface lie on the boundary of both parts. -/
theorem isBoundaryVertex_target (v : V₂) :
    W.manifold.toCellGluing.IsBoundaryVertex (W.target.vertex v) := by
  obtain ⟨d, rfl⟩ := N₂.vert_surjective v
  exact ⟨_, (W.side (.inr d)).2, (W.target.vertex_apply d).symm⟩

/-- The vertices of the common surface lie on the boundary of both parts. -/
theorem isBoundaryVertex_source (v : V₂) :
    W'.manifold.toCellGluing.IsBoundaryVertex (W'.source.vertex v) := by
  obtain ⟨d, rfl⟩ := N₂.vert_surjective v
  exact ⟨_, (W'.side (.inl d)).2, (W'.source.vertex_apply d).symm⟩

open Classical in
/-- The vertex number as a sum over the vertices. -/
theorem _root_.TuraevViro.CombinatorialThreeManifold.twiceVertexNumber_eq_sum
    (M : CombinatorialThreeManifold) [Fintype M.toCellGluing.MVertex] :
    M.twiceVertexNumber = ∑ v, if M.toCellGluing.IsBoundaryVertex v then 1 else 2 := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm, add_comm, CombinatorialThreeManifold.twiceVertexNumber, Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Set.toFinset_ofPred]

/-- A manifold has finitely many vertices. -/
theorem _root_.TuraevViro.CombinatorialThreeManifold.finite_mVertex
    (M : CombinatorialThreeManifold) : Finite M.toCellGluing.MVertex :=
  have := fun p => Finite.of_surjective _ (M.sphere p).vert_surjective
  Finite.of_surjective _ Quot.exists_rep

/-- **The vertex number of a composite.** -/
theorem twiceVertexNumber_trans : (W.trans W').manifold.twiceVertexNumber =
    W.manifold.twiceVertexNumber + W'.manifold.twiceVertexNumber := by
  classical
  have := @Fintype.ofFinite _ W.manifold.finite_mVertex
  have := @Fintype.ofFinite _ W'.manifold.finite_mVertex
  have hf : Fintype (W.seam W').cells.MVertex :=
    @Fintype.ofFinite _ (W.trans W').manifold.finite_mVertex
  have : Fintype V₂ := @Fintype.ofFinite _ (Finite.of_surjective _ N₂.vert_surjective)
  have h₁ : (W.trans W').manifold.twiceVertexNumber = ∑ v : (W.seam W').cells.MVertex,
      if (W.seam W').cells.IsBoundaryVertex v then 1 else 2 :=
    @CombinatorialThreeManifold.twiceVertexNumber_eq_sum (W.trans W').manifold hf
  rw [h₁, W.manifold.twiceVertexNumber_eq_sum, W'.manifold.twiceVertexNumber_eq_sum]
  refine (W.isGluedAlong_vertex W').sum_eq (fun a ha => ?_) (fun b hb => ?_) fun v => ?_
  · exact if_congr (W.isBoundaryVertex_vertexInl W' ha) rfl rfl
  · exact if_congr (W.isBoundaryVertex_vertexInr W' hb) rfl rfl
  · rw [if_neg (W.not_isBoundaryVertex W' v), if_pos (W.isBoundaryVertex_target v),
      if_pos (W'.isBoundaryVertex_source v)]

/-- A free side of the first manifold along an edge of the common surface belongs to the surface. -/
theorem mem_left_of_edgeOf_eq {d : Σ p, W.manifold.Dart p}
    (hd : ¬ W.manifold.toCellGluing.IsInterior d) {e : E₂}
    (he : (W.target.edge e).1 = W.manifold.toCellGluing.edgeOf d) :
    d ∈ Set.range (W.seam W').left := by
  obtain ⟨x | x, hx⟩ := W.side.surjective ⟨d, hd⟩
  · have h₁ : W.source.edge (N₁.edge x) = W.target.edge e :=
      (W.source.edge_apply x).trans (Subtype.ext
        ((congrArg (fun x : W.manifold.FreeDart => W.manifold.toCellGluing.edgeOf x.1) hx).trans
          he.symm))
    exact absurd (W.bijective_edge.1 (a₁ := .inl _) (a₂ := .inr _) h₁) Sum.inl_ne_inr
  · exact ⟨x, congrArg Subtype.val hx⟩

/-- A free side of the second manifold along an edge of the common surface is one of the surface. -/
theorem mem_right_of_edgeOf_eq {d : Σ p, W'.manifold.Dart p}
    (hd : ¬ W'.manifold.toCellGluing.IsInterior d) {e : E₂}
    (he : (W'.source.edge e).1 = W'.manifold.toCellGluing.edgeOf d) :
    d ∈ Set.range (W.seam W').right := by
  obtain ⟨x | x, hx⟩ := W'.side.surjective ⟨d, hd⟩
  · exact ⟨N₂.flip x, (congrArg (fun x => (W'.side (.inl x)).1) (N₂.flip_flip x)).trans
      (congrArg Subtype.val hx)⟩
  · have h₁ : W'.target.edge (N₃.edge x) = W'.source.edge e :=
      (W'.target.edge_apply x).trans (Subtype.ext
        ((congrArg (fun x : W'.manifold.FreeDart => W'.manifold.toCellGluing.edgeOf x.1) hx).trans
          he.symm))
    exact absurd (W'.bijective_edge.1 (a₁ := .inr _) (a₂ := .inl _) h₁) Sum.inr_ne_inl

/-- The edges of the common surface are interior edges of the composite. -/
theorem not_isBoundaryEdge (e : E₂) :
    ¬ (W.seam W').cells.IsBoundaryEdge ((W.seam W').edgeInl (W.target.edge e).1) := by
  have h := W.isGluedAlong_edge W'
  rintro ⟨x, hx, hv⟩
  obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
  · rw [(W.seam W').isInterior_inl, not_or] at hx
    have hv' : (W.seam W').edgeInl (W.manifold.toCellGluing.edgeOf d) = _ := hv
    exact hx.2 (W.mem_left_of_edgeOf_eq W' hx.1 (h.left_injective hv').symm)
  · rw [(W.seam W').isInterior_inr, not_or] at hx
    refine hx.2 (W.mem_right_of_edgeOf_eq W' hx.1 (e := e) (h.right_injective ?_))
    exact (h.apply_eq e).symm.trans hv.symm

/-- The other edges of the first manifold lie on the boundary as they did. -/
theorem isBoundaryEdge_edgeInl {a : W.manifold.toCellGluing.MEdge}
    (ha : a ∉ Set.range fun e => (W.target.edge e).1) :
    (W.seam W').cells.IsBoundaryEdge ((W.seam W').edgeInl a) ↔
      W.manifold.toCellGluing.IsBoundaryEdge a := by
  have h := W.isGluedAlong_edge W'
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
    · exact ⟨d, fun h => hx ((W.seam W').isInterior_inl.2 (.inl h)), h.left_injective hv⟩
    · have hv' : (W.seam W').edgeInr (W'.manifold.toCellGluing.edgeOf d) = _ := hv
      obtain ⟨v, hv, -⟩ := (h.eq_iff _ _).1 hv'.symm
      exact absurd ⟨v, hv⟩ ha
  · rintro ⟨d, hd, rfl⟩
    refine ⟨inl _ _ d, fun h => ?_, rfl⟩
    obtain h | ⟨e, rfl⟩ := (W.seam W').isInterior_inl.1 h
    · exact hd h
    · exact ha ⟨N₂.edge e, congrArg Subtype.val (W.target.edge_apply e)⟩

/-- The other edges of the second manifold lie on the boundary as they did. -/
theorem isBoundaryEdge_edgeInr {b : W'.manifold.toCellGluing.MEdge}
    (hb : b ∉ Set.range fun e => (W'.source.edge e).1) :
    (W.seam W').cells.IsBoundaryEdge ((W.seam W').edgeInr b) ↔
      W'.manifold.toCellGluing.IsBoundaryEdge b := by
  have h := W.isGluedAlong_edge W'
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_dart x
    · have hv' : (W.seam W').edgeInl (W.manifold.toCellGluing.edgeOf d) = _ := hv
      obtain ⟨v, -, hv⟩ := (h.eq_iff _ _).1 hv'
      exact absurd ⟨v, hv⟩ hb
    · exact ⟨d, fun h => hx ((W.seam W').isInterior_inr.2 (.inl h)), h.right_injective hv⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨inr _ _ d, fun h => ?_, rfl⟩
    obtain h | ⟨e, rfl⟩ := (W.seam W').isInterior_inr.1 h
    · exact hd h
    · exact hb ⟨N₂.edge (N₂.flip e), congrArg Subtype.val (W'.source.edge_apply _)⟩

open CategoryTheory MonoidalCategory TensorCat

/-- **The weights of the edges of a composite.** -/
theorem finprod_edgeWeight_trans (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] {r : SimpleClass C → k}
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (l : (W.seam W').cells.MEdge → SimpleClass C) :
    ∏ᶠ e, (W.trans W').manifold.edgeWeight k r l e =
      (∏ᶠ e, W.manifold.edgeWeight k r (l ∘ (W.seam W').edgeInl) e) *
        ∏ᶠ e, W'.manifold.edgeWeight k r (l ∘ (W.seam W').edgeInr) e := by
  classical
  have := Fintype.ofFinite W.manifold.toCellGluing.MEdge
  have := Fintype.ofFinite W'.manifold.toCellGluing.MEdge
  have hf : Fintype (W.seam W').cells.MEdge :=
    Fintype.ofFinite (W.trans W').manifold.toCellGluing.MEdge
  have : Fintype E₂ := @Fintype.ofFinite _ (Finite.of_surjective _ N₂.edge_surjective)
  have h₁ : ∏ᶠ e, (W.trans W').manifold.edgeWeight k r l e =
      ∏ e : (W.seam W').cells.MEdge, (W.trans W').manifold.edgeWeight k r l e :=
    finprod_eq_prod_of_fintype (α := (W.seam W').cells.MEdge) _
  rw [h₁, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine (W.isGluedAlong_edge W').prod_eq (fun a ha => ?_) (fun b hb => ?_) fun e => ?_
  · exact if_congr (W.isBoundaryEdge_edgeInl W' ha) rfl rfl
  · exact if_congr (W.isBoundaryEdge_edgeInr W' hb) rfl rfl
  · refine (if_neg (W.not_isBoundaryEdge W' e)).trans ?_
    rw [← hr, CombinatorialThreeManifold.edgeWeight, CombinatorialThreeManifold.edgeWeight,
      if_pos (W.target.edge e).2, if_pos (W'.source.edge e).2, sq]
    refine congrArg (r (l _) * r ·) ?_
    exact congrArg l ((W.isGluedAlong_edge W').apply_eq e)

end TuraevViro.CombinatorialCobordism
