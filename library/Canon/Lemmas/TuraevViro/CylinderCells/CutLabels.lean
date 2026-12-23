/-
Labels and weights of the edges when an edge is drawn on an end of a combinatorial cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.CutEdges
import Canon.TuraevViro.StateSumInvariant

/-!
# Labels and weights of the edges after the cut

When an edge is drawn on one of the two surfaces of a combinatorial cobordism, the edges of the
surfaces are the old ones and the new one, which has the weight of an edge of the boundary.

## Main results

* `TuraevViro.CombinatorialThreeManifold.finprod_edgeWeight_cutFace`: the weight of a labelling.
* `TuraevViro.CombinatorialCobordism.cutSource_source_edge`, `cutTarget_target_edge`: the edges of
  the surface with the new edge.
-/

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat

/-- The weight of a labelling after the cut. -/
theorem CombinatorialThreeManifold.finprod_edgeWeight_cutFace (M : CombinatorialThreeManifold)
    (p : M.Cell) {x y : M.Dart p} (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩)
    (hf : (M.sphere p).face x = (M.sphere p).face y)
    (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y) (k : Type*) [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
    (r : SimpleClass C → k) (l : (M.cutFace p hx hf hv).toCellGluing.MEdge → SimpleClass C) :
    ∏ᶠ e, (M.cutFace p hx hf hv).edgeWeight k r l e = r (l (M.cutMEdge p hx hf hv none)) *
      ∏ᶠ e, M.edgeWeight k r (fun e => l (M.cutMEdge p hx hf hv (some e))) e := by
  classical
  have := Fintype.ofFinite M.toCellGluing.MEdge
  have : Fintype (M.cutGluing p hx hf hv).MEdge := Fintype.ofEquiv _ (M.cutMEdge p hx hf hv)
  refine (finprod_comp_equiv (M.cutMEdge p hx hf hv)).symm.trans ?_
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_option]
  refine congrArg₂ _ (if_pos (M.isBoundaryEdge_cutMEdge_none p hx hf hv))
    (Finset.prod_congr rfl fun e _ => ?_)
  exact if_congr (M.isBoundaryEdge_cutMEdge_some p hx hf hv e) rfl rfl

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} (W : CombinatorialCobordism N₁ N₂)

section Source

variable {ι : D₁ → D'} {d : D'} (h : N'.IsEdgeErasure N₁ ι d)

/-- The old edges of the first surface with a new edge. -/
theorem cutSource_source_edge (e : E₁) : ((W.cutSource h).source.edge (h.edgeMap e)).1 =
    W.manifold.cutMEdge (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
      (W.source.face_cutLeft h.mirror)
      (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source)
      (some (W.source.edge e).1) := by
  obtain ⟨a, rfl⟩ := N₁.edge_surjective e
  refine (congrArg (fun e => ((W.cutSource h).source.edge e).1) (h.edgeMap_edge a)).trans ?_
  refine (congrArg Subtype.val ((W.cutSource h).source.edge_apply (ι a))).trans ?_
  refine (congrArg (W.cutSource h).manifold.toCellGluing.edgeOf
    (W.cutSource_source_side h (Sum.inl a))).trans ?_
  refine (W.manifold.cutMEdge_some _ _ _ _ _).symm.trans ?_
  exact congrArg (fun e => W.manifold.cutMEdge _ _ _ _ (some e))
    (congrArg Subtype.val (W.source.edge_apply a)).symm

/-- The new edge of the first surface. -/
theorem cutSource_source_edge_new : ((W.cutSource h).source.edge (N'.edge d)).1 =
    W.manifold.cutMEdge (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
      (W.source.face_cutLeft h.mirror)
      (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source) none :=
  (congrArg Subtype.val ((W.cutSource h).source.edge_apply d)).trans <|
    (congrArg (W.cutSource h).manifold.toCellGluing.edgeOf
      (W.cutSource_source_side h (Sum.inr false))).trans
        (W.manifold.cutMEdge_none _ _ _ _ false).symm

/-- The edges of the second surface when the first one has a new edge. -/
theorem cutSource_target_edge (e : E₂) : ((W.cutSource h).target.edge e).1 =
    W.manifold.cutMEdge (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
      (W.source.face_cutLeft h.mirror)
      (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source)
      (some (W.target.edge e).1) := by
  obtain ⟨a, rfl⟩ := N₂.edge_surjective e
  refine (congrArg Subtype.val ((W.cutSource h).target.edge_apply a)).trans ?_
  refine (congrArg (W.cutSource h).manifold.toCellGluing.edgeOf
    (W.cutSource_target_side h a)).trans ?_
  refine (W.manifold.cutMEdge_some _ _ _ _ _).symm.trans ?_
  exact congrArg (fun e => W.manifold.cutMEdge _ _ _ _ (some e))
    (congrArg Subtype.val (W.target.edge_apply a)).symm

end Source

section Target

variable {ι : D₂ → D'} {d : D'} (h : N'.IsEdgeErasure N₂ ι d)

/-- The old edges of the second surface with a new edge. -/
theorem cutTarget_target_edge (e : E₂) : ((W.cutTarget h).target.edge (h.edgeMap e)).1 =
    W.manifold.cutMEdge (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
      (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target)
      (some (W.target.edge e).1) := by
  obtain ⟨a, rfl⟩ := N₂.edge_surjective e
  refine (congrArg (fun e => ((W.cutTarget h).target.edge e).1) (h.edgeMap_edge a)).trans ?_
  refine (congrArg Subtype.val ((W.cutTarget h).target.edge_apply (ι a))).trans ?_
  refine (congrArg (W.cutTarget h).manifold.toCellGluing.edgeOf
    (W.cutTarget_target_side h (Sum.inl a))).trans ?_
  refine (W.manifold.cutMEdge_some _ _ _ _ _).symm.trans ?_
  exact congrArg (fun e => W.manifold.cutMEdge _ _ _ _ (some e))
    (congrArg Subtype.val (W.target.edge_apply a)).symm

/-- The new edge of the second surface. -/
theorem cutTarget_target_edge_new : ((W.cutTarget h).target.edge (N'.edge d)).1 =
    W.manifold.cutMEdge (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
      (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target) none :=
  (congrArg Subtype.val ((W.cutTarget h).target.edge_apply d)).trans <|
    (congrArg (W.cutTarget h).manifold.toCellGluing.edgeOf
      (W.cutTarget_target_side h (Sum.inr false))).trans
        (W.manifold.cutMEdge_none _ _ _ _ false).symm

/-- The edges of the first surface when the second one has a new edge. -/
theorem cutTarget_source_edge (e : E₁) : ((W.cutTarget h).source.edge e).1 =
    W.manifold.cutMEdge (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
      (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target)
      (some (W.source.edge e).1) := by
  obtain ⟨a, rfl⟩ := N₁.edge_surjective e
  refine (congrArg Subtype.val ((W.cutTarget h).source.edge_apply a)).trans ?_
  refine (congrArg (W.cutTarget h).manifold.toCellGluing.edgeOf
    (W.cutTarget_source_side h a)).trans ?_
  refine (W.manifold.cutMEdge_some _ _ _ _ _).symm.trans ?_
  exact congrArg (fun e => W.manifold.cutMEdge _ _ _ _ (some e))
    (congrArg Subtype.val (W.source.edge_apply a)).symm

end Target

end CombinatorialCobordism

end TuraevViro
