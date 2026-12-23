/-
The edges of a product.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Choices

/-!
# The edges of a product

The edges of the product of a surface with an interval are those of its two ends and the vertical
edges, which are interior.

## Main definitions

* `TuraevViro.verticalEdge`: the edge over a vertex.

## Main results

* `TuraevViro.bijective_productEdge`: the edges of a product.
* `TuraevViro.twiceVertexNumber_product`: its vertex number.
-/

open Function

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F)

/-- The edge of a product over a vertex of the surface. -/
noncomputable def verticalEdge (v : V) : (CombinatorialCobordism.product N).manifold.toCellGluing.MEdge :=
  (productEdgeEquiv N).symm (.inr v)

theorem productEdgeEquiv_source (e : E) :
    productEdgeEquiv N ((CombinatorialCobordism.product N).source.edge e).1 = .inl (e, false) := by
  obtain ⟨d, rfl⟩ := N.edge_surjective e
  refine (congrArg (fun e => productEdgeEquiv N e.1)
    ((CombinatorialCobordism.product N).source.edge_apply d)).trans ?_
  exact congrArg (fun e => Sum.inl (e, false)) (N.edge_flip_eq d)

theorem productEdgeEquiv_target (e : E) :
    productEdgeEquiv N ((CombinatorialCobordism.product N).target.edge e).1 = .inl (e, true) := by
  obtain ⟨d, rfl⟩ := N.edge_surjective e
  exact congrArg (fun e => productEdgeEquiv N e.1)
    ((CombinatorialCobordism.product N).target.edge_apply d)

/-- The edges of a product are those of its two ends and the vertical ones. -/
theorem bijective_productEdge :
    Bijective (Sum.elim (fun e => ((CombinatorialCobordism.product N).source.edge e).1)
      (Sum.elim (verticalEdge N) fun e => ((CombinatorialCobordism.product N).target.edge e).1)) := by
  let g : E ⊕ V ⊕ E → E × Bool ⊕ V :=
    Sum.elim (fun e => .inl (e, false)) (Sum.elim .inr fun e => .inl (e, true))
  have hg : Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (e | e | e) (e' | e' | e') h <;> simp_all [g]
    · rintro (⟨e, _ | _⟩ | v)
      exacts [⟨.inl e, rfl⟩, ⟨.inr (.inr e), rfl⟩, ⟨.inr (.inl v), rfl⟩]
  refine ((productEdgeEquiv N).bijective.of_comp_iff' _).1 ?_
  convert hg using 1
  funext x
  obtain e | v | e := x
  · exact productEdgeEquiv_source N e
  · exact (productEdgeEquiv N).apply_symm_apply _
  · exact productEdgeEquiv_target N e

/-- The vertical edges are interior. -/
theorem not_isBoundaryEdge_verticalEdge (v : V) :
    ¬ (CombinatorialCobordism.product N).manifold.toCellGluing.IsBoundaryEdge (verticalEdge N v) := by
  rintro ⟨d, hd, h⟩
  replace h := (Equiv.eq_symm_apply _).1 h
  obtain ⟨k, x, rfl⟩ := exists_productDart N d
  obtain rfl | rfl := (productGlue_eq_iff N _).1 (not_not.1 hd)
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr h

/-- The vertices of a product are those of its two ends. -/
theorem twiceVertexNumber_product :
    (CombinatorialCobordism.product N).manifold.twiceVertexNumber = 2 * Nat.card V := by
  have h : {v | (productCells N).IsBoundaryVertex v} = Set.univ :=
    Set.eq_univ_of_forall (isBoundaryVertex_productCells N)
  have h' : {v | ¬ (productCells N).IsBoundaryVertex v} = ∅ :=
    Set.eq_empty_of_forall_notMem fun v hv => hv (isBoundaryVertex_productCells N v)
  change 2 * Set.ncard {v | ¬ (productCells N).IsBoundaryVertex v} +
    Set.ncard {v | (productCells N).IsBoundaryVertex v} = _
  rw [h, h', Set.ncard_empty, Set.ncard_univ, Nat.card_congr (productVertexEquiv N), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

end TuraevViro
