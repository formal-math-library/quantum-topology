/-
The vertices and edges of two cobordisms glued along their common surface.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.BoundaryVertices
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.Pushout
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.SeamLabels

/-!
# What is identified when two cobordisms are glued

## Main results

* `TuraevViro.CombinatorialCobordism.vertexInl_eq_vertexInr_iff`: vertices of the two manifolds are
  identified only on the common surface.
* `TuraevViro.CombinatorialCobordism.directionInl_eq_directionInr_iff`: the same for oriented edges.
-/

open Function

namespace TuraevViro.CombinatorialCobordism

open CellGluing.Seam

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃)

/-- The common surface of two cobordisms: the dart `d` of the surface lies on the free side `d` of
the first manifold, and the other dart of the same edge on the side of the second that is glued to
it. -/
def seam : CellGluing.Seam W.manifold.toCellGluing W'.manifold.toCellGluing D₂ where
  next := N₂.rot⁻¹ * N₂.flip
  left d := (W.side (.inr d)).1
  right d := (W'.side (.inl (N₂.flip d))).1
  left_injective := Subtype.val_injective.comp (W.side.injective.comp Sum.inr_injective)
  right_injective := Subtype.val_injective.comp (W'.side.injective.comp
    (Sum.inl_injective.comp N₂.flip.injective))
  free_left d := not_not.1 (W.side (.inr d)).2
  free_right d := not_not.1 (W'.side (.inl (N₂.flip d))).2
  step_left d := (W.step_inr d).symm
  step_right d := by
    refine (W'.step_inl _).symm.trans (congrArg (fun x => (W'.side (.inl x)).1) ?_)
    change N₂.rot (N₂.flip (N₂.flip (N₂.rot⁻¹ (N₂.flip d)))) = N₂.flip d
    rw [N₂.flip_flip]
    exact N₂.rot.apply_symm_apply _

/-- The oriented edge of the first manifold along which a dart of the common surface runs. -/
def directionLeft (d : D₂) : W.manifold.toCellGluing.OrientedEdge :=
  Quot.mk _ (W.side (.inr d)).1

/-- The oriented edge of the second manifold along which a dart of the common surface runs. -/
def directionRight (d : D₂) : W'.manifold.toCellGluing.OrientedEdge :=
  Quot.mk _ (W'.side (.inl d)).1

theorem directionLeft_injective : Injective W.directionLeft := fun _ _ h =>
  Sum.inr_injective (W.side.injective (W.manifold.freeDart_eq_of_eqvGen (Quot.eqvGen_exact h)))

theorem directionRight_injective : Injective W'.directionRight := fun _ _ h =>
  Sum.inl_injective (W'.side.injective (W'.manifold.freeDart_eq_of_eqvGen (Quot.eqvGen_exact h)))

theorem directionLeft_flip (d : D₂) : W.directionLeft (N₂.flip d) =
    Quot.mk _ (W.manifold.toCellGluing.flip (W.side (.inr d)).1) :=
  Quot.eqvGen_sound (W.flip_class (.inr d))

theorem directionRight_flip (d : D₂) : W'.directionRight (N₂.flip d) =
    Quot.mk _ (W'.manifold.toCellGluing.flip (W'.side (.inl d)).1) :=
  Quot.eqvGen_sound (W'.flip_class (.inl d))

theorem pushoutClass_sameDirection (z z' : Σ p, (W.seam W').cells.Dart p)
    (h : (W.seam W').cells.SameDirection z z') :
    Quot.pushoutClass W.directionLeft W'.directionRight z =
      Quot.pushoutClass W.directionLeft W'.directionRight z' := by
  obtain ⟨hz, rfl⟩ := h
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart z
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inl.1 hz
    · have h₁ : (W.seam W').cells.flip ((W.seam W').glue (inl _ _ a)) =
          inl _ _ (W.manifold.toCellGluing.flip (W.manifold.glue a)) :=
        congrArg (W.seam W').cells.flip ((W.seam W').glue_inl ((W.seam W').notMem_left ha))
      refine Eq.trans ?_ (congrArg (Quot.pushoutClass _ _) h₁).symm
      exact congrArg Sum.inl (Quot.sound ⟨ha, rfl⟩)
    · have h₁ : (W.seam W').cells.flip ((W.seam W').glue (inl _ _ ((W.seam W').left d))) =
          inr _ _ (W'.manifold.toCellGluing.flip ((W.seam W').right d)) :=
        congrArg (W.seam W').cells.flip ((W.seam W').glue_left d)
      refine Eq.trans ?_ (congrArg (Quot.pushoutClass _ _) h₁).symm
      refine (Quot.pushoutClass_inr_of_eq W.directionLeft W'.directionRight
        W'.directionRight_injective (y := W'.manifold.toCellGluing.flip ((W.seam W').right d))
        (τ := d) ?_).symm
      have := W'.directionRight_flip (N₂.flip d)
      rwa [N₂.flip_flip] at this
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inr.1 hz
    · have h₁ : (W.seam W').cells.flip ((W.seam W').glue (inr _ _ a)) =
          inr _ _ (W'.manifold.toCellGluing.flip (W'.manifold.glue a)) :=
        congrArg (W.seam W').cells.flip ((W.seam W').glue_inr ((W.seam W').notMem_right ha))
      refine Eq.trans ?_ (congrArg (Quot.pushoutClass _ _) h₁).symm
      exact Quot.pushoutClass_inr_congr _ _ (Quot.sound ⟨ha, rfl⟩)
    · have h₁ : (W.seam W').cells.flip ((W.seam W').glue (inr _ _ ((W.seam W').right d))) =
          inl _ _ (W.manifold.toCellGluing.flip ((W.seam W').left d)) :=
        congrArg (W.seam W').cells.flip ((W.seam W').glue_right d)
      refine Eq.trans ?_ (congrArg (Quot.pushoutClass _ _) h₁).symm
      refine (Quot.pushoutClass_inr_of_eq _ _ W'.directionRight_injective
        (τ := N₂.flip d) rfl).trans ?_
      exact congrArg Sum.inl (W.directionLeft_flip d)

theorem sourceVertex_injective : Injective W.source.vertex :=
  W.injective_vertex.comp Sum.inl_injective

theorem targetVertex_injective : Injective W.target.vertex :=
  W.injective_vertex.comp Sum.inr_injective

theorem sourceEdge_injective : Injective fun e => (W.source.edge e).1 :=
  Subtype.val_injective.comp (W.bijective_edge.1.comp Sum.inl_injective)

theorem targetEdge_injective : Injective fun e => (W.target.edge e).1 :=
  Subtype.val_injective.comp (W.bijective_edge.1.comp Sum.inr_injective)

theorem pushoutClass_sameVertex (z z' : Σ p, (W.seam W').cells.Vertex p)
    (h : (W.seam W').cells.SameVertex z z') :
    Quot.pushoutClass W.target.vertex W'.source.vertex z =
      Quot.pushoutClass W.target.vertex W'.source.vertex z' := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  let vt : (Σ p, (W.seam W').cells.Dart p) → Σ p, (W.seam W').cells.Vertex p :=
    fun x => ⟨x.1, ((W.seam W').cells.sphere x.1).vert x.2⟩
  change _ = Quot.pushoutClass _ _ (vt ((W.seam W').cells.flip ((W.seam W').glue x)))
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart x
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inl.1 hx
    · rw [(W.seam W').glue_inl ((W.seam W').notMem_left ha)]
      exact congrArg Sum.inl (Quot.sound ⟨a, ha, rfl, rfl⟩)
    · rw [(W.seam W').glue_left]
      refine Eq.trans ?_ (Quot.pushoutClass_inr_of_eq W.target.vertex W'.source.vertex
        W'.sourceVertex_injective (y := W'.manifold.toCellGluing.vert
          (W'.manifold.toCellGluing.flip ((W.seam W').right d))) (τ := N₂.vert d) ?_).symm
      · exact congrArg Sum.inl (W.target.vertex_apply d).symm
      · refine (W'.source.vertex_apply d).trans ?_
        have := W'.source.vertexOf_flip (N₂.flip d)
        exact (this.trans (congrArg
          (fun x => W'.manifold.toCellGluing.vertexOf (W'.source.side x).1) (N₂.flip_flip d))).symm
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inr.1 hx
    · rw [(W.seam W').glue_inr ((W.seam W').notMem_right ha)]
      exact Quot.pushoutClass_inr_congr _ _ (y := W'.manifold.toCellGluing.vert a)
        (y' := W'.manifold.toCellGluing.vert (W'.manifold.toCellGluing.flip (W'.manifold.glue a)))
        (Quot.sound ⟨a, ha, rfl, rfl⟩)
    · rw [(W.seam W').glue_right]
      refine (Quot.pushoutClass_inr_of_eq W.target.vertex W'.source.vertex
        W'.sourceVertex_injective (y := W'.manifold.toCellGluing.vert ((W.seam W').right d))
        (τ := N₂.vert (N₂.flip d)) (W'.source.vertex_apply _)).trans ?_
      exact congrArg Sum.inl ((W.target.vertex_apply _).trans (W.target.vertexOf_flip d).symm)

theorem pushoutClass_sameEdge (z z' : Σ p, (W.seam W').cells.Edge p)
    (h : (W.seam W').cells.SameEdge z z') :
    Quot.pushoutClass (fun e => (W.target.edge e).1) (fun e => (W'.source.edge e).1) z =
      Quot.pushoutClass (fun e => (W.target.edge e).1) (fun e => (W'.source.edge e).1) z' := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  let ed : (Σ p, (W.seam W').cells.Dart p) → Σ p, (W.seam W').cells.Edge p :=
    fun x => ⟨x.1, ((W.seam W').cells.sphere x.1).edge x.2⟩
  change _ = Quot.pushoutClass _ _ (ed ((W.seam W').glue x))
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_dart x
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inl.1 hx
    · rw [(W.seam W').glue_inl ((W.seam W').notMem_left ha)]
      exact congrArg Sum.inl (Quot.sound ⟨a, ha, rfl, rfl⟩)
    · rw [(W.seam W').glue_left]
      refine Eq.trans ?_ (Quot.pushoutClass_inr_of_eq (fun e => (W.target.edge e).1)
        (fun e => (W'.source.edge e).1) W'.sourceEdge_injective
        (y := ⟨((W.seam W').right d).1, (W'.manifold.sphere _).edge ((W.seam W').right d).2⟩)
        (τ := N₂.edge d) ?_).symm
      · exact congrArg Sum.inl (congrArg Subtype.val (W.target.edge_apply d)).symm
      · rw [← N₂.edge_flip_eq]
        exact congrArg Subtype.val (W'.source.edge_apply (N₂.flip d))
  · obtain ha | ⟨d, rfl⟩ := (W.seam W').isInterior_inr.1 hx
    · rw [(W.seam W').glue_inr ((W.seam W').notMem_right ha)]
      exact Quot.pushoutClass_inr_congr _ _ (y := ⟨a.1, (W'.manifold.sphere _).edge a.2⟩)
        (y' := ⟨(W'.manifold.glue a).1, (W'.manifold.sphere _).edge (W'.manifold.glue a).2⟩)
        (Quot.sound ⟨a, ha, rfl, rfl⟩)
    · rw [(W.seam W').glue_right]
      refine (Quot.pushoutClass_inr_of_eq (fun e => (W.target.edge e).1)
        (fun e => (W'.source.edge e).1) W'.sourceEdge_injective
        (y := ⟨((W.seam W').right d).1, (W'.manifold.sphere _).edge ((W.seam W').right d).2⟩)
        (τ := N₂.edge (N₂.flip d)) (congrArg Subtype.val (W'.source.edge_apply _))).trans ?_
      rw [N₂.edge_flip_eq]
      exact congrArg Sum.inl (congrArg Subtype.val (W.target.edge_apply d))

theorem vertexInl_injective : Injective (W.seam W').vertexInl := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quot.mk_eq_of_mk_inl_eq (W.pushoutClass_sameVertex W') h

theorem vertexInr_injective : Injective (W.seam W').vertexInr := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quot.mk_eq_of_mk_inr_eq (W.pushoutClass_sameVertex W') W.targetVertex_injective
    W'.sourceVertex_injective h

theorem vertexInl_eq_vertexInr_iff {a : W.manifold.toCellGluing.MVertex}
    {b : W'.manifold.toCellGluing.MVertex} :
    (W.seam W').vertexInl a = (W.seam W').vertexInr b ↔
      ∃ v, W.target.vertex v = a ∧ W'.source.vertex v = b := by
  constructor
  · obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact Quot.exists_of_mk_inl_eq_mk_inr (W.pushoutClass_sameVertex W') W'.sourceVertex_injective
  · rintro ⟨v, rfl, rfl⟩
    obtain ⟨d, rfl⟩ := N₂.vert_surjective v
    have h₁ : (W.seam W').cells.vertexOf (inl _ _ ((W.seam W').left d)) =
        (W.seam W').cells.vertexOf ((W.seam W').cells.flip
          ((W.seam W').glue (inl _ _ ((W.seam W').left d)))) :=
      Quot.sound ⟨_, (W.seam W').isInterior_inl.2 (.inr ⟨d, rfl⟩), rfl, rfl⟩
    rw [(W.seam W').glue_left] at h₁
    have h₂ : W'.source.vertex (N₂.vert d) = W'.manifold.toCellGluing.vertexOf
        (W'.manifold.toCellGluing.flip (W'.source.side (N₂.flip d)).1) :=
      (W'.source.vertex_apply d).trans ((congrArg (fun x => W'.manifold.toCellGluing.vertexOf
        (W'.source.side x).1) (N₂.flip_flip d).symm).trans (W'.source.vertexOf_flip _).symm)
    rw [W.target.vertex_apply, h₂]
    exact h₁

theorem directionInl_injective : Injective (W.seam W').directionInl := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quot.mk_eq_of_mk_inl_eq (W.pushoutClass_sameDirection W') h

theorem directionInr_injective : Injective (W.seam W').directionInr := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quot.mk_eq_of_mk_inr_eq (W.pushoutClass_sameDirection W') W.directionLeft_injective
    W'.directionRight_injective h

theorem directionInl_eq_directionInr_iff {a : W.manifold.toCellGluing.OrientedEdge}
    {b : W'.manifold.toCellGluing.OrientedEdge} :
    (W.seam W').directionInl a = (W.seam W').directionInr b ↔
      ∃ d, W.directionLeft d = a ∧ W'.directionRight d = b := by
  constructor
  · obtain ⟨x, rfl⟩ := Quot.exists_rep a
    obtain ⟨y, rfl⟩ := Quot.exists_rep b
    exact Quot.exists_of_mk_inl_eq_mk_inr (W.pushoutClass_sameDirection W')
      W'.directionRight_injective
  · rintro ⟨d, rfl, rfl⟩
    have h₁ : (Quot.mk _ (inl _ _ ((W.seam W').left d)) : (W.seam W').cells.OrientedEdge) =
        Quot.mk _ ((W.seam W').cells.flip ((W.seam W').glue (inl _ _ ((W.seam W').left d)))) :=
      Quot.sound ⟨(W.seam W').isInterior_inl.2 (.inr ⟨d, rfl⟩), rfl⟩
    rw [(W.seam W').glue_left] at h₁
    have h₂ := W'.directionRight_flip (N₂.flip d)
    rw [N₂.flip_flip] at h₂
    rw [h₂]
    exact h₁

end TuraevViro.CombinatorialCobordism
