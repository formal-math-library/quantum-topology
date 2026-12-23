/-
An edge is drawn on one of the two surfaces of a combinatorial cobordism.
-/
import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.Lemmas.TuraevViro.CylinderCells.CutPiece
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.BoundaryVertices

/-!
# Drawing an edge on an end of a cobordism

When one of the two surfaces of a combinatorial cobordism is drawn with one more edge, the free
2-cell below it is cut. The 3-cells stay the same.

## Main definitions

* `TuraevViro.CombinatorialCobordism.cutTarget`, `cutSource`: the cobordism with the new edge on the
  second or the first surface.
-/

namespace TuraevViro.CombinatorialCobordism

open Equiv CombinatorialMapB Function

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} (M : CombinatorialCobordism N₁ N₂)

/-- Darts of the second surface at one vertex of the manifold are at one vertex. -/
theorem vert_eq_of_target {a b : D₂} (h : M.manifold.toCellGluing.vertexOf (M.target.side a).1 =
    M.manifold.toCellGluing.vertexOf (M.target.side b).1) : N₂.vert a = N₂.vert b := by
  rw [← M.target.vertex_apply, ← M.target.vertex_apply] at h
  exact Sum.inr_injective (M.injective_vertex h)

/-- Darts of the first surface at one vertex of the manifold are at one vertex. -/
theorem vert_eq_of_source {a b : D₁} (h : M.manifold.toCellGluing.vertexOf (M.source.side a).1 =
    M.manifold.toCellGluing.vertexOf (M.source.side b).1) :
    N₁.mirror.vert a = N₁.mirror.vert b := by
  rw [← M.source.vertex_apply, ← M.source.vertex_apply] at h
  exact Sum.inl_injective (M.injective_vertex h)

/-- The two surfaces have no side in common. -/
theorem target_side_ne (a : D₂) (b : D₁) : M.target.side a ≠ M.source.side b := fun h =>
  Sum.inr_ne_inl (M.side.injective h)

/-- The free sides of the cobordism with a new edge on the second surface. -/
noncomputable def cutTargetSide {ι : D₂ → D'} {d : D'} (h : N'.IsEdgeErasure N₂ ι d) :
    D₁ ⊕ D' ≃ (M.target.cutManifold h fun _ _ => M.vert_eq_of_target).FreeDart :=
  ((Equiv.refl D₁).sumCongr h.dartEquiv.symm).trans <|
    (Equiv.sumAssoc D₁ D₂ Bool).symm.trans <| (M.side.sumCongr (Equiv.refl Bool)).trans <|
      M.target.cutFree h _

/-- The sides of the second surface are those of the finer piece of the boundary. -/
theorem cutTargetSide_inr {ι : D₂ → D'} {d : D'} (h : N'.IsEdgeErasure N₂ ι d) (e : D') :
    M.cutTargetSide h (Sum.inr e) =
      (M.target.cut h fun _ _ => M.vert_eq_of_target).side e := by
  obtain ⟨z, rfl⟩ := h.dartEquiv.surjective e
  refine Subtype.ext (Eq.trans ?_ (M.target.cutSide_dartEquiv h _ z).symm)
  rw [cutTargetSide]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
  cases z <;> rfl

/-- The cobordism with a new edge on the second surface. -/
noncomputable def cutTarget {ι : D₂ → D'} {d : D'} (h : N'.IsEdgeErasure N₂ ι d) :
    CombinatorialCobordism N₁ N' where
  manifold := M.target.cutManifold h fun _ _ => M.vert_eq_of_target
  side := M.cutTargetSide h
  step_inl := (M.target.keep h _ M.source M.target_side_ne).step
  step_inr e := by
    rw [cutTargetSide_inr, cutTargetSide_inr]
    exact (M.target.cut h _).step e
  flip_class := by
    rintro (e | e)
    · exact (M.target.keep h _ M.source M.target_side_ne).flip_class e
    · rw [Sum.map_inr, cutTargetSide_inr, cutTargetSide_inr]
      exact (M.target.cut h _).flip_class e

/-- The free sides of the cobordism with a new edge on the first surface. -/
noncomputable def cutSourceSide {ι : D₁ → D'} {d : D'} (h : N'.IsEdgeErasure N₁ ι d) :
    D' ⊕ D₂ ≃ (M.source.cutManifold h.mirror fun _ _ => M.vert_eq_of_source).FreeDart :=
  (h.mirror.dartEquiv.symm.sumCongr (Equiv.refl D₂)).trans <|
    (Equiv.sumAssoc D₁ Bool D₂).trans <|
      ((Equiv.refl D₁).sumCongr (Equiv.sumComm Bool D₂)).trans <|
        (Equiv.sumAssoc D₁ D₂ Bool).symm.trans <| (M.side.sumCongr (Equiv.refl Bool)).trans <|
          M.source.cutFree h.mirror _

/-- The sides of the first surface are those of the finer piece of the boundary. -/
theorem cutSourceSide_inl {ι : D₁ → D'} {d : D'} (h : N'.IsEdgeErasure N₁ ι d) (e : D') :
    M.cutSourceSide h (Sum.inl e) =
      (M.source.cut h.mirror fun _ _ => M.vert_eq_of_source).side e := by
  obtain ⟨z, rfl⟩ := h.mirror.dartEquiv.surjective e
  refine Subtype.ext (Eq.trans ?_ (M.source.cutSide_dartEquiv h.mirror _ z).symm)
  rw [cutSourceSide]
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
  cases z <;> rfl

/-- The cobordism with a new edge on the first surface. -/
noncomputable def cutSource {ι : D₁ → D'} {d : D'} (h : N'.IsEdgeErasure N₁ ι d) :
    CombinatorialCobordism N' N₂ where
  manifold := M.source.cutManifold h.mirror fun _ _ => M.vert_eq_of_source
  side := M.cutSourceSide h
  step_inl e := by
    rw [cutSourceSide_inl, cutSourceSide_inl]
    exact (M.source.cut h.mirror _).step e
  step_inr := (M.source.keep h.mirror _ M.target fun a b => (M.target_side_ne b a).symm).step
  flip_class := by
    rintro (e | e)
    · rw [Sum.map_inl, cutSourceSide_inl, cutSourceSide_inl]
      exact (M.source.cut h.mirror _).flip_class e
    · exact (M.source.keep h.mirror _ M.target fun a b => (M.target_side_ne b a).symm).flip_class e

end TuraevViro.CombinatorialCobordism
