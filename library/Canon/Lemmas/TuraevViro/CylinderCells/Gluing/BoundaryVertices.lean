/-
The vertices on the boundary of a combinatorial cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.BoundaryLink

/-!
# The vertices on the boundary of a cobordism

The vertices of the two surfaces of a combinatorial cobordism are distinct vertices of the manifold.

## Main definitions

* `TuraevViro.BoundaryPiece.vertex`: the vertex of the manifold at which a vertex of a surface lies.

## Main results

* `TuraevViro.CombinatorialCobordism.injective_vertex`: distinct vertices of the two surfaces lie at
  distinct vertices.
-/

open Function Equiv

namespace TuraevViro

namespace BoundaryPiece

variable {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
  {N : CombinatorialMapB D V E F} (P : BoundaryPiece M N)

theorem vertexOf_flip (d : D) : M.toCellGluing.vertexOf (M.toCellGluing.flip (P.side d).1) =
    M.toCellGluing.vertexOf (P.side (N.flip d)).1 :=
  (M.vertexOf_eq_of_eqvGen (P.flip_class d)).symm

theorem vertexOf_rot (d : D) : M.toCellGluing.vertexOf (P.side (N.rot d)).1 =
    M.toCellGluing.vertexOf (P.side d).1 := by
  have h₁ : (P.side d).1 = M.toCellGluing.step (P.side (N.flip (N.rot d))).1 := by
    rw [← P.step]
    refine congrArg (fun x => (P.side x).1) ?_
    change d = N.rot.symm (N.flip (N.flip (N.rot d)))
    rw [N.flip_flip, Equiv.symm_apply_apply]
  have h₂ : M.toCellGluing.vertexOf (M.toCellGluing.step (P.side (N.flip (N.rot d))).1) =
      M.toCellGluing.vertexOf (M.toCellGluing.flip (P.side (N.flip (N.rot d))).1) := by
    rw [← M.toCellGluing.rot_step]
    exact congrArg (Quot.mk _) (M.toCellGluing.vert_rot _).symm
  rw [h₁, h₂, P.vertexOf_flip, N.flip_flip]

/-- The vertex of the manifold at which a vertex of the surface lies. -/
noncomputable def vertex (v : V) : M.toCellGluing.MVertex :=
  M.toCellGluing.vertexOf (P.side (surjInv N.vert_surjective v)).1

theorem vertex_apply (d : D) : P.vertex (N.vert d) = M.toCellGluing.vertexOf (P.side d).1 :=
  CombinatorialMapB.apply_eq_of_sameCycle (g := fun x => M.toCellGluing.vertexOf (P.side x).1)
    P.vertexOf_rot ((N.vert_eq_iff _ _).1 (surjInv_eq N.vert_surjective (N.vert d)))

end BoundaryPiece

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (M : CombinatorialCobordism N₁ N₂)

/-- The rotations of the two surfaces, on the free sides. -/
def boundaryNext : Perm M.manifold.FreeDart :=
  M.side.permCongr (Perm.sumCongr N₁.rot N₂.rot⁻¹)

theorem boundaryNext_side (x : D₁ ⊕ D₂) :
    M.boundaryNext (M.side x) = M.side (Perm.sumCongr N₁.rot N₂.rot⁻¹ x) :=
  congrArg (fun x => M.side (Perm.sumCongr N₁.rot N₂.rot⁻¹ x)) (M.side.symm_apply_apply x)

theorem exists_boundaryNext (d : M.manifold.FreeDart) : ∃ x : M.manifold.FreeDart,
    Relation.EqvGen M.manifold.toCellGluing.SameDirection x.1 (M.manifold.toCellGluing.flip d.1) ∧
      (M.boundaryNext d).1 = M.manifold.toCellGluing.step x.1 := by
  obtain ⟨x, rfl⟩ := M.side.surjective d
  refine ⟨_, M.flip_class x, ?_⟩
  rw [boundaryNext_side]
  obtain d | d := x
  · refine Eq.trans ?_ (M.step_inl _)
    refine congrArg (fun x => (M.side (.inl x)).1) ?_
    change N₁.rot d = N₁.rot (N₁.flip (N₁.flip d))
    rw [N₁.flip_flip]
  · refine Eq.trans ?_ (M.step_inr _)
    refine congrArg (fun x => (M.side (.inr x)).1) ?_
    change N₂.rot.symm d = N₂.rot.symm (N₂.flip (N₂.flip d))
    rw [N₂.flip_flip]

/-- **The vertices of the two surfaces are distinct vertices of the manifold.** -/
theorem injective_vertex :
    Injective (Sum.elim M.source.vertex M.target.vertex : V₁ ⊕ V₂ → _) := by
  have key (x y : D₁ ⊕ D₂) (h : M.manifold.toCellGluing.vertexOf (M.side x).1 =
      M.manifold.toCellGluing.vertexOf (M.side y).1) :
      Sum.map N₁.vert N₂.vert x = Sum.map N₁.vert N₂.vert y := by
    have h' := CombinatorialThreeManifold.sameCycle_of_vertexOf_eq M.exists_boundaryNext h
    have h₂ := CombinatorialMapB.apply_eq_of_sameCycle
      (g := fun d => Sum.map N₁.vert N₂.vert (M.side.symm d)) (fun d => ?_) h'
    · simpa using h₂
    · obtain ⟨x, rfl⟩ := M.side.surjective d
      rw [boundaryNext_side, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      obtain d | d := x
      · exact congrArg Sum.inl ((N₁.vert_eq_iff _ _).2 (Perm.SameCycle.symm ⟨1, rfl⟩))
      · exact congrArg Sum.inr ((N₂.vert_eq_iff _ _).2 ⟨1, N₂.rot.apply_symm_apply d⟩)
  have hv (x : D₁ ⊕ D₂) : Sum.elim M.source.vertex M.target.vertex (Sum.map N₁.vert N₂.vert x) =
      M.manifold.toCellGluing.vertexOf (M.side x).1 := by
    obtain d | d := x
    · exact M.source.vertex_apply d
    · exact M.target.vertex_apply d
  have hs : Surjective (Sum.map N₁.vert N₂.vert) := N₁.vert_surjective.sumMap N₂.vert_surjective
  intro a b h
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  rw [hv, hv] at h
  exact key x y h

end CombinatorialCobordism

end TuraevViro
