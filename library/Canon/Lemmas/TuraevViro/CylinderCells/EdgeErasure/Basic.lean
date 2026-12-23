/-
The removal of an edge of a combinatorial 3-manifold.
-/
import Canon.Lemmas.CombinatorialMap.Coarsening
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Basic
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Basic

/-!
# The erasure of an edge

An edge of a combinatorial 3-manifold at which two 2-cells meet is removed, and the two 2-cells
become one.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure`: a manifold is obtained from another one in
  this way.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.exists_edgeMap`: the edges of the two
  manifolds.
-/

namespace TuraevViro.CombinatorialThreeManifold

open Function

/-- The manifold `M'` is the manifold `M` without the edge of the dart `d`: the move M2 of Balsam
and Kirillov.  Two 2-cells meet at the edge, and they become one.  The 3-cells correspond by `σ`,
and the darts of `M'` are by `ι` the other darts of `M`.  The ends of the edge are different on the
boundaries of the 3-cells, and may be one vertex of `M`. -/
structure IsEdgeErasure (M M' : CombinatorialThreeManifold) (σ : M'.Cell ≃ M.Cell)
    (ι : ∀ p, M'.Dart p → M.Dart (σ p)) (d : Σ p, M.Dart p) : Prop where
  sphere : ∀ p, (M.sphere (σ p)).IsCoarsening (M'.sphere p) (ι p)
  glue_apply : ∀ x, Sigma.map σ ι (M'.glue x) = M.glue (Sigma.map σ ι x)
  isInterior : M.toCellGluing.IsInterior d
  glue_flip : M.glue (M.toCellGluing.flip d) = M.toCellGluing.flip (M.glue d)
  glue_ne : M.glue d ≠ M.toCellGluing.flip d
  notMem_range_iff : ∀ y, y ∉ Set.range (Sigma.map σ ι) ↔ y = d ∨ y = M.toCellGluing.flip d ∨
    y = M.glue d ∨ y = M.toCellGluing.flip (M.glue d)

namespace IsEdgeErasure

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} {d : Σ p, M.Dart p} (h : M.IsEdgeErasure M' σ ι d)
include h

theorem injective : Injective (Sigma.map σ ι) :=
  σ.injective.sigma_map fun p => (h.sphere p).injective

theorem flip_apply (x : Σ p, M'.Dart p) :
    Sigma.map σ ι (M'.toCellGluing.flip x) = M.toCellGluing.flip (Sigma.map σ ι x) :=
  congrArg (Sigma.mk (σ x.1)) ((h.sphere x.1).flip_apply x.2)

theorem isInterior_apply_iff {x : Σ p, M'.Dart p} :
    M.toCellGluing.IsInterior (Sigma.map σ ι x) ↔ M'.toCellGluing.IsInterior x := by
  rw [CellGluing.IsInterior, CellGluing.IsInterior, ← h.glue_apply, h.injective.ne_iff]

theorem isInterior_flip : M.toCellGluing.IsInterior (M.toCellGluing.flip d) := fun e =>
  h.isInterior (M.toCellGluing.flip.injective (h.glue_flip.symm.trans e))

/-- The edge may be given by its other dart. -/
theorem flip : M.IsEdgeErasure M' σ ι (M.toCellGluing.flip d) where
  sphere := h.sphere
  glue_apply := h.glue_apply
  isInterior := h.isInterior_flip
  glue_flip := by rw [h.glue_flip, M.flip_flip', M.flip_flip']
  glue_ne e := h.glue_ne (M.toCellGluing.flip.injective (h.glue_flip.symm.trans e))
  notMem_range_iff y := by
    rw [h.notMem_range_iff, h.glue_flip, M.flip_flip', M.flip_flip']
    tauto

/-- The removed sides are interior. -/
theorem isInterior_of_notMem {y : Σ p, M.Dart p} (hy : y ∉ Set.range (Sigma.map σ ι)) :
    M.toCellGluing.IsInterior y := by
  have key {y : Σ p, M.Dart p} (hy : M.toCellGluing.IsInterior y) :
      M.toCellGluing.IsInterior (M.glue y) := fun e => hy (M.glue.injective e)
  obtain rfl | rfl | rfl | rfl := (h.notMem_range_iff y).1 hy
  · exact h.isInterior
  · exact h.isInterior_flip
  · exact key h.isInterior
  · rw [← h.glue_flip]
    exact key h.isInterior_flip

theorem flip_mem_range_iff {y : Σ p, M.Dart p} :
    M.toCellGluing.flip y ∈ Set.range (Sigma.map σ ι) ↔ y ∈ Set.range (Sigma.map σ ι) := by
  have key {y : Σ p, M.Dart p} (hy : y ∈ Set.range (Sigma.map σ ι)) :
      M.toCellGluing.flip y ∈ Set.range (Sigma.map σ ι) := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨_, h.flip_apply x⟩
  exact ⟨fun hy => M.flip_flip' y ▸ key hy, key⟩

theorem glue_mem_range_iff {y : Σ p, M.Dart p} :
    M.glue y ∈ Set.range (Sigma.map σ ι) ↔ y ∈ Set.range (Sigma.map σ ι) := by
  have key {y : Σ p, M.Dart p} (hy : y ∈ Set.range (Sigma.map σ ι)) :
      M.glue y ∈ Set.range (Sigma.map σ ι) := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨_, h.glue_apply x⟩
  exact ⟨fun hy => M.glue_glue y ▸ key hy, key⟩

/-- The edges of `M'` are the edges of `M` besides the removed one. -/
theorem exists_edgeMap : ∃ ε : M'.toCellGluing.MEdge → M.toCellGluing.MEdge, Injective ε ∧
    (∀ x, ε (M'.toCellGluing.edgeOf x) = M.toCellGluing.edgeOf (Sigma.map σ ι x)) ∧
    ∀ e, e ∉ Set.range ε ↔ e = M.toCellGluing.edgeOf d := by
  let φ := extend (Sigma.map σ ι) (fun x => some (M'.toCellGluing.edgeOf x)) fun _ => none
  have hφ (x) : φ (Sigma.map σ ι x) = some (M'.toCellGluing.edgeOf x) :=
    h.injective.extend_apply _ _ x
  have hφ' {y} (hy : y ∉ Set.range (Sigma.map σ ι)) : φ y = none := extend_apply' _ _ y hy
  have h₁ {x y : Σ p, M.Dart p} :
      M.toCellGluing.edgeOf x = M.toCellGluing.edgeOf y → φ x = φ y := by
    refine apply_eq_of_edgeOf_eq (fun x => ?_) fun x hx => ?_ <;>
      by_cases hy : x ∈ Set.range (Sigma.map σ ι)
    · obtain ⟨x, rfl⟩ := hy
      rw [← h.flip_apply, hφ, hφ, M'.edgeOf_flip]
    · rw [hφ' hy, hφ' (mt h.flip_mem_range_iff.1 hy)]
    · obtain ⟨x, rfl⟩ := hy
      rw [← h.glue_apply, hφ, hφ, M'.edgeOf_glue (h.isInterior_apply_iff.1 hx)]
    · rw [hφ' hy, hφ' (mt h.glue_mem_range_iff.1 hy)]
  have h₂ {x y : Σ p, M'.Dart p} : M'.toCellGluing.edgeOf x = M'.toCellGluing.edgeOf y →
      M.toCellGluing.edgeOf (Sigma.map σ ι x) = M.toCellGluing.edgeOf (Sigma.map σ ι y) := by
    refine apply_eq_of_edgeOf_eq (φ := fun x => M.toCellGluing.edgeOf (Sigma.map σ ι x))
      (fun x => ?_) fun x hx => ?_
    · rw [h.flip_apply, M.edgeOf_flip]
    · rw [h.glue_apply, M.edgeOf_glue (h.isInterior_apply_iff.2 hx)]
  let s := surjInv M'.surjective_edgeOf
  have hs := surjInv_eq M'.surjective_edgeOf
  refine ⟨fun e => M.toCellGluing.edgeOf (Sigma.map σ ι (s e)), fun a b e => ?_,
    fun x => h₂ (hs _), fun e => ⟨fun he => ?_, ?_⟩⟩
  · have e' := h₁ e
    rw [hφ, hφ, hs, hs] at e'
    exact Option.some_injective _ e'
  · obtain ⟨y, rfl⟩ := M.surjective_edgeOf e
    by_cases hy : y ∈ Set.range (Sigma.map σ ι)
    · obtain ⟨x, rfl⟩ := hy
      exact absurd ⟨_, h₂ (hs _)⟩ he
    · obtain rfl | rfl | rfl | rfl := (h.notMem_range_iff y).1 hy
      exacts [rfl, M.edgeOf_flip _, M.edgeOf_glue h.isInterior,
        (M.edgeOf_flip _).trans (M.edgeOf_glue h.isInterior)]
  · rintro rfl ⟨e, he⟩
    have e' := h₁ he
    rw [hφ, hφ' ((h.notMem_range_iff d).2 (.inl rfl))] at e'
    exact Option.some_ne_none _ e'

end IsEdgeErasure

end TuraevViro.CombinatorialThreeManifold
