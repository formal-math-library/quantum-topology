/-
Removing cells from a complex keeps 3-manifolds.
-/
import Canon.Lemmas.CombinatorialMap.GenusZeroErasure
import Canon.Lemmas.Graph.PlaneFrontier
import Canon.Lemmas.TuraevViro.CellMoves.FaceDeletion
import Canon.Lemmas.TuraevViro.CellMoves.VertexDeletion

/-!
# Removing cells from a 3-manifold

A complex is a 3-manifold exactly when it is one after a regular 2-cell, an edge where two 2-cells
meet or a vertex where two edges meet has been removed.

## Main results

* `TuraevViro.DartComplex.IsFaceDeletion.isManifold_iff`
* `TuraevViro.DartComplex.IsEdgeDeletion.isManifold_iff`
* `TuraevViro.DartComplex.IsVertexDeletion.isManifold_iff`
-/

namespace TuraevViro.DartComplex

open Function Equiv CombinatorialMapB

variable {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'} {ι : X' → X} {d : X}
  [Finite X] [Finite X']

omit [Finite X] [Finite X'] in
/-- Points on one cycle of a permutation stay on one cycle when others are left out, no two of which
follow each other. -/
theorem sameCycle_of_sameCycle_comp {σ : Perm X} {σ' : Perm X'} (hι : Injective ι)
    (hK : ∀ x ∉ Set.range ι, σ x ∈ Set.range ι)
    (h₁ : ∀ x, σ (ι x) ∈ Set.range ι → ι (σ' x) = σ (ι x))
    (h₂ : ∀ x, σ (ι x) ∉ Set.range ι → ι (σ' x) = σ (σ (ι x))) {x y : X'}
    (h : σ.SameCycle (ι x) (ι y)) : σ'.SameCycle x y := by
  let u : X' → Prop := σ'.SameCycle x
  have hu : ∀ z, u (σ' z) = u z := fun z => propext Perm.sameCycle_apply_right
  let v : X → Prop := extend ι u fun z => extend ι u (fun _ => False) (σ z)
  have hv : ∀ z, v (ι z) = u z := hι.extend_apply _ _
  have hvK : ∀ z ∉ Set.range ι, v (σ z) = v z := fun z hz => by
    obtain ⟨w, hw⟩ := hK z hz
    rw [← hw, hv, show v z = _ from extend_apply' _ _ _ hz, ← hw, hι.extend_apply]
  have key := eq_of_sameCycle (o := v) (fun z => ?_) h
  · rw [hv, hv] at key
    exact key.mp (.refl _ _)
  · by_cases hz : z ∈ Set.range ι
    · obtain ⟨z, rfl⟩ := hz
      by_cases hz : σ (ι z) ∈ Set.range ι
      · rw [← h₁ z hz, hv, hv, hu]
      · rw [← hvK _ hz, ← h₂ z hz, hv, hv, hu]
    · exact hvK z hz

/-- **A complex is a 3-manifold exactly when it is one without a vertex where two edges meet.** -/
theorem IsVertexDeletion.isManifold_iff (h : A.IsVertexDeletion A' ι d) :
    A.IsManifold ↔ A'.IsManifold := by
  refine ⟨fun hA => ?_, h.isManifold⟩
  have hv : ∀ {x y}, A'.vertex x = A'.vertex y → A.vertex (ι x) = A.vertex (ι y) :=
    apply_eq_of_vertex_eq (φ := fun x => A.vertex (ι x))
      (fun x => by rw [h.turn_apply, vertex_turn]) fun x => by rw [h.around_apply, vertex_around]
  refine ⟨?_, ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => h.injective ?_⟩
  · refine (isGenusZero_mul_inv_iff A'.innerFlip_innerFlip).1 (IsGenusZero.erase_vertices
      (ι := innerMap h.mem_outer_iff) (α := A.innerFlip) (σ := A.innerFlip * A.innerStep⁻¹)
      (Subtype.map_injective _ h.injective) A.innerFlip_innerFlip A.innerFlip_ne
      ((isGenusZero_mul_inv_iff A.innerFlip_innerFlip).2 hA.cells)
      A'.innerFlip_innerFlip A'.innerFlip_ne
      (fun x => Subtype.ext (h.rot_apply x.1)) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_))
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.rot_rot x.1 hx)
    · rw [mem_range_innerMap_iff] at hx ⊢
      exact h.flip_mem x.1 hx
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.flip_apply x.1 hx)
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.flip_apply_eq hx)
  · exact hA.links.of_injective A.turn_turn A.turn_ne A'.turn_turn A'.turn_ne ι h.injective
      h.around_apply h.turn_apply
  · exact (Perm.sameCycle_iff_of_embedding (fun z => (h.rot_apply z).symm) h.injective x y).1
      (hA.sameCycle _ ((h.mem_outer_iff x).2 hx) _ ((h.mem_outer_iff y).2 hy) (hv hxy))
  · exact hA.eq_of_sameCycle _ ((h.mem_outer_iff x).2 hx) _ ((h.mem_outer_iff y).2 hy)
      ((Perm.sameCycle_iff_of_embedding (fun z => (h.around_apply z).symm) h.injective x y).2 hxy)

/-- **A complex is a 3-manifold exactly when it is one without an edge where two 2-cells meet.** -/
theorem IsEdgeDeletion.isManifold_iff (h : A.IsEdgeDeletion A' ι d) :
    A.IsManifold ↔ A'.IsManifold := by
  refine ⟨fun hA => ?_, h.isManifold⟩
  have hv : ∀ {x y}, A'.vertex x = A'.vertex y → A.vertex (ι x) = A.vertex (ι y) :=
    apply_eq_of_vertex_eq (φ := fun x => A.vertex (ι x)) (fun x => by
      by_cases hx : A.turn (ι x) ∈ Set.range ι
      · rw [h.turn_apply x hx, vertex_turn]
      · rw [h.turn_apply_of_notMem x hx, vertex_turn, vertex_around, vertex_turn])
      fun x => by rw [h.around_apply, vertex_around]
  refine ⟨?_, ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => h.injective ?_⟩
  · refine (isGenusZero_mul_inv_iff A'.innerFlip_innerFlip).1 (IsGenusZero.erase_edges
      (ι := innerMap h.mem_outer_iff) (α := A.innerFlip) (σ := A.innerFlip * A.innerStep⁻¹)
      (Subtype.map_injective _ h.injective) A.innerFlip_innerFlip A.innerFlip_ne
      ((isGenusZero_mul_inv_iff A.innerFlip_innerFlip).2 hA.cells)
      A'.innerFlip_innerFlip A'.innerFlip_ne
      (fun x => Subtype.ext (h.flip_apply x.1)) (fun x hx => ?_) (fun x hx => ?_))
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.rot_apply x.1 hx)
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.rot_apply_of_notMem x.1 hx)
  · exact hA.links.erase_vertices h.injective A.turn_turn A.turn_ne A'.turn_turn A'.turn_ne
      h.around_apply (fun _ => h.around_around) (fun _ => h.turn_mem) h.turn_apply
      h.turn_apply_of_notMem
  · exact sameCycle_of_sameCycle_comp h.injective (fun _ => h.rot_mem) h.rot_apply
      h.rot_apply_of_notMem
      (hA.sameCycle _ ((h.mem_outer_iff x).2 hx) _ ((h.mem_outer_iff y).2 hy) (hv hxy))
  · exact hA.eq_of_sameCycle _ ((h.mem_outer_iff x).2 hx) _ ((h.mem_outer_iff y).2 hy)
      ((Perm.sameCycle_iff_of_embedding (fun z => (h.around_apply z).symm) h.injective x y).2 hxy)

/-- **A complex is a 3-manifold exactly when it is one without a regular 2-cell** between two
3-cells. -/
theorem IsFaceDeletion.isManifold_iff (h : A.IsFaceDeletion A' ι d) :
    A.IsManifold ↔ A'.IsManifold := by
  classical
  refine ⟨fun hA => ?_, h.isManifold⟩
  have hv : ∀ {x y}, A'.vertex x = A'.vertex y → A.vertex (ι x) = A.vertex (ι y) :=
    apply_eq_of_vertex_eq (φ := fun x => A.vertex (ι x))
      (fun x => by rw [h.turn_apply, vertex_turn]) fun x => by
        by_cases hx : A.around (ι x) ∈ Set.range ι
        · rw [h.around_apply x hx, vertex_around]
        · rw [h.around_apply_of_notMem x hx, vertex_around, vertex_around]
  refine ⟨?_, ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => h.injective ?_⟩
  · have hn : ∀ x : A.Inner, x ∉ Set.range (innerMap h.mem_outer_iff) → A.glue x.1 ∉ A.outer :=
      fun x hx => h.notMem_outer_of_notMem (by rwa [h.glue_mem_range_iff, ← mem_range_innerMap_iff])
    let γ : A.Inner → A.Inner := fun x => if hx : A.glue x.1 ∉ A.outer then ⟨A.glue x.1, hx⟩ else x
    have hγ : ∀ x ∉ Set.range (innerMap h.mem_outer_iff), (γ x).1 = A.glue x.1 := fun x hx =>
      congrArg Subtype.val (dif_pos (hn x hx))
    refine hA.cells.erase_faces (ι := innerMap h.mem_outer_iff)
      (Subtype.map_injective _ h.injective) A.innerFlip_innerFlip A.innerFlip_ne
      A'.innerFlip_innerFlip A'.innerFlip_ne (fun x => Subtype.ext (h.step_apply x.1))
      (fun x hx => ?_) (γ := γ) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (d := ⟨d, h.notMem_outer⟩) ?_ (fun x hx => ?_) (c := fun x => A.cell x.1)
      (fun x => A.cell_step x.1) (fun x => A.cell_flip x.1) fun x hx => ?_
    · rw [mem_range_innerMap_iff] at hx ⊢
      exact h.flip_mem hx
    · have hx' : γ x ∉ Set.range (innerMap h.mem_outer_iff) := by
        rwa [mem_range_innerMap_iff, hγ x hx, h.glue_mem_range_iff, ← mem_range_innerMap_iff]
      exact ⟨hx', Subtype.ext (by rw [hγ _ hx', hγ x hx, A.glue_glue])⟩
    · refine Subtype.ext ((congrArg A.step (hγ (A.innerStep x) ?_)).trans ?_)
      · rw [mem_range_innerMap_iff] at hx ⊢
        exact (h.step_mem_range_iff _).not.2 hx
      · rw [hγ x hx]
        exact A.step_glue_step x.1
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.flip_apply x.1 hx)
    · refine Subtype.ext ((h.flip_apply_of_notMem x.1 ?_).trans (congrArg A.flip (hγ _ hx).symm))
      rwa [mem_range_innerMap_iff] at hx
    · rw [mem_range_innerMap_iff, h.mem_range_iff]
      exact fun hd => hd.1 (.refl _ _)
    · have hd : (⟨d, h.notMem_outer⟩ : A.Inner) ∉ Set.range (innerMap h.mem_outer_iff) := by
        rw [mem_range_innerMap_iff, h.mem_range_iff]
        exact fun hd => hd.1 (.refl _ _)
      rw [mem_range_innerMap_iff] at hx
      exact (h.sameCycle_of_notMem hx).imp (fun hx => Perm.sameCycle_subtypePerm.2 hx)
        fun hx => Perm.sameCycle_subtypePerm.2 (by rwa [hγ _ hd])
    · have hc : ∀ {x y}, A.step.SameCycle x y → A.cell x = A.cell y :=
        eq_of_sameCycle A.cell_step
      rw [hγ x hx]
      rw [mem_range_innerMap_iff] at hx
      rcases h.sameCycle_of_notMem hx with hx | hx
      · rw [← hc hx, ← hc (sameCycle_glue hx)]
        exact h.cell_ne
      · rw [← hc hx, ← hc (sameCycle_glue hx), A.glue_glue]
        exact h.cell_ne.symm
  · exact hA.links.erase_edges h.injective A.turn_turn A.turn_ne A'.turn_turn A'.turn_ne
      h.turn_apply h.around_apply h.around_apply_of_notMem
  · have hr : ∀ z ∈ A'.outer, A.rot (ι z) = ι (A'.rot z) := fun z hz => by
      obtain ⟨z, rfl⟩ := A'.step.surjective z
      rw [rot_step, h.step_apply, h.flip_apply, rot_step]
      refine h.mem_range_of_mem_outer ?_
      rwa [A.flip_mem_iff, h.mem_outer_iff, ← A'.step_mem_iff]
    exact Perm.sameCycle_subtypePerm.1 ((Perm.sameCycle_iff_of_embedding
      (g := A'.rot.subtypePerm A'.rot_mem_outer_iff) (ι := fun z : A'.outer => ι z.1)
      (fun z => hr z.1 z.2) (h.injective.comp Subtype.val_injective) ⟨x, hx⟩ ⟨y, hy⟩).1
      (hA.sameCycle _ ((h.mem_outer_iff x).2 hx) _ ((h.mem_outer_iff y).2 hy) (hv hxy)))
  · refine hA.eq_of_sameCycle _ ((h.mem_outer_iff x).2 hx) _ ((h.mem_outer_iff y).2 hy)
      (sameCycle_map (p := fun _ => True) (fun _ => .rfl) (fun z _ => ?_) hxy trivial)
    by_cases hz : A.around (ι z) ∈ Set.range ι
    · rw [h.around_apply z hz, Perm.sameCycle_apply_right]
    · rw [h.around_apply_of_notMem z hz, Perm.sameCycle_apply_right, Perm.sameCycle_apply_right]

end TuraevViro.DartComplex
