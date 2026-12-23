/-
Removing an edge between two 2-cells.
-/
import Canon.Lemmas.CombinatorialMap.GenusZeroRefinement
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.Perm.CycleEmbedding
import Canon.Lemmas.TuraevViro.CellMoves.Darts

/-!
# Removing an edge

An edge at which two different 2-cells meet can be removed, and when what is left is a 3-manifold
then the complex is one.

## Main results

* `TuraevViro.DartComplex.IsRegularEdge.exists_isEdgeDeletion`
* `TuraevViro.DartComplex.IsEdgeDeletion.isManifold`
-/

namespace TuraevViro.DartComplex

open Function Equiv CombinatorialMapB

variable {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'} {ι : X' → X} {d : X}

theorem vertex_step (x : X) : A.vertex (A.step x) = A.vertex (A.flip x) := by
  rw [← rot_step, vertex_rot]

namespace IsRegularEdge

variable (h : A.IsRegularEdge d) {x : X}
  (hx : x = d ∨ x = A.flip d ∨ x = A.glue d ∨ x = A.flip (A.glue d))
include h hx

theorem glue_flip_apply : A.glue (A.flip x) = A.flip (A.glue x) := by
  have h₁ := h.glue_flip
  have h₂ := congrArg A.flip h₁
  rw [A.flip_flip] at h₂
  rcases hx with rfl | rfl | rfl | rfl
  · exact h₁
  · rw [A.flip_flip, h₂]
  · rw [← h₁, A.glue_glue, A.glue_glue]
  · rw [A.flip_flip, A.glue_glue, ← h₁, A.glue_glue, A.flip_flip]

/-- The darts of the edge lie on four different sides of 2-cells. -/
theorem eq_of_sameCycle {y : X} (hy : y = d ∨ y = A.flip d ∨ y = A.glue d ∨ y = A.flip (A.glue d))
    (hxy : A.step.SameCycle x y) : y = x := by
  have h₁ := h.glue_flip
  have h₂ := h.not_sameCycle_flip
  have h₃ := h.not_sameCycle_flip_glue
  have h₄ := A.not_sameCycle_glue d
  have h₅ := A.not_sameCycle_glue (A.flip d)
  have h₆ : ¬ A.step.SameCycle (A.glue d) (A.flip (A.glue d)) := fun hs => by
    have := sameCycle_glue hs
    rw [A.glue_glue, ← h₁, A.glue_glue] at this
    exact h₂ this
  have h₇ : ¬ A.step.SameCycle (A.flip d) (A.glue d) := fun hs => by
    have := sameCycle_glue hs
    rw [A.glue_glue, h₁] at this
    exact h₃ this.symm
  rw [h₁] at h₅
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd hxy ‹_›
    | exact absurd hxy.symm ‹_›

theorem vertex_flip_ne : A.vertex (A.flip x) ≠ A.vertex x := by
  have h₁ := h.vertex_ne
  have h₂ : ∀ y, A.vertex (A.glue y) = A.vertex (A.flip y) := fun y => by
    rw [vertex_glue, vertex_step]
  rcases hx with rfl | rfl | rfl | rfl
  · exact h₁
  · rw [A.flip_flip]
    exact h₁.symm
  · rw [← h.glue_flip, h₂, h₂, A.flip_flip]
    exact h₁.symm
  · rw [A.flip_flip, ← h.glue_flip, h₂, h₂, A.flip_flip]
    exact h₁

theorem flip_ne_glue : A.flip x ≠ A.glue x := by
  have h₁ : d ≠ A.flip (A.glue d) := fun e => h.not_sameCycle_flip_glue (e ▸ .refl _ _)
  intro e
  have h₂ := h.glue_flip_apply hx
  rw [e, A.glue_glue] at h₂
  rcases hx with rfl | rfl | rfl | rfl
  · exact h₁ h₂
  · rw [A.flip_flip, h.glue_flip] at e
    exact h₁ e
  · rw [A.glue_glue] at e
    exact h₁ e.symm
  · rw [A.flip_flip, ← h.glue_flip, A.glue_glue] at e
    exact h₁ (by rw [e, A.flip_flip])

/-- Two sides that follow each other on a 2-cell do not both lie on the edge. -/
theorem step_ne : A.step x ≠ d ∧ A.step x ≠ A.flip d ∧ A.step x ≠ A.glue d ∧
    A.step x ≠ A.flip (A.glue d) := by
  simp only [ne_eq, ← not_or]
  intro hx'
  refine h.vertex_flip_ne hx ?_
  rw [← vertex_step, h.eq_of_sameCycle hx hx' (Perm.sameCycle_apply_right.2 (.refl _ _))]

end IsRegularEdge

/-- **An edge at which two different 2-cells meet can be removed.** -/
theorem IsRegularEdge.exists_isEdgeDeletion (h : A.IsRegularEdge d) :
    ∃ A' : DartComplex {x // x ≠ d ∧ x ≠ A.flip d ∧ x ≠ A.glue d ∧ x ≠ A.flip (A.glue d)},
      A.IsEdgeDeletion A' Subtype.val d := by
  classical
  set p : X → Prop := fun x => x ≠ d ∧ x ≠ A.flip d ∧ x ≠ A.glue d ∧ x ≠ A.flip (A.glue d) with hp
  have hnp : ∀ {x}, ¬ p x ↔ x = d ∨ x = A.flip d ∨ x = A.glue d ∨ x = A.flip (A.glue d) :=
    fun {x} => by simp only [hp, ne_eq, ← not_or, not_not]
  have hflip : ∀ x, p (A.flip x) ↔ p x := fun x => by
    have key : ∀ y z, A.flip y = z ↔ y = A.flip z := fun y z =>
      ⟨fun e => by rw [← e, A.flip_flip], fun e => by rw [e, A.flip_flip]⟩
    simp only [hp, ne_eq, key, A.flip_flip]
    tauto
  have hglue : ∀ x, p (A.glue x) ↔ p x := fun x => by
    have key : ∀ y z, A.glue y = z ↔ y = A.glue z := fun y z =>
      ⟨fun e => by rw [← e, A.glue_glue], fun e => by rw [e, A.glue_glue]⟩
    simp only [hp, ne_eq, key, A.glue_glue, h.glue_flip]
    rw [← h.glue_flip, A.glue_glue]
    tauto
  have hstep : ∀ {x}, ¬ p x → p (A.step x) := fun hx => h.step_ne (hnp.1 hx)
  have hstep' : ∀ {x}, ¬ p x → p (A.step.symm x) := fun {x} hx => by
    by_contra hx'
    have := hstep hx'
    rw [A.step.apply_symm_apply] at this
    exact hx this
  let φ : {x // p x} → {x // p x} := fun x => if hx : p (A.step x.1) then ⟨A.step x.1, hx⟩
    else ⟨A.step (A.flip (A.step x.1)), hstep (by rwa [hflip])⟩
  let ψ : {x // p x} → {x // p x} := fun x => if hx : p (A.step.symm x.1) then ⟨A.step.symm x.1, hx⟩
    else ⟨A.step.symm (A.flip (A.step.symm x.1)), hstep' (by rwa [hflip])⟩
  have hφ : ∀ x : {x // p x}, p (A.step x.1) → (φ x).1 = A.step x.1 := fun x hx => by
    simp only [φ, dif_pos hx]
  have hφ' : ∀ x : {x // p x}, ¬ p (A.step x.1) → (φ x).1 = A.step (A.flip (A.step x.1)) :=
    fun x hx => by simp only [φ, dif_neg hx]
  have hψ : ∀ x : {x // p x}, p (A.step.symm x.1) → (ψ x).1 = A.step.symm x.1 := fun x hx => by
    simp only [ψ, dif_pos hx]
  have hψ' : ∀ x : {x // p x}, ¬ p (A.step.symm x.1) →
      (ψ x).1 = A.step.symm (A.flip (A.step.symm x.1)) := fun x hx => by simp only [ψ, dif_neg hx]
  have hψφ : LeftInverse ψ φ := fun x => Subtype.ext <| by
    by_cases hx : p (A.step x.1)
    · rw [hψ _ (by rw [hφ x hx, A.step.symm_apply_apply]; exact x.2), hφ x hx,
        A.step.symm_apply_apply]
    · rw [hψ' _ (by rwa [hφ' x hx, A.step.symm_apply_apply, hflip]), hφ' x hx,
        A.step.symm_apply_apply, A.flip_flip, A.step.symm_apply_apply]
  have hφψ : LeftInverse φ ψ := fun x => Subtype.ext <| by
    by_cases hx : p (A.step.symm x.1)
    · rw [hφ _ (by rw [hψ x hx, A.step.apply_symm_apply]; exact x.2), hψ x hx,
        A.step.apply_symm_apply]
    · rw [hφ' _ (by rwa [hψ' x hx, A.step.apply_symm_apply, hflip]), hψ' x hx,
        A.step.apply_symm_apply, A.flip_flip, A.step.apply_symm_apply]
  refine ⟨{
    flip := A.flip.subtypePerm hflip
    step := ⟨φ, ψ, hψφ, hφψ⟩
    glue := A.glue.subtypePerm hglue
    outer := Subtype.val ⁻¹' A.outer
    flip_flip := fun x => Subtype.ext (A.flip_flip x.1)
    flip_ne := fun x hx => A.flip_ne x.1 (congrArg Subtype.val hx)
    glue_glue := fun x => Subtype.ext (A.glue_glue x.1)
    glue_ne := fun x hx => A.glue_ne x.1 (congrArg Subtype.val hx)
    step_glue_step := fun x => Subtype.ext ?_
    step_glue_ne := fun x hx => ?_
    flip_mem_iff := fun x => A.flip_mem_iff x.1
    step_mem_iff := fun x => ?_
    glue_notMem := fun x => A.glue_notMem x.1 }, {
    toIsRegularEdge := h
    injective := Subtype.val_injective
    notMem_range_iff := fun x => by rw [Subtype.range_coe_subtype]; exact hnp
    mem_outer_iff := fun _ => .rfl
    glue_apply := fun _ => rfl
    flip_apply := fun _ => rfl
    step_apply := fun x hx => hφ x (by rwa [Subtype.range_coe_subtype] at hx)
    step_apply_of_notMem := fun x hx => hφ' x (by rwa [Subtype.range_coe_subtype] at hx) }⟩
  · change (φ (A.glue.subtypePerm hglue (φ x))).1 = A.glue x.1
    by_cases hx : p (A.step x.1)
    · have h₁ : (A.glue.subtypePerm hglue (φ x)).1 = A.glue (A.step x.1) :=
        congrArg A.glue (hφ x hx)
      rw [hφ _ (by rw [h₁, A.step_glue_step, hglue]; exact x.2), h₁, A.step_glue_step]
    · have h₁ : A.step (A.glue.subtypePerm hglue (φ x)).1 = A.flip (A.glue (A.step x.1)) := by
        rw [← h.glue_flip_apply (hnp.1 hx), ← A.step_glue_step (A.flip _)]
        exact congrArg (A.step ∘ A.glue) (hφ' x hx)
      rw [hφ' _ (by rwa [h₁, hflip, hglue]), h₁, A.flip_flip, A.step_glue_step]
  · replace hx : (φ (A.glue.subtypePerm hglue x)).1 = x.1 := congrArg Subtype.val hx
    by_cases hx' : p (A.step (A.glue x.1))
    · rw [hφ _ hx'] at hx
      exact A.step_glue_ne x.1 hx
    · rw [hφ' _ hx'] at hx
      have h₁ : A.step (A.glue (A.step (A.glue x.1))) = x.1 := by rw [A.step_glue_step, A.glue_glue]
      exact h.flip_ne_glue (hnp.1 hx') (A.step.injective (hx.trans h₁.symm))
  · change (φ x).1 ∈ A.outer ↔ x.1 ∈ A.outer
    by_cases hx' : p (A.step x.1)
    · rw [hφ x hx', A.step_mem_iff]
    · rw [hφ' x hx', A.step_mem_iff, A.flip_mem_iff, A.step_mem_iff]

namespace IsEdgeDeletion

variable (h : A.IsEdgeDeletion A' ι d)
include h

theorem flip_mem_range_iff (x : X) : A.flip x ∈ Set.range ι ↔ x ∈ Set.range ι :=
  apply_mem_range_iff h.flip_apply x

theorem glue_mem_range_iff (x : X) : A.glue x ∈ Set.range ι ↔ x ∈ Set.range ι :=
  apply_mem_range_iff h.glue_apply x

theorem step_mem {x : X} (hx : x ∉ Set.range ι) : A.step x ∈ Set.range ι := by
  by_contra hx'
  have h₁ := h.step_ne ((h.notMem_range_iff x).1 hx)
  rw [h.notMem_range_iff] at hx'
  tauto

theorem turn_mem {x : X} (hx : x ∉ Set.range ι) : A.turn x ∈ Set.range ι :=
  h.step_mem (by rwa [h.glue_mem_range_iff])

theorem around_apply (x : X') : ι (A'.around x) = A.around (ι x) := by
  rw [around, Perm.mul_apply, h.flip_apply, h.glue_apply, around, Perm.mul_apply]

theorem around_around {x : X} (hx : x ∉ Set.range ι) : A.around (A.around x) = x := by
  simp only [around, Perm.mul_apply]
  rw [← h.glue_flip_apply ((h.notMem_range_iff x).1 hx), A.glue_glue, A.flip_flip]

theorem turn_apply (x : X') (hx : A.turn (ι x) ∈ Set.range ι) : ι (A'.turn x) = A.turn (ι x) := by
  rw [turn, Perm.mul_apply, ← h.glue_apply] at hx
  rw [turn, Perm.mul_apply, h.step_apply _ hx, h.glue_apply, turn, Perm.mul_apply]

theorem turn_apply_of_notMem (x : X') (hx : A.turn (ι x) ∉ Set.range ι) :
    ι (A'.turn x) = A.turn (A.around (A.turn (ι x))) := by
  have hx' := hx
  rw [turn, Perm.mul_apply, ← h.glue_apply] at hx'
  rw [turn, Perm.mul_apply, h.step_apply_of_notMem _ hx', h.glue_apply, ← turn_glue]
  refine congrArg A.turn ?_
  rw [around, Perm.mul_apply, ← h.glue_flip_apply ((h.notMem_range_iff _).1 hx), turn,
    Perm.mul_apply]

theorem rot_apply (x : X') (hx : A.rot (ι x) ∈ Set.range ι) : ι (A'.rot x) = A.rot (ι x) := by
  obtain ⟨x, rfl⟩ := A'.step.surjective x
  by_cases hx' : A.step (ι x) ∈ Set.range ι
  · rw [h.step_apply _ hx', rot_step, rot_step, h.flip_apply]
  · rw [h.step_apply_of_notMem _ hx', rot_step, A.flip_flip] at hx
    exact absurd hx hx'

theorem rot_apply_of_notMem (x : X') (hx : A.rot (ι x) ∉ Set.range ι) :
    ι (A'.rot x) = A.rot (A.rot (ι x)) := by
  obtain ⟨x, rfl⟩ := A'.step.surjective x
  by_cases hx' : A.step (ι x) ∈ Set.range ι
  · rw [h.step_apply _ hx', rot_step, h.flip_mem_range_iff] at hx
    exact absurd ⟨x, rfl⟩ hx
  · rw [h.step_apply_of_notMem _ hx', rot_step, rot_step, A.flip_flip, rot_step, h.flip_apply]

theorem rot_mem {x : X} (hx : x ∉ Set.range ι) : A.rot x ∈ Set.range ι := by
  by_contra hx'
  obtain ⟨x, rfl⟩ := A.step.surjective x
  rw [rot_step, h.flip_mem_range_iff] at hx'
  exact hx (h.step_mem hx')

theorem vertex_eq {x y : X'} (hxy : A.vertex (ι x) = A.vertex (ι y)) :
    A'.vertex x = A'.vertex y := by
  have : Nonempty A'.Vertex := ⟨A'.vertex x⟩
  obtain ⟨v, hv, hσ, hα⟩ := exists_comp_eq_of_vertices h.injective A.turn_turn h.around_apply
    (fun _ => h.turn_mem) h.turn_apply h.turn_apply_of_notMem A'.vertex_around A'.vertex_turn
  rw [← hv, ← hv]
  exact apply_eq_of_vertex_eq hα hσ hxy

theorem sameCycle_rot {x y : X'} (hxy : A'.rot.SameCycle x y) : A.rot.SameCycle (ι x) (ι y) :=
  sameCycle_map (p := fun _ => True) (fun _ => .rfl) (fun x _ => by
    by_cases hx : A.rot (ι x) ∈ Set.range ι
    · rw [h.rot_apply x hx, Perm.sameCycle_apply_right]
    · rw [h.rot_apply_of_notMem x hx, Perm.sameCycle_apply_right, Perm.sameCycle_apply_right])
    hxy trivial

theorem exists_sameCycle {x : X} (hx : x ∈ A.outer) :
    ∃ y ∈ A'.outer, A.rot.SameCycle x (ι y) ∧ A.vertex (ι y) = A.vertex x := by
  by_cases hx' : x ∈ Set.range ι
  · obtain ⟨y, rfl⟩ := hx'
    exact ⟨y, (h.mem_outer_iff y).1 hx, .refl _ _, rfl⟩
  · obtain ⟨y, hy⟩ := h.rot_mem hx'
    refine ⟨y, (h.mem_outer_iff y).1 (by rwa [hy, A.rot_mem_outer_iff]), ?_, by rw [hy, vertex_rot]⟩
    rw [hy, Perm.sameCycle_apply_right]

/-- An edge that is removed from a complex leaves a 3-manifold only if the complex is one. -/
theorem isManifold [Finite X] [Finite X'] (hA : A'.IsManifold) : A.IsManifold where
  cells := by
    refine (isGenusZero_mul_inv_iff A.innerFlip_innerFlip).1 (IsGenusZero.of_edges
      (ι := innerMap h.mem_outer_iff) (α' := A'.innerFlip) (σ' := A'.innerFlip * A'.innerStep⁻¹)
      (Subtype.map_injective _ h.injective) A.innerFlip_innerFlip A.innerFlip_ne
      (fun x => Subtype.ext (h.flip_apply x.1)) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx y hy hxy => ?_) ((isGenusZero_mul_inv_iff A'.innerFlip_innerFlip).2 hA.cells))
    · rw [mem_range_innerMap_iff] at hx ⊢
      exact h.rot_mem hx
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.rot_apply x.1 hx)
    · rw [mem_range_innerMap_iff] at hx
      exact Subtype.ext (h.rot_apply_of_notMem x.1 hx)
    · rw [mem_range_innerMap_iff] at hx hy
      rw [← h.flip_mem_range_iff, h.notMem_range_iff] at hx hy
      refine Subtype.ext (A.flip.injective (h.eq_of_sameCycle hx hy (sameCycle_map
        (φ := fun z : A.Inner => A.flip z.1) (p := fun _ => True) (fun _ => .rfl) (fun z _ => ?_)
        hxy trivial)))
      rw [show ((A.innerFlip * A.innerStep⁻¹ * A.innerFlip) z).1 =
        A.flip (A.step.symm (A.flip z.1)) from rfl, A.flip_flip, Perm.sameCycle_symm_apply_right]
  links := IsGenusZero.of_vertices h.injective A.turn_turn A.turn_ne h.around_apply
    (fun _ => h.around_around) (fun _ => h.turn_mem) h.turn_apply h.turn_apply_of_notMem hA.links
    A'.turn_turn A'.turn_ne
  sameCycle x hx y hy hxy := by
    obtain ⟨x', hx', h₁, h₂⟩ := h.exists_sameCycle hx
    obtain ⟨y', hy', h₃, h₄⟩ := h.exists_sameCycle hy
    exact h₁.trans ((h.sameCycle_rot (hA.sameCycle x' hx' y' hy'
      (h.vertex_eq (by rw [h₂, h₄, hxy])))).trans h₃.symm)
  eq_of_sameCycle x hx y hy hxy := by
    have hr := apply_mem_range_iff h.around_apply
    have hxy' : x ∈ Set.range ι ↔ y ∈ Set.range ι :=
      iff_of_eq (CombinatorialMapB.eq_of_sameCycle (fun z => propext (hr z)) hxy)
    by_cases hx' : x ∈ Set.range ι
    · obtain ⟨y, rfl⟩ := hxy'.1 hx'
      obtain ⟨x, rfl⟩ := hx'
      rw [h.mem_outer_iff] at hx hy
      rw [hA.eq_of_sameCycle x hx y hy ((Perm.sameCycle_iff_of_embedding
        (fun z => (h.around_apply z).symm) h.injective x y).1 hxy)]
    · have h₁ := h.around_around hx'
      have h₂ := CombinatorialMapB.eq_of_sameCycle (o := fun z => z = x ∨ z = A.around x)
        (fun z => propext ⟨?_, ?_⟩) hxy
      · rcases h₂.mp (.inl rfl) with h₂ | h₂
        · exact h₂.symm
        · rw [h₂, around, Perm.mul_apply, A.flip_mem_iff] at hy
          exact absurd hy (A.glue_notMem x hx)
      · rintro (hz | hz)
        · exact .inr (A.around.injective (hz.trans h₁.symm))
        · exact .inl (A.around.injective hz)
      · rintro (rfl | rfl)
        · exact .inr rfl
        · exact .inl h₁

end IsEdgeDeletion

end TuraevViro.DartComplex
