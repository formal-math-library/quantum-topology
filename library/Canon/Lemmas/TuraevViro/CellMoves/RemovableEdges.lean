/-
Several edges of a combinatorial 3-manifold are removed one after the other.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Reduction

/-!
# Removable edges

Edges at each of which two 2-cells meet, no two of them on one side of a 2-cell, can be removed in
any order.

## Main definitions

* `TuraevViro.DartComplex.IsEdgesDeletion`: several edges are removed.
* `TuraevViro.DartComplex.HasRemovableEdges`: edges that can be removed in any order.

## Main results

* `TuraevViro.DartComplex.HasRemovableEdges.exists_isEdgesDeletion`: they can be removed one after
  the other.
-/

open Function Equiv CombinatorialMapB

namespace TuraevViro.DartComplex

/-- The complex `B` is the complex `A` without some edges, at each of which two 2-cells meet, and no
two of which lie at one side of a 2-cell. -/
structure IsEdgesDeletion {X Y : Type} (A : DartComplex X) (B : DartComplex Y) (ι : Y → X) :
    Prop where
  injective : Injective ι
  mem_outer_iff : ∀ y, ι y ∈ A.outer ↔ y ∈ B.outer
  glue_apply : ∀ y, ι (B.glue y) = A.glue (ι y)
  flip_apply : ∀ y, ι (B.flip y) = A.flip (ι y)
  step_apply : ∀ y, A.step (ι y) ∈ Set.range ι → ι (B.step y) = A.step (ι y)
  step_apply_of_notMem : ∀ y, A.step (ι y) ∉ Set.range ι →
    ι (B.step y) = A.step (A.flip (A.step (ι y)))

section EdgeDeletion

variable {X Y Z : Type} {A : DartComplex X} {B : DartComplex Y} {C : DartComplex Z} {ι : Y → X}
  {κ : Z → Y} {d : X}

theorem IsEdgeDeletion.isEdgesDeletion (h : A.IsEdgeDeletion B ι d) : A.IsEdgesDeletion B ι :=
  ⟨h.injective, h.mem_outer_iff, h.glue_apply, h.flip_apply, h.step_apply, h.step_apply_of_notMem⟩

/-- A function of the sides of the 2-cells that does not tell apart those that are joined. -/
theorem IsEdgeDeletion.apply_eq_of_sameCycle (h : A.IsEdgeDeletion B ι d) {β : Type*} {φ : X → β}
    (hφ : ∀ x, φ (A.step x) = φ x) (h₁ : φ (A.flip d) = φ d)
    (h₂ : φ (A.flip (A.glue d)) = φ (A.glue d)) {x y : Y} (e : B.step.SameCycle x y) :
    φ (ι x) = φ (ι y) := by
  refine eq_of_sameCycle (o := fun x => φ (ι x)) (fun x => ?_) e
  by_cases hx : A.step (ι x) ∈ Set.range ι
  · rw [h.step_apply x hx, hφ]
  · rw [h.step_apply_of_notMem x hx, hφ, ← hφ (ι x)]
    obtain hx | hx | hx | hx := (h.notMem_range_iff _).1 hx <;> rw [hx]
    exacts [h₁, by rw [A.flip_flip, h₁], h₂, by rw [A.flip_flip, h₂]]

namespace IsEdgesDeletion

variable (h : A.IsEdgesDeletion B ι)
include h

theorem around_apply (x : Y) : ι (B.around x) = A.around (ι x) :=
  (h.flip_apply _).trans (congrArg _ (h.glue_apply x))

theorem vertex_eq {x y : Y} (e : B.vertex x = B.vertex y) : A.vertex (ι x) = A.vertex (ι y) := by
  refine apply_eq_of_vertex_eq (φ := fun x => A.vertex (ι x)) (fun x => ?_)
    (fun x => by rw [h.around_apply, A.vertex_around]) e
  by_cases hx : A.step (ι (B.glue x)) ∈ Set.range ι
  · rw [show ι (B.turn x) = A.turn (ι x) from
      (h.step_apply _ hx).trans (congrArg _ (h.glue_apply x)), A.vertex_turn]
  · rw [show ι (B.turn x) = A.step (A.flip (A.turn (ι x))) from (h.step_apply_of_notMem _ hx).trans
      (congrArg (fun y => A.step (A.flip (A.step y))) (h.glue_apply x)), A.vertex_step, A.flip_flip,
      A.vertex_turn]

theorem edge_eq {x y : Y} (e : B.edge x = B.edge y) : A.edge (ι x) = A.edge (ι y) :=
  apply_eq_of_edge_eq (φ := fun x => A.edge (ι x)) (fun x => by rw [h.flip_apply, A.edge_flip])
    (fun x => by rw [h.glue_apply, A.edge_glue]) e

/-- Two steps of removing edges are one. -/
theorem comp (h' : B.IsEdgesDeletion C κ)
    (hstep : ∀ x ∉ Set.range (ι ∘ κ), A.step x ∈ Set.range (ι ∘ κ)) :
    A.IsEdgesDeletion C (ι ∘ κ) := by
  refine ⟨h.injective.comp h'.injective, fun y => (h.mem_outer_iff _).trans (h'.mem_outer_iff y),
    fun y => (congrArg _ (h'.glue_apply y)).trans (h.glue_apply _),
    fun y => (congrArg _ (h'.flip_apply y)).trans (h.flip_apply _), fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ := hy
    have hz' : B.step (κ y) = κ z := h.injective ((h.step_apply _ ⟨κ z, hz⟩).trans hz.symm)
    exact (congrArg _ ((h'.step_apply y ⟨z, hz'.symm⟩).trans hz')).trans hz
  · have hf {x : X} (hx : x ∉ Set.range (ι ∘ κ)) : A.flip x ∉ Set.range (ι ∘ κ) := by
      rintro ⟨z, hz⟩
      refine hx ⟨C.flip z, ?_⟩
      rw [comp_apply, h'.flip_apply, h.flip_apply]
      exact (congrArg _ hz).trans (A.flip_flip x)
    obtain ⟨z, hz⟩ := hstep _ (hf hy)
    by_cases hy₁ : A.step (ι (κ y)) ∈ Set.range ι
    · have h₅ := h.step_apply _ hy₁
      have h₆ := h'.step_apply_of_notMem y fun ⟨z, hz⟩ => hy ⟨z, (congrArg ι hz).trans h₅⟩
      have h₇ : ι (B.flip (B.step (κ y))) = A.flip (A.step (ι (κ y))) := by rw [h.flip_apply, h₅]
      refine (congrArg _ h₆).trans ((h.step_apply _ ?_).trans (congrArg _ h₇))
      rw [h₇]
      exact ⟨κ z, hz⟩
    · have h₅ := h.step_apply_of_notMem _ hy₁
      exact (congrArg _ (h'.step_apply y ⟨z, h.injective (hz.trans h₅.symm)⟩)).trans h₅

end IsEdgesDeletion

end EdgeDeletion

/-- The darts `S` are those of edges that can be removed in any order: at each of them two different
2-cells meet, and no two of them lie at one side of a 2-cell. -/
structure HasRemovableEdges {X : Type} (A : DartComplex X) (S : Set X) : Prop where
  flip_mem : ∀ x ∈ S, A.flip x ∈ S
  glue_mem : ∀ x ∈ S, A.glue x ∈ S
  glue_flip : ∀ x ∈ S, A.glue (A.flip x) = A.flip (A.glue x)
  glue_ne_flip : ∀ x ∈ S, A.glue x ≠ A.flip x
  eq_of_sameCycle : ∀ x ∈ S, ∀ y ∈ S, A.step.SameCycle x y → x = y
  vertex_ne : ∀ x ∈ S, A.vertex (A.flip x) ≠ A.vertex x

namespace HasRemovableEdges

variable {X : Type} {A : DartComplex X} {S : Set X} {d : X} (h : A.HasRemovableEdges S)
include h

theorem step_notMem {x : X} (hx : x ∈ S) : A.step x ∉ S := fun hx' => by
  refine h.vertex_ne x hx ?_
  rw [← A.vertex_step, ← h.eq_of_sameCycle x hx _ hx' (Perm.sameCycle_apply_right.2 (.refl _ _))]

/-- When one of the edges has been removed, the others can still be removed. -/
theorem preimage {Z : Type} {B : DartComplex Z} {ι : Z → X} (hd : d ∈ S)
    (hB : A.IsEdgeDeletion B ι d) : B.HasRemovableEdges (ι ⁻¹' S) := by
  -- the 2-cells at the removed edge have no other removed edges
  classical
  let φ : X → Set X := fun x => {z | A.step.SameCycle (if A.step.SameCycle (A.flip d) x then d else
    if A.step.SameCycle (A.flip (A.glue d)) x then A.glue d else x) z}
  have hφ (x : X) : φ (A.step x) = φ x := by
    simp only [φ, Perm.sameCycle_apply_right]
    split_ifs
    exacts [rfl, rfl, Set.ext fun z => Perm.sameCycle_apply_left]
  have hfd := h.flip_mem d hd
  have hgd := h.glue_mem d hd
  have hφ' {x : X} (hx : x ∈ S) (hne : x ≠ A.flip d) (hne' : x ≠ A.flip (A.glue d)) :
      φ x = {z | A.step.SameCycle x z} := by
    simp only [φ]
    rw [if_neg fun e => hne (h.eq_of_sameCycle _ hfd _ hx e).symm,
      if_neg fun e => hne' (h.eq_of_sameCycle _ (h.flip_mem _ hgd) _ hx e).symm]
  have hφ₁ {y : Z} (hy : ι y ∈ S) : φ (ι y) = {z | A.step.SameCycle (ι y) z} :=
    hφ' hy (fun e => (hB.notMem_range_iff _).2 (.inr (.inl e)) ⟨y, rfl⟩)
      fun e => (hB.notMem_range_iff _).2 (.inr (.inr (.inr e))) ⟨y, rfl⟩
  have hφ₂ : φ (A.flip d) = φ d := by
    rw [hφ' hd (A.flip_ne d).symm fun e => h.glue_ne_flip d hd
      (A.flip.injective (e.symm.trans (A.flip_flip d).symm))]
    simp only [φ]
    rw [if_pos (.refl _ _)]
  have hφ₃ : φ (A.flip (A.glue d)) = φ (A.glue d) := by
    rw [hφ' hgd (h.glue_ne_flip d hd) (A.flip_ne _).symm]
    simp only [φ]
    rw [if_neg fun e => A.glue_ne d
        (A.flip.injective (h.eq_of_sameCycle _ hfd _ (h.flip_mem _ hgd) e)).symm,
      if_pos (.refl _ _)]
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => hB.injective ?_, fun y hy e => ?_,
    fun x hx y hy e => hB.injective (h.eq_of_sameCycle _ hx _ hy ?_), fun y hy e => ?_⟩
  · exact (congrArg (· ∈ S) (hB.flip_apply y)).mpr (h.flip_mem _ hy)
  · exact (congrArg (· ∈ S) (hB.glue_apply y)).mpr (h.glue_mem _ hy)
  · rw [hB.glue_apply, hB.flip_apply, hB.flip_apply, hB.glue_apply, h.glue_flip _ hy]
  · exact h.glue_ne_flip _ hy (by rw [← hB.glue_apply, ← hB.flip_apply, e])
  · have := hB.apply_eq_of_sameCycle hφ hφ₂ hφ₃ e
    rw [hφ₁ hx, hφ₁ hy] at this
    exact this.ge (Perm.SameCycle.refl _ _)
  · refine h.vertex_ne _ hy ?_
    rw [← hB.flip_apply]
    exact hB.isEdgesDeletion.vertex_eq e

/-- Each of the edges can be removed. -/
theorem exists_isEdgeDeletion [Finite X] (hd : d ∈ S) : ∃ (Y : Type) (_ : Finite Y)
    (B : DartComplex Y) (ι : Y → X), A.IsEdgeDeletion B ι d ∧ B.HasRemovableEdges (ι ⁻¹' S) :=
  have hg := h.flip_mem _ (h.glue_mem d hd)
  have ⟨B, hB⟩ := IsRegularEdge.exists_isEdgeDeletion ⟨h.glue_flip d hd,
    fun e => A.flip_ne d (h.eq_of_sameCycle _ hd _ (h.flip_mem d hd) e).symm,
    fun e => h.glue_ne_flip d hd (A.flip.injective
      ((h.eq_of_sameCycle _ hd _ hg e).symm.trans (A.flip_flip d).symm)), h.vertex_ne d hd⟩
  ⟨_, inferInstance, B, _, hB, h.preimage hd hB⟩

/-- Some of the edges are removed one after the other, and the others can still be removed. -/
theorem exists_isEdgesDeletion [Finite X] {T : Set X} (hT : T ⊆ S) (hf : ∀ x ∈ T, A.flip x ∈ T)
    (hg : ∀ x ∈ T, A.glue x ∈ T) : ∃ (Y : Type) (B : DartComplex Y) (ι : Y → X),
      IsReduction A B ι ∧ A.IsEdgesDeletion B ι ∧ Set.range ι = Tᶜ ∧
      B.HasRemovableEdges (ι ⁻¹' S) := by
  induction hn : T.ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    obtain rfl | ⟨d, hd⟩ := T.eq_empty_or_nonempty
    · exact ⟨X, A, id, .refl A, ⟨injective_id, fun _ => .rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ hy => absurd ⟨_, rfl⟩ hy⟩, by simp, h⟩
    obtain ⟨Z, _, A₁, ι, h₁, h₂⟩ := h.exists_isEdgeDeletion (hT hd)
    have hcard : (ι ⁻¹' T).ncard < n := by
      rw [← hn, ← Set.ncard_image_of_injective _ h₁.injective]
      refine Set.ncard_lt_ncard ⟨Set.image_preimage_subset _ _, fun hS => ?_⟩ (Set.toFinite T)
      obtain ⟨y, -, hy⟩ := hS hd
      exact (h₁.notMem_range_iff d).2 (.inl rfl) ⟨y, hy⟩
    obtain ⟨Y, B, κ, hr, hB, hκ, hS⟩ := ih _ hcard h₂ (Set.preimage_mono hT)
      (fun y hy => (congrArg (· ∈ T) (h₁.flip_apply y)).mpr (hf _ hy))
      (fun y hy => (congrArg (· ∈ T) (h₁.glue_apply y)).mpr (hg _ hy)) rfl
    have hrange : Set.range (ι ∘ κ) = Tᶜ := by
      rw [Set.range_comp, hκ]
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · obtain ⟨y, rfl⟩ := not_not.1 (mt (h₁.notMem_range_iff x).1 (by
          rintro (rfl | rfl | rfl | rfl)
          exacts [hx hd, hx (hf _ hd), hx (hg _ hd), hx (hf _ (hg _ hd))]))
        exact ⟨y, hx, rfl⟩
    refine ⟨Y, B, _, .head (.edge h₁) hr, h₁.isEdgesDeletion.comp hB fun x hx => ?_, hrange, hS⟩
    rw [hrange] at hx ⊢
    exact fun hx' => h.step_notMem (hT (not_not.1 hx)) (hT hx')

/-- One more of the edges is removed. -/
theorem comp {Y Z : Type} {B : DartComplex Y} {C : DartComplex Z} {ι : Y → X} {κ : Z → Y} {d : Y}
    (hB : A.IsEdgesDeletion B ι) (hι : Sᶜ ⊆ Set.range ι) (hC : B.IsEdgeDeletion C κ d)
    (hd : ι d ∈ S) : A.IsEdgesDeletion C (ι ∘ κ) ∧ Sᶜ ⊆ Set.range (ι ∘ κ) := by
  have hr : Sᶜ ⊆ Set.range (ι ∘ κ) := fun x hx => by
    obtain ⟨y, rfl⟩ := hι hx
    obtain ⟨z, rfl⟩ := not_not.1 (mt (hC.notMem_range_iff y).1 (by
      rintro (rfl | rfl | rfl | rfl)
      · exact hx hd
      · exact hx (hB.flip_apply d ▸ h.flip_mem _ hd)
      · exact hx (hB.glue_apply d ▸ h.glue_mem _ hd)
      · exact hx (hB.flip_apply _ ▸ h.flip_mem _ (hB.glue_apply d ▸ h.glue_mem _ hd))))
    exact ⟨z, rfl⟩
  exact ⟨hB.comp hC.isEdgesDeletion fun x hx => hr (h.step_notMem (not_not.1 (mt (@hr x) hx))), hr⟩

end HasRemovableEdges

end TuraevViro.DartComplex
