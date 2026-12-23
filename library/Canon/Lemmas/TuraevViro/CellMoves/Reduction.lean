/-
Several 2-cells of a combinatorial 3-manifold are removed one after the other.
-/
import Canon.Lemmas.TuraevViro.CellMoves.EdgeDeletion
import Canon.Lemmas.TuraevViro.CellMoves.FaceDeletion

/-!
# Chains of deletions

Deletions of 2-cells, edges and vertices lead from one complex of 3-cells to another one.  Here
2-cells are removed no two of which lie on one 3-cell, so that the order does not matter.

## Main definitions

* `TuraevViro.DartComplex.IsDeletion`, `TuraevViro.DartComplex.IsReduction`: a deletion, a chain of
  deletions.
* `TuraevViro.DartComplex.IsFacesDeletion`: several 2-cells are removed.
* `TuraevViro.DartComplex.HasRemovableFaces`: 2-cells that can be removed in any order.

## Main results

* `TuraevViro.DartComplex.HasRemovableFaces.exists_isFacesDeletion`: they can be removed one after
  the other.
-/

open Function Equiv CombinatorialMapB

namespace TuraevViro.DartComplex

/-- The cycles of a permutation inside another one. -/
theorem sameCycle_iff_of_semiconj {X Y : Type*} {σ : Perm X} {τ : Perm Y} {ι : Y → X}
    (hι : Injective ι) (h : ∀ y, ι (τ y) = σ (ι y)) {x y : Y} :
    τ.SameCycle x y ↔ σ.SameCycle (ι x) (ι y) := by
  have key (i : ℤ) : ι ((τ ^ i) x) = (σ ^ i) (ι x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one, Perm.mul_apply, h, ih,
        Perm.mul_apply]
    | pred i ih =>
      refine σ.injective ?_
      rw [← h, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_one_add, ← zpow_one_add, add_sub_cancel,
        ih]
  exact exists_congr fun i => by rw [← key, hι.eq_iff]

/-- The complex `B` is the complex `A` without a 2-cell, an edge or a vertex. -/
inductive IsDeletion {X Y : Type} (A : DartComplex X) (B : DartComplex Y) (ι : Y → X) : Prop
  | face {d : X} : A.IsFaceDeletion B ι d → IsDeletion A B ι
  | edge {d : X} : A.IsEdgeDeletion B ι d → IsDeletion A B ι
  | vertex {d : X} : A.IsVertexDeletion B ι d → IsDeletion A B ι

/-- A chain of deletions. -/
inductive IsReduction : ∀ {X Y : Type}, DartComplex X → DartComplex Y → (Y → X) → Prop
  | refl {X : Type} (A : DartComplex X) : IsReduction A A id
  | head {X Y Z : Type} {A : DartComplex X} {B : DartComplex Y} {C : DartComplex Z} {ι : Y → X}
      {κ : Z → Y} : A.IsDeletion B ι → IsReduction B C κ → IsReduction A C (ι ∘ κ)

theorem IsReduction.trans {X Y Z : Type} {A : DartComplex X} {B : DartComplex Y} {C : DartComplex Z}
    {ι : Y → X} {κ : Z → Y} (h : IsReduction A B ι) (h' : IsReduction B C κ) :
    IsReduction A C (ι ∘ κ) := by
  induction h with
  | refl A => exact h'
  | head h _ ih => exact (IsReduction.head h (ih h') :)

/-- The complex `B` is the complex `A` without some 2-cells, no two of which are neighbours on one
3-cell. -/
structure IsFacesDeletion {X Y : Type} (A : DartComplex X) (B : DartComplex Y) (ι : Y → X) :
    Prop where
  injective : Injective ι
  mem_outer_iff : ∀ y, ι y ∈ A.outer ↔ y ∈ B.outer
  glue_apply : ∀ y, ι (B.glue y) = A.glue (ι y)
  step_apply : ∀ y, ι (B.step y) = A.step (ι y)
  flip_apply : ∀ y, A.flip (ι y) ∈ Set.range ι → ι (B.flip y) = A.flip (ι y)
  flip_apply_of_notMem : ∀ y, A.flip (ι y) ∉ Set.range ι →
    ι (B.flip y) = A.flip (A.glue (A.flip (ι y)))

section FaceDeletion

variable {X Y Z : Type} {A : DartComplex X} {B : DartComplex Y} {C : DartComplex Z} {ι : Y → X}
  {κ : Z → Y} {d : X}

theorem IsFaceDeletion.isFacesDeletion (h : A.IsFaceDeletion B ι d) : A.IsFacesDeletion B ι :=
  ⟨h.injective, h.mem_outer_iff, h.glue_apply, h.step_apply, h.flip_apply, h.flip_apply_of_notMem⟩

/-- A function of the 3-cells that does not tell apart the two at the removed 2-cell. -/
theorem IsFaceDeletion.apply_eq_of_cell_eq (h : A.IsFaceDeletion B ι d) {β : Type*}
    {φ : A.Cell → β} (hφ : φ (A.cell (A.glue d)) = φ (A.cell d)) {x y : Y}
    (e : B.cell x = B.cell y) : φ (A.cell (ι x)) = φ (A.cell (ι y)) := by
  refine DartComplex.apply_eq_of_cell_eq (φ := fun x => φ (A.cell (ι x))) (fun x => ?_)
    (fun x => by rw [h.step_apply, A.cell_step]) e
  by_cases hx : A.flip (ι x) ∈ Set.range ι
  · rw [h.flip_apply x hx, A.cell_flip]
  · rw [h.flip_apply_of_notMem x hx, A.cell_flip, ← A.cell_flip (ι x)]
    rcases h.sameCycle_of_notMem hx with hx | hx <;>
      rw [← eq_of_sameCycle A.cell_step hx, ← eq_of_sameCycle A.cell_step (sameCycle_glue hx)]
    exacts [hφ, (congrArg (fun y => φ (A.cell y)) (A.glue_glue d)).trans hφ.symm]

namespace IsFacesDeletion

variable (h : A.IsFacesDeletion B ι)
include h

theorem sameCycle_iff {x y : Y} : B.step.SameCycle x y ↔ A.step.SameCycle (ι x) (ι y) :=
  sameCycle_iff_of_semiconj h.injective h.step_apply

theorem turn_apply (x : Y) : ι (B.turn x) = A.turn (ι x) :=
  (h.step_apply _).trans (congrArg _ (h.glue_apply x))

theorem vertex_eq {x y : Y} (e : B.vertex x = B.vertex y) : A.vertex (ι x) = A.vertex (ι y) := by
  refine apply_eq_of_vertex_eq (φ := fun x => A.vertex (ι x))
    (fun x => by rw [h.turn_apply, A.vertex_turn]) (fun x => ?_) e
  by_cases hx : A.flip (ι (B.glue x)) ∈ Set.range ι
  · rw [show ι (B.around x) = A.around (ι x) from
      (h.flip_apply _ hx).trans (congrArg _ (h.glue_apply x)), A.vertex_around]
  · rw [show ι (B.around x) = A.around (A.around (ι x)) from (h.flip_apply_of_notMem _ hx).trans
      (congrArg (fun y => A.flip (A.glue (A.flip y))) (h.glue_apply x)), A.vertex_around,
      A.vertex_around]

theorem edge_eq {x y : Y} (e : B.edge x = B.edge y) : A.edge (ι x) = A.edge (ι y) := by
  refine apply_eq_of_edge_eq (φ := fun x => A.edge (ι x)) (fun x => ?_)
    (fun x => by rw [h.glue_apply, A.edge_glue]) e
  by_cases hx : A.flip (ι x) ∈ Set.range ι
  · rw [h.flip_apply x hx, A.edge_flip]
  · rw [h.flip_apply_of_notMem x hx, A.edge_flip, A.edge_glue, A.edge_flip]

/-- Two steps of removing 2-cells are one. -/
theorem comp (h' : B.IsFacesDeletion C κ)
    (hflip : ∀ x ∉ Set.range (ι ∘ κ), A.flip x ∈ Set.range (ι ∘ κ)) :
    A.IsFacesDeletion C (ι ∘ κ) := by
  refine ⟨h.injective.comp h'.injective, fun y => (h.mem_outer_iff _).trans (h'.mem_outer_iff y),
    fun y => (congrArg _ (h'.glue_apply y)).trans (h.glue_apply _),
    fun y => (congrArg _ (h'.step_apply y)).trans (h.step_apply _), fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz⟩ := hy
    have hz' : B.flip (κ y) = κ z := h.injective ((h.flip_apply _ ⟨κ z, hz⟩).trans hz.symm)
    exact (congrArg _ ((h'.flip_apply y ⟨z, hz'.symm⟩).trans hz')).trans hz
  · have hg {x : X} (hx : x ∉ Set.range (ι ∘ κ)) : A.glue x ∉ Set.range (ι ∘ κ) := by
      rintro ⟨z, hz⟩
      refine hx ⟨C.glue z, ?_⟩
      rw [comp_apply, h'.glue_apply, h.glue_apply]
      exact (congrArg _ hz).trans (A.glue_glue x)
    obtain ⟨z, hz⟩ := hflip _ (hg hy)
    by_cases hy₁ : A.flip (ι (κ y)) ∈ Set.range ι
    · have h₅ := h.flip_apply _ hy₁
      have h₆ := h'.flip_apply_of_notMem y fun ⟨z, hz⟩ => hy ⟨z, (congrArg ι hz).trans h₅⟩
      have h₇ : ι (B.glue (B.flip (κ y))) = A.glue (A.flip (ι (κ y))) := by rw [h.glue_apply, h₅]
      refine (congrArg _ h₆).trans ((h.flip_apply _ ?_).trans (congrArg _ h₇))
      rw [h₇]
      exact ⟨κ z, hz⟩
    · have h₅ := h.flip_apply_of_notMem _ hy₁
      exact (congrArg _ (h'.flip_apply y ⟨z, h.injective (hz.trans h₅.symm)⟩)).trans h₅

end IsFacesDeletion

end FaceDeletion

/-- The set `S` consists of the darts of 2-cells that can be removed in any order: they are regular
and lie between different 3-cells inside, and no 3-cell has two of them. -/
structure HasRemovableFaces {X : Type} (A : DartComplex X) (S : Set X) : Prop where
  glue_mem : ∀ x ∈ S, A.glue x ∈ S
  step_mem_iff : ∀ x, A.step x ∈ S ↔ x ∈ S
  notMem_outer : ∀ x ∈ S, x ∉ A.outer
  cell_ne : ∀ x ∈ S, A.cell (A.glue x) ≠ A.cell x
  sameCycle : ∀ x ∈ S, ∀ y ∈ S, A.cell x = A.cell y → A.step.SameCycle x y
  vertex_injOn : ∀ x ∈ S, Set.InjOn A.vertex {y | A.step.SameCycle x y}
  edge_injOn : ∀ x ∈ S, Set.InjOn A.edge {y | A.step.SameCycle x y}

namespace HasRemovableFaces

variable {X : Type} {A : DartComplex X} {S : Set X} {d : X} (h : A.HasRemovableFaces S)
include h

theorem flip_notMem (hd : d ∈ S) : A.flip d ∉ S := fun hd' =>
  A.flip_ne d (h.edge_injOn d hd (h.sameCycle d hd _ hd' (A.cell_flip d).symm) (.refl _ _)
    (A.edge_flip d))

/-- When one of the 2-cells has been removed, the others can still be removed. -/
theorem preimage {Z : Type} {B : DartComplex Z} {ι : Z → X} (hd : d ∈ S)
    (hB : A.IsFaceDeletion B ι d) : B.HasRemovableFaces (ι ⁻¹' S) := by
  -- the two 3-cells at the removed 2-cell have no other removed 2-cells
  classical
  let φ : A.Cell → A.Cell := fun p => if p = A.cell (A.glue d) then A.cell d else p
  have hφ : φ (A.cell (A.glue d)) = φ (A.cell d) :=
    (if_pos rfl).trans (if_neg (h.cell_ne d hd).symm).symm
  have hφ' {y : Z} (hy : ι y ∈ S) : φ (A.cell (ι y)) = A.cell (ι y) :=
    if_neg fun e => ((hB.mem_range_iff _).1 ⟨y, rfl⟩).2
      (h.sameCycle _ (h.glue_mem d hd) _ hy e.symm)
  have hf := hB.isFacesDeletion
  have hg (y : Z) (hy : ι y ∈ S) : ι (B.glue y) ∈ S := by
    rw [hB.glue_apply]
    exact h.glue_mem _ hy
  refine ⟨hg, fun y => ?_, fun y hy hy' => h.notMem_outer _ hy ((hB.mem_outer_iff y).2 hy'),
    fun y hy e => h.cell_ne _ hy ?_,
    fun x hx y hy e => hf.sameCycle_iff.2 (h.sameCycle _ hx _ hy ?_),
    fun x hx y hy z hz e => hB.injective
      (h.vertex_injOn _ hx (hf.sameCycle_iff.1 hy) (hf.sameCycle_iff.1 hz) (hf.vertex_eq e)),
    fun x hx y hy z hz e => hB.injective
      (h.edge_injOn _ hx (hf.sameCycle_iff.1 hy) (hf.sameCycle_iff.1 hz) (hf.edge_eq e))⟩
  · rw [Set.mem_preimage, hB.step_apply, h.step_mem_iff, Set.mem_preimage]
  · have := hB.apply_eq_of_cell_eq hφ e
    rwa [hφ' hy, hφ' (hg y hy), hB.glue_apply] at this
  · have := hB.apply_eq_of_cell_eq hφ e
    rwa [hφ' hx, hφ' hy] at this

/-- Each of the 2-cells can be removed. -/
theorem exists_isFaceDeletion [Finite X] (hd : d ∈ S) : ∃ (Y : Type) (_ : Finite Y)
    (B : DartComplex Y) (ι : Y → X), A.IsFaceDeletion B ι d ∧ B.HasRemovableFaces (ι ⁻¹' S) :=
  have ⟨B, hB⟩ := IsRegularFace.exists_isFaceDeletion ⟨h.notMem_outer d hd,
    h.notMem_outer _ (h.glue_mem d hd), h.cell_ne d hd, h.vertex_injOn d hd, h.edge_injOn d hd⟩
  ⟨_, inferInstance, B, _, hB, h.preimage hd hB⟩

/-- The 2-cells can be removed one after the other. -/
theorem exists_isFacesDeletion [Finite X] : ∃ (Y : Type) (B : DartComplex Y) (ι : Y → X),
    IsReduction A B ι ∧ A.IsFacesDeletion B ι ∧ Set.range ι = Sᶜ := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    obtain rfl | ⟨d, hd⟩ := S.eq_empty_or_nonempty
    · exact ⟨X, A, id, .refl A, ⟨injective_id, fun _ => .rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun y hy => absurd ⟨_, rfl⟩ hy⟩, by simp⟩
    obtain ⟨Z, _, A₁, ι, h₁, h₂⟩ := h.exists_isFaceDeletion hd
    have hcard : (ι ⁻¹' S).ncard < n := by
      rw [← hn, ← Set.ncard_image_of_injective _ h₁.injective]
      refine Set.ncard_lt_ncard ⟨Set.image_preimage_subset _ _, fun hS => ?_⟩ (Set.toFinite S)
      obtain ⟨y, -, rfl⟩ := hS hd
      exact ((h₁.mem_range_iff _).1 ⟨y, rfl⟩).1 (.refl _ _)
    obtain ⟨Y, B, κ, hr, hB, hκ⟩ := ih _ hcard h₂ rfl
    have hrange : Set.range (ι ∘ κ) = Sᶜ := by
      have hS {x y : X} (e : A.step.SameCycle x y) : x ∈ S ↔ y ∈ S :=
        iff_of_eq (eq_of_sameCycle (o := (· ∈ S)) (fun x => propext (h.step_mem_iff x)) e)
      rw [Set.range_comp, hκ]
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · obtain ⟨y, rfl⟩ := not_not.1 (mt (h₁.sameCycle_of_notMem (x := x)) fun e => hx
          (e.elim (fun e => (hS e).1 hd) fun e => (hS e).1 (h.glue_mem d hd)))
        exact ⟨y, hx, rfl⟩
    refine ⟨Y, B, _, .head (.face h₁) hr, h₁.isFacesDeletion.comp hB fun x hx => ?_, hrange⟩
    rw [hrange] at hx ⊢
    exact h.flip_notMem (not_not.1 hx)

end HasRemovableFaces

end TuraevViro.DartComplex
