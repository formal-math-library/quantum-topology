/-
A chain of deletions inside a cobordism is a chain of moves.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Deletion
import Canon.Lemmas.TuraevViro.CellMoves.Erasure
import Canon.Lemmas.TuraevViro.CellMoves.Reduction

/-!
# Chains of moves inside a cobordism

## Main results

* `TuraevViro.DartComplex.IsReduction.exists_finer`: cells that are added inside a cobordism, one
  after the other, make a cobordism from which moves of Balsam and Kirillov lead back.
* `TuraevViro.DartComplex.IsReduction.exists_coarser`: cells can be removed inside a cobordism.
-/

namespace TuraevViro

open Function Equiv CombinatorialMapB

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂} {X Y : Type} {A : DartComplex X} {B : DartComplex Y}
  {ι : Y → X} {κ : (Σ p, W.manifold.Dart p) → Y} {out : D₁ ⊕ D₂ → Y}

theorem CombinatorialCobordism.HasDarts.step_out (h : W.HasDarts B κ out) (y : D₁ ⊕ D₂) :
    B.step (out (Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)) = out y := by
  have h₁ : (W.side (Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)).1 =
      W.manifold.toCellGluing.step (W.side y).1 := by
    cases y
    exacts [W.step_inl _, W.step_inr _]
  rw [← h.glue_side, h₁, h.step_apply, B.step_glue_step, h.glue_side]

namespace DartComplex

section Deletion

variable (h : A.IsDeletion B ι)
include h

theorem IsDeletion.injective : Injective ι := by
  cases h with
  | face h => exact h.injective
  | edge h => exact h.injective
  | vertex h => exact h.injective

theorem IsDeletion.mem_outer_iff (y : Y) : ι y ∈ A.outer ↔ y ∈ B.outer := by
  cases h with
  | face h => exact h.mem_outer_iff y
  | edge h => exact h.mem_outer_iff y
  | vertex h => exact h.mem_outer_iff y

theorem IsDeletion.flip_apply {y : Y} (hy : A.flip (ι y) ∈ Set.range ι) :
    ι (B.flip y) = A.flip (ι y) := by
  cases h with
  | face h => exact h.flip_apply y hy
  | edge h => exact h.flip_apply y
  | vertex h => exact h.flip_apply y hy

theorem IsDeletion.step_apply {y : Y} (hy : A.flip (ι y) ∈ Set.range ι)
    (hy' : A.step (ι y) ∈ Set.range ι) : ι (B.step y) = A.step (ι y) := by
  cases h with
  | face h => exact h.step_apply y
  | edge h => exact h.step_apply y hy'
  | vertex h =>
    exact A.rot.injective (by rw [← h.rot_apply, B.rot_step, h.flip_apply y hy, A.rot_step])

theorem IsDeletion.isManifold_iff [Finite X] [Finite Y] : A.IsManifold ↔ B.IsManifold := by
  cases h with
  | face h => exact h.isManifold_iff
  | edge h => exact h.isManifold_iff
  | vertex h => exact h.isManifold_iff

end Deletion

section Reduction

variable (h : IsReduction A B ι)
include h

theorem IsReduction.injective : Injective ι := by
  induction h with
  | refl A => exact injective_id
  | head h _ ih => exact h.injective.comp ih

theorem IsReduction.mem_outer_iff (y : Y) : ι y ∈ A.outer ↔ y ∈ B.outer := by
  induction h with
  | refl A => rfl
  | head h _ ih => exact (h.mem_outer_iff _).trans (ih y)

/-- A manifold stays a manifold. -/
theorem IsReduction.isManifold_iff [Finite X] [Finite Y] : A.IsManifold ↔ B.IsManifold := by
  induction h generalizing ‹Finite X› ‹Finite Y› with
  | refl A => rfl
  | head h _ ih =>
    have := Finite.of_injective _ h.injective
    exact h.isManifold_iff.trans ih

variable (hr : A.outer ⊆ Set.range ι)
include hr

/-- The surface outside stays. -/
theorem IsReduction.flip_step_apply {y : Y} (hy : y ∈ B.outer) :
    ι (B.flip y) = A.flip (ι y) ∧ ι (B.step y) = A.step (ι y) := by
  induction h with
  | refl A => exact ⟨rfl, rfl⟩
  | @head X Y Z A B C ι κ h h' ih =>
    obtain ⟨hf, hs⟩ := ih (fun x hx => by
      obtain ⟨z, hz⟩ := hr ((h.mem_outer_iff x).2 hx)
      exact ⟨z, h.injective hz⟩) hy
    have hy' := (h.mem_outer_iff _).2 ((h'.mem_outer_iff _).2 hy)
    have hf' := Set.range_comp_subset_range _ _ (hr ((A.flip_mem_iff _).2 hy'))
    exact ⟨(congrArg ι hf).trans (h.flip_apply hf'), (congrArg ι hs).trans (h.step_apply hf'
      (Set.range_comp_subset_range _ _ (hr ((A.step_mem_iff _).2 hy'))))⟩

theorem IsReduction.range_comp_eq_iff {Z : Type} {out : Z → Y} :
    Set.range (ι ∘ out) = A.outer ↔ Set.range out = B.outer := by
  have hO : ι '' B.outer = A.outer := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h.mem_outer_iff y).2 hy
    · intro hx
      obtain ⟨y, rfl⟩ := hr hx
      exact ⟨y, (h.mem_outer_iff y).1 hx, rfl⟩
  rw [Set.range_comp, ← hO, h.injective.image_injective.eq_iff]

end Reduction

/-- **Cells that are added inside a cobordism**, one after the other, make a cobordism from which
moves of Balsam and Kirillov lead back. -/
theorem IsReduction.exists_finer [Finite X] (h : IsReduction A B ι) (hr : A.outer ⊆ Set.range ι)
    (hW : W.HasDarts B κ out) :
    ∃ (W' : CombinatorialCobordism N₁ N₂) (κ' : (Σ p, W'.manifold.Dart p) → X),
      W'.HasDarts A κ' (ι ∘ out) ∧ Relation.ReflTransGen CombinatorialCobordism.IsErasure W' W := by
  induction h generalizing ‹Finite X› with
  | refl A => exact ⟨W, κ, hW, .refl⟩
  | @head X Y Z A B C ι κ₀ h h' ih =>
    have := Finite.of_injective _ h.injective
    have := Finite.of_injective _ h'.injective
    have hh := IsReduction.head h h'
    obtain ⟨W₁, κ₁, h₁, hW₁⟩ := ih (fun x hx => by
      obtain ⟨z, hz⟩ := hr ((h.mem_outer_iff x).2 hx)
      exact ⟨z, h.injective hz⟩) hW
    have hout (y : D₁ ⊕ D₂) : out y ∈ C.outer := hW.range_out ▸ ⟨y, rfl⟩
    obtain ⟨W₂, κ₂, h₂⟩ := (hh.isManifold_iff.2 hW.isManifold).exists_hasDarts
      (hh.injective.comp hW.out_injective) ((hh.range_comp_eq_iff hr).2 hW.range_out) (fun y => by
        rw [comp_apply (g := out), ← (hh.flip_step_apply hr (hout y)).1, hW.flip_out]
        rfl) fun y => by
        rw [comp_apply (g := out), ← (hh.flip_step_apply hr (hout _)).2, hW.step_out]
        rfl
    refine ⟨W₂, κ₂, h₂, hW₁.head ?_⟩
    cases h with
    | face h => exact h.isErasure h₂ h₁ fun _ => rfl
    | edge h => exact h.isErasure h₂ h₁ fun _ => rfl
    | vertex h => exact h.isErasure h₂ h₁ fun _ => rfl

/-- Cells can be removed inside a cobordism. -/
theorem IsReduction.exists_coarser [Finite X] (h : IsReduction A B ι) (hr : A.outer ⊆ Set.range ι)
    {κ : (Σ p, W.manifold.Dart p) → X} {out : D₁ ⊕ D₂ → X} (hW : W.HasDarts A κ out) :
    ∃ (W' : CombinatorialCobordism N₁ N₂) (κ' : (Σ p, W'.manifold.Dart p) → Y)
      (out' : D₁ ⊕ D₂ → Y), W'.HasDarts B κ' out' ∧ ι ∘ out' = out := by
  have := Finite.of_injective _ h.injective
  choose out' hout' using fun y => hr (hW.range_out ▸ ⟨y, rfl⟩ : out y ∈ A.outer)
  have hout : ι ∘ out' = out := funext hout'
  have hO (y : D₁ ⊕ D₂) : out' y ∈ B.outer :=
    (h.mem_outer_iff _).1 (hout' y ▸ hW.range_out ▸ ⟨y, rfl⟩)
  obtain ⟨W', κ', h'⟩ := (h.isManifold_iff.1 hW.isManifold).exists_hasDarts (out := out')
    (fun y z e => hW.out_injective (by rw [← hout', ← hout', e]))
    ((h.range_comp_eq_iff hr).1 (by rw [hout, hW.range_out]))
    (fun y => h.injective (by rw [(h.flip_step_apply hr (hO y)).1, hout', hW.flip_out, hout']))
    fun y => h.injective (by rw [(h.flip_step_apply hr (hO _)).2, hout', hW.step_out, hout'])
  exact ⟨W', κ', out', h', hout⟩

end DartComplex

end TuraevViro
