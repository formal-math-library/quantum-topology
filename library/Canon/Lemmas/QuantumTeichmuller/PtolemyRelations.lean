import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface

/-!
# The relations of the Ptolemy groupoid occur

On a surface all whose edges are inner an edge can be flipped exactly when it is not the inner
edge of a self-folded triangle, two flips at edges with no corner between them close up to a
square, and two with exactly one to a pentagon.

## Main results

* `FareySet.IdealTriangulation.existsUnique_isFlip_iff`: which edges can be flipped.
* `FareySet.IdealTriangulation.exists_flip_square`,
  `FareySet.IdealTriangulation.exists_flip_pentagon`: the configurations.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T : IdealTriangulation G p cusp ι} {i j : ι}

/-- An edge that is the inner edge of a self-folded triangle cannot be flipped. -/
theorem IsFoldedEdge.not_isFlip (h : T.IsFoldedEdge i) (T' : IdealTriangulation G p cusp ι) :
    ¬ T.IsFlip T' i := fun hf =>
  isFoldedEdge_iff.mp h (cornerCount_self_of_isFlip hf)

/-- An inner edge can be flipped, and in one way, exactly when it is not folded. -/
theorem existsUnique_isFlip_iff (hin : T.IsInnerEdge i) :
    ¬ T.IsFoldedEdge i ↔ ∃! T', T.IsFlip T' i := by
  have := T.isFareyAction
  refine ⟨fun h => ?_, fun ⟨T', hT', _⟩ h => h.not_isFlip T' hT'⟩
  obtain ⟨T', hT'⟩ := T.exists_isFlip_of_isInnerEdge hin
    (not_not.mp fun e => h (isFoldedEdge_iff.mpr e))
  exact ⟨T', hT', fun U hU => hU.unique hT'⟩

/-- Flips exist in the diagonals of squares none of whose sides is the diagonal. -/
theorem exists_isFlip_of_square [IsFareyAction G C] :
    ∀ (U : IdealTriangulation G p cusp ι) (k : ι) (v₁ v₂ v₃ v₄ : C),
      U.IsLiftedSquare v₁ v₂ v₃ v₄ → U.label s(v₂, v₄) = some k →
      U.label s(v₁, v₂) ≠ some k → U.label s(v₂, v₃) ≠ some k → U.label s(v₃, v₄) ≠ some k →
      U.label s(v₄, v₁) ≠ some k → ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k :=
  fun _ _ _ _ _ _ hq hk h₁ h₂ h₃ h₄ => (hq.exists_isFlip hk h₁ h₂ h₃ h₄).imp fun _ h => h.1

/-- Flips at two edges with no corner between them close up to a square. -/
theorem exists_flip_square (hin : ∀ k, T.IsInnerEdge k) (hij : i ≠ j) (hi : ¬ T.IsFoldedEdge i)
    (hj : ¬ T.IsFoldedEdge j) (h : T.cornerCount i j = 0) (h' : T.cornerCount j i = 0) :
    ∃ T₁ T₂ T₃, T.IsFlip T₁ i ∧ T₁.IsFlip T₃ j ∧ T.IsFlip T₂ j ∧ T₂.IsFlip T₃ i := by
  have := T.isFareyAction
  obtain ⟨T₁, h₁, -⟩ := (existsUnique_isFlip_iff (hin i)).mp hi
  obtain ⟨T₂, h₂, -⟩ := (existsUnique_isFlip_iff (hin j)).mp hj
  obtain ⟨T₃, h₂₃, h₁₃⟩ :=
    IsFlip.exists_isFlip_of_cornerCount_eq_zero exists_isFlip_of_square h₁ h₂ hij h h'
  exact ⟨T₁, T₂, T₃, h₁, h₁₃, h₂, h₂₃⟩

/-- Flips at two edges with one corner between them close up to a pentagon. -/
theorem exists_flip_pentagon [DecidableEq ι] (hin : ∀ k, T.IsInnerEdge k) (hij : i ≠ j)
    (hi : ¬ T.IsFoldedEdge i) (hj : ¬ T.IsFoldedEdge j)
    (h : T.cornerCount i j + T.cornerCount j i = 1) :
    ∃ T₁ T₂ T₃ T₄, T.IsFlip T₁ i ∧ T₁.IsFlip T₂ j ∧ T₂.IsFlip T₃ i ∧ T₃.IsFlip T₄ j ∧
      T₄.IsFlip (T.reindex (Equiv.swap i j).symm) i := by
  have := T.isFareyAction
  obtain ⟨T₁, h₁, -⟩ := (existsUnique_isFlip_iff (hin i)).mp hi
  obtain ⟨T₅, h₅, -⟩ := (existsUnique_isFlip_iff (hin j)).mp hj
  obtain ⟨T₂, U, h₁₂, h₅U, hU⟩ :=
    IsFlip.exists_isFlip_of_cornerCount_add_eq_one exists_isFlip_of_square h₁ h₅ hij h
  have h₃ := h₅U.symm.reindex (Equiv.swap i j)
  have h₄ := h₅.symm.reindex (Equiv.swap i j)
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at h₃
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h₄
  refine ⟨T₁, T₂, _, _, h₁, h₁₂, hU, h₃, ?_⟩
  rw [Equiv.symm_swap]
  exact h₄

end IdealTriangulation

end FareySet
