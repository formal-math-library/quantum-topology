/-
The union of two boundary tangles, the first of which lies above the second.
-/
import Canon.Lemmas.Skein.StackAbove

/-!
# The union of a tangle and a tangle below it

If every point of a stated boundary tangle is higher than every point of a second one, their
union, each end keeping its label, is again a stated boundary tangle.

## Main result

* `Skein.StatedTangle.exists_union_of_forall_lt`: that union exists as a stated boundary tangle.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- When all points of `T₁` are higher than all points of `T₂`, the union of the two tangles,
with the labels of their ends, is a stated boundary tangle. -/
theorem StatedTangle.exists_union_of_forall_lt {X : Set S} {L : Type*}
    (T₁ T₂ : StatedTangle I X L) (h : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, q.2 < p.2) :
    ∃ U : StatedTangle I X L,
      U.1.1 = T₁.1.1 ∪ T₂.1.1 ∧ ∀ l, U.1.2 l = T₁.1.2 l ∪ T₂.1.2 l := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  rw [hB₁, hB₂] at h
  have hdisj : Disjoint (bandSystemSet c₁ a₁) (bandSystemSet c₂ a₂) :=
    disjoint_left.2 fun p hp hp' => lt_irrefl _ (h p hp p hp')
  have ht : IsTangleParam I X (Fin.append c₁ c₂) (Fin.append a₁ a₂) :=
    TangleStack.isTangleParam_append_of_ends ht₁ ht₂ hdisj fun p hp q hq _ _ _ => (h p hp q hq).ne'
  refine ⟨⟨(bandSystemSet (Fin.append c₁ c₂) (Fin.append a₁ a₂),
    bandEnds (Fin.append a₁ a₂) (Fin.append σ₁ σ₂)), _, _, _, _, _, ht, rfl, rfl⟩, ?_, fun l => ?_⟩
  · rw [hB₁, hB₂]
    exact TangleStack.bandSystemSet_append _ _ _ _
  · rw [he₁, he₂]
    exact TangleStack.bandEnds_append _ _ _ _ l

end Skein
