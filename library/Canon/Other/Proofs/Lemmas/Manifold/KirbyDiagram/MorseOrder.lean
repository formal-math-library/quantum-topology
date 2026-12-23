import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush

/-!
# Morse functions ordered for a handle picture of a closed four-manifold

A Morse function on a closed four-manifold with a gradient-like field whose flow has one source and
one sink, the values of the other critical points being ordered by the index across two levels.

## Main definitions

* `IsHandleOrder f X φ a b`: such a function, field, flow and pair of levels.

## Main results

* `IsHandleOrder.neg`: turned upside down it is another one.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A Morse function with a gradient-like field and its flow: one zero of index zero and one of
index four, index at most one below `a`, index two between `a` and `b`, index at least three above
`b`, distinct critical values, and the branches of the saddles of indices one and three end at the
extrema. -/
structure IsHandleOrder (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M)
    (a b : ℝ) : Prop where
  /-- The function is Morse. -/
  isMorse : IsMorseFunction (𝓡 4) f
  /-- The field is gradient-like. -/
  isGradientLike : IsGradientLike f X
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The levels are ordered. -/
  lt : a < b
  /-- Distinct critical points have distinct values. -/
  injOn_criticalPoints : InjOn f {p | IsCriticalPoint (𝓡 4) f p}
  /-- Index at most one below `a`. -/
  index_low : ∀ p i, IsLinearZero X p i → i ≤ 1 → f p < a
  /-- Index two between the levels. -/
  index_middle : ∀ p, IsLinearZero X p 2 → f p ∈ Ioo a b
  /-- Index at least three above `b`. -/
  index_high : ∀ p i, IsLinearZero X p i → 3 ≤ i → b < f p
  /-- One minimum. -/
  existsUnique_source : ∃! p, IsLinearZero X p 0
  /-- One maximum. -/
  existsUnique_sink : ∃! p, IsLinearZero X p 4
  /-- The branches into saddles of index one come from the minimum. -/
  branch_low : ∀ x q, IsLinearZero X q 1 → x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
    ∃ p, IsLinearZero X p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)
  /-- The branches out of saddles of index three go to the maximum. -/
  branch_high : ∀ x q, IsLinearZero X q 3 → x ≠ q → Tendsto (fun t => φ t x) atBot (𝓝 q) →
    ∃ p, IsLinearZero X p 4 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p)

namespace IsHandleOrder

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {a b : ℝ}

/-- Reversing the function, the field and the flow gives a handle order with the levels negated. -/
theorem neg (h : IsHandleOrder f X φ a b) :
    IsHandleOrder (fun x => -f x) (fun x => -X x) (fun t => φ (-t)) (-b) (-a) := by
  have hz : ∀ {p i}, IsLinearZero (fun x => -X x) p i → IsLinearZero X p (4 - i) ∧ i ≤ 4 :=
    fun {p i} hp => ⟨by simpa using hp.neg, hp.1⟩
  refine ⟨h.isMorse.neg, h.isGradientLike.neg, h.isFlow.reverse, neg_lt_neg h.lt,
    fun u hu v hv e => h.injOn_criticalPoints (isCriticalPoint_neg_iff.1 hu)
      (isCriticalPoint_neg_iff.1 hv) (neg_injective e),
    fun p i hp hi => neg_lt_neg (h.index_high p _ (hz hp).1 (by omega)),
    fun p hp => ?_, fun p i hp hi => neg_lt_neg (h.index_low p _ (hz hp).1 ?_), ?_, ?_,
    fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩
  · obtain ⟨h1, h2⟩ := h.index_middle p (hz hp).1
    exact ⟨neg_lt_neg h2, neg_lt_neg h1⟩
  · have := (hz hp).2
    omega
  · obtain ⟨p, hp, hu⟩ := h.existsUnique_sink
    exact ⟨p, hp.neg, fun y hy => hu y (hz hy).1⟩
  · obtain ⟨p, hp, hu⟩ := h.existsUnique_source
    exact ⟨p, hp.neg, fun y hy => hu y (hz hy).1⟩
  · obtain ⟨p, hp, hb⟩ := h.branch_high x q (hz hq).1 hne
      (by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop)
    exact ⟨p, hp.neg, hb.comp tendsto_neg_atBot_atTop⟩
  · obtain ⟨p, hp, hb⟩ := h.branch_low x q (hz hq).1 hne
      (by simpa [Function.comp_def] using hlim.comp tendsto_neg_atTop_atBot)
    exact ⟨p, hp.neg, hb.comp tendsto_neg_atTop_atBot⟩

end IsHandleOrder

end Canon
