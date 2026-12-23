/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Products of stated tangles at different heights

The product of the classes of two stated tangles, one above the other, is the class of their union.

## Main statements

* `Skein.StatedTangle.stack_isotopic_of_above`: the union is isotopic to the stack.
* `Skein.statedSkeinAlgebra_mul_eq_iff`: the product of the stated skein algebra.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- A stated tangle that is the union of two stated tangles, the first above the second, is isotopic
to their stack. -/
theorem StatedTangle.stack_isotopic_of_above {T₁ T₂ T : StatedTangle I X L}
    (h : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, q.2 < p.2)
    (hT : T.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l)) : (T₁.stack T₂).IsotopicB T := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  obtain ⟨hs, ht⟩ := TangleStack.layers_deformation (H₁ := Height.unitUp) (H₂ := Height.unitDown)
    (TangleStack.isSmoothBandDeformation_const ht₁.1) (fun _ _ => ht₁)
    (TangleStack.isSmoothBandDeformation_const ht₂.1) (fun _ _ => ht₂)
    Height.contDiff_unitUp Height.deriv_unitUp_pos Height.contDiff_unitDown
    Height.deriv_unitDown_pos fun u _ p hp q hq =>
      (Height.mix_lt ((Height.down_neg q.2).trans (Height.up_pos p.2))
        (h p (hB₁ ▸ hp) q (hB₂ ▸ hq)) u).ne'
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂, hs, ht, ?_, ?_⟩
  · have h₁ : Height.unitUp 0 = Height.up := funext Height.unitUp_zero
    have h₂ : Height.unitDown 0 = Height.down := funext Height.unitDown_zero
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, h₁, h₂, ← hB₁,
        ← hB₂, StatedTangle.stack]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, h₁, h₂, ← he₁, ← he₂,
        StatedTangle.stack]
  · have h₁ : Height.unitUp 1 = id := funext Height.unitUp_one
    have h₂ : Height.unitDown 1 = id := funext Height.unitDown_one
    rw [hT]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, h₁, h₂, ← hB₁,
        ← hB₂, Prod.map_id, image_id]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, h₁, h₂, ← he₁, ← he₂,
        Prod.map_id, image_id]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The product of the stated skein algebra.**  It is the only bilinear product on the stated
skein module for which the product of the classes of two stated tangles, every point of the first
higher than every point of the second, is the class of their union, each end keeping its state. -/
theorem statedSkeinAlgebra_mul_eq_iff (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
    (r : Rˣ)
    (m : statedSkeinAlgebra o R r →ₗ[R] statedSkeinAlgebra o R r →ₗ[R] statedSkeinAlgebra o R r) :
    (∀ x y, m x y = x * y) ↔ ∀ T₁ T₂ T : StatedSurfaceTangle I S,
      (∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, q.2 < p.2) →
      T.1 = (T₁.1.1 ∪ T₂.1.1, fun l => T₁.1.2 l ∪ T₂.1.2 l) →
      m (StatedSkein.mk o R r T₁) (StatedSkein.mk o R r T₂) = StatedSkein.mk o R r T := by
  refine ⟨fun hm T₁ T₂ T h hT => ?_, fun hm => ?_⟩
  · rw [hm]
    exact (StatedSkein.mk_mul_mk o R r T₁ T₂).trans
      (StatedSkein.mk_eq_of_isotopic (StatedTangle.stack_isotopic_of_above h hT))
  · suffices m = StatedSkein.mul o R r from fun x y => by rw [this]; rfl
    refine StatedSkein.linearMap_ext o R r fun T₁ => StatedSkein.linearMap_ext o R r fun T₂ => ?_
    refine Eq.trans ?_ (StatedSkein.mk_mul_mk o R r T₁ T₂).symm
    rw [← StatedSkein.mk_eq_of_isotopic (StatedTangle.stack_empty_isotopic T₁),
      ← StatedSkein.mk_eq_of_isotopic (StatedTangle.empty_stack_isotopic T₂)]
    refine hm _ _ (T₁.stack T₂) (fun p hp q hq => ?_) (Prod.ext ?_ (funext fun l => ?_))
    · obtain ⟨p, -, rfl⟩ : p ∈ Prod.map id Height.up '' T₁.1.1 := by
        simpa [StatedTangle.stack, StatedTangle.empty] using hp
      obtain ⟨q, -, rfl⟩ : q ∈ Prod.map id Height.down '' T₂.1.1 := by
        simpa [StatedTangle.stack, StatedTangle.empty] using hq
      exact (Height.down_neg q.2).trans (Height.up_pos p.2)
    · simp [StatedTangle.stack, StatedTangle.empty]
    · simp [StatedTangle.stack, StatedTangle.empty]

end Skein
