import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Field

/-!
# The share of weights on one side of a ribbon

A ribbon about a core consists of weights whose part off the core has a fixed share on a set `Q`
of vertices off its side. Barycentres of chains of at most three vertices off the core have share
zero or at least a third. So a segment between two of them that are both inside the side or both
not avoids every ribbon of a share below a third.

## Main results

* `Canon.sum_segment_ne_share`
* `Canon.sum_segment_ne_share_of_card`
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type*} {Q D : Finset V} {δ : ℝ}

/-- Two weights whose shares are both zero or both above `δ` span a segment off the share `δ`. -/
theorem sum_segment_ne_share {y z : V → ℝ} (hδ : 0 < δ) (hy : 0 < ∑ v ∈ D, y v)
    (hz : 0 < ∑ v ∈ D, z v)
    (h : (∑ v ∈ Q, y v = 0 ∧ ∑ v ∈ Q, z v = 0) ∨
      (δ * ∑ v ∈ D, y v < ∑ v ∈ Q, y v ∧ δ * ∑ v ∈ D, z v < ∑ v ∈ Q, z v))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v ∈ Q, ((1 - θ) • y + θ • z) v ≠ δ * ∑ v ∈ D, ((1 - θ) • y + θ • z) v := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  have hpos : 0 < (1 - θ) * ∑ v ∈ D, y v + θ * ∑ v ∈ D, z v :=
    (convex_Ioi (0 : ℝ)) hy hz (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂, mul_zero, mul_zero, add_zero]
    exact (mul_pos hδ hpos).ne
  · have h₃ : 0 < (1 - θ) * (∑ v ∈ Q, y v - δ * ∑ v ∈ D, y v) +
        θ * (∑ v ∈ Q, z v - δ * ∑ v ∈ D, z v) :=
      (convex_Ioi (0 : ℝ)) (sub_pos.2 h₁) (sub_pos.2 h₂) (sub_nonneg.2 hθ.2) hθ.1
        (sub_add_cancel 1 θ)
    intro e
    linarith

/-- The barycentres of two chains with one to three vertices off the core, both inside the side
or both not, span a segment off every share below a third. -/
theorem sum_segment_ne_share_of_card [DecidableEq V] {A B : Finset V} {y z : V → ℝ}
    (hy : ∀ v, y v = if v ∈ A then (A.card : ℝ)⁻¹ else 0)
    (hz : ∀ v, z v = if v ∈ B then (B.card : ℝ)⁻¹ else 0) (hA : (A ∩ D).Nonempty)
    (hB : (B ∩ D).Nonempty) (hA3 : (A ∩ D).card ≤ 3) (hB3 : (B ∩ D).card ≤ 3)
    (h : (A ∩ Q = ∅ ↔ B ∩ Q = ∅)) (hδ : 0 < δ) (hδ3 : δ < 1 / 3)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v ∈ Q, ((1 - θ) • y + θ • z) v ≠ δ * ∑ v ∈ D, ((1 - θ) • y + θ • z) v := by
  have hsum : ∀ (C : Finset V) (w : V → ℝ), (∀ v, w v = if v ∈ C then (C.card : ℝ)⁻¹ else 0) →
      ∀ S : Finset V, ∑ v ∈ S, w v = ((C ∩ S).card : ℝ) * (C.card : ℝ)⁻¹ := fun C w hw S => by
    rw [sum_congr rfl fun v _ => hw v, ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter,
      inter_comm]
  have key : ∀ (C : Finset V) (w : V → ℝ), (∀ v, w v = if v ∈ C then (C.card : ℝ)⁻¹ else 0) →
      (C ∩ D).Nonempty → (C ∩ D).card ≤ 3 → 0 < ∑ v ∈ D, w v ∧
        ((C ∩ Q).Nonempty → δ * ∑ v ∈ D, w v < ∑ v ∈ Q, w v) := fun C w hw hne h3 => by
    have hC : (0 : ℝ) < (C.card : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast (hne.mono inter_subset_left).card_pos)
    rw [hsum C w hw D, hsum C w hw Q]
    refine ⟨mul_pos (by exact_mod_cast hne.card_pos) hC, fun hQ => ?_⟩
    have h1 : (1 : ℝ) ≤ (C ∩ Q).card := by exact_mod_cast hQ.card_pos
    have h3' : ((C ∩ D).card : ℝ) ≤ 3 := by exact_mod_cast h3
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hC
    nlinarith
  obtain ⟨hy0, hy1⟩ := key A y hy hA hA3
  obtain ⟨hz0, hz1⟩ := key B z hz hB hB3
  refine sum_segment_ne_share hδ hy0 hz0 ?_ hθ
  rcases eq_empty_or_nonempty (A ∩ Q) with e | e
  · exact .inl ⟨by simp [hsum A y hy Q, e], by simp [hsum B z hz Q, h.1 e]⟩
  · exact .inr ⟨hy1 e, hz1 (nonempty_iff_ne_empty.2 fun e' => e.ne_empty (h.2 e'))⟩

end Canon
