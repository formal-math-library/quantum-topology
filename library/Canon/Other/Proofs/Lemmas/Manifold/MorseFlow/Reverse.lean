import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Reversal of flows with linear zeros

Run backwards, a flow with linear zeros is one on the manifold with the opposite orientation: the
zeros with `i` negative rates have `3 - i`, and the two graphs are exchanged.

## Main definitions

* `LinearZeroFlow.reverse`, `HeegaardFlow.reverse`: the reversed flows.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.LinearZeroFlow

variable {M : ClosedOrientedManifold 3} (H : LinearZeroFlow M)

/-- Zeros have index at most three. -/
theorem le_three_of_mem_zeros {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) : i ≤ 3 :=
  (H.isLinearZero i p hp).1

/-- The reversed flow, on the manifold with the opposite orientation. -/
def reverse : LinearZeroFlow M.reverse where
  field x := -H.field x
  flow t := H.flow (-t)
  zeros i := if i ≤ 3 then H.zeros (3 - i) else ∅
  isFlow := H.isFlow.reverse
  contMDiff_field := H.contMDiff_field.neg_section
  isLinearZero i p hp := by
    split_ifs at hp with hi
    · have h := (H.isLinearZero _ p hp).neg
      rwa [Nat.sub_sub_self hi] at h
    · exact absurd hp (Finset.notMem_empty p)
  exists_mem_zeros x hx := by
    obtain ⟨i, hi⟩ := H.exists_mem_zeros x (neg_eq_zero.1 hx)
    have h3 := H.le_three_of_mem_zeros hi
    exact ⟨3 - i, by rw [if_pos (Nat.sub_le _ _), Nat.sub_sub_self h3]; exact hi⟩
  exists_tendsto_atBot x := by
    obtain ⟨p, hp, hlim⟩ := H.exists_tendsto_atTop x
    exact ⟨p, neg_eq_zero.2 hp, hlim.comp tendsto_neg_atBot_atTop⟩
  exists_tendsto_atTop x := by
    obtain ⟨p, hp, hlim⟩ := H.exists_tendsto_atBot x
    exact ⟨p, neg_eq_zero.2 hp, hlim.comp tendsto_neg_atTop_atBot⟩

/-- The reversed flow at a time. -/
theorem reverse_flow (t : ℝ) (x : M.carrier) : H.reverse.flow t x = H.flow (-t) x := rfl

/-- The zeros of the reversed flow. -/
theorem reverse_zeros {i : ℕ} (hi : i ≤ 3) : H.reverse.zeros i = H.zeros (3 - i) := if_pos hi

/-- Backwards limits of the reversed flow are the forward limits of the flow. -/
theorem tendsto_reverse_atBot_iff {x p : M.carrier} :
    Tendsto (fun t => H.reverse.flow t x) atBot (𝓝 p) ↔
      Tendsto (fun t => H.flow t x) atTop (𝓝 p) :=
  ⟨fun h => by simpa [comp_def, reverse_flow] using h.comp tendsto_neg_atTop_atBot,
    fun h => h.comp tendsto_neg_atBot_atTop⟩

/-- Forward limits of the reversed flow are the backwards limits of the flow. -/
theorem tendsto_reverse_atTop_iff {x p : M.carrier} :
    Tendsto (fun t => H.reverse.flow t x) atTop (𝓝 p) ↔
      Tendsto (fun t => H.flow t x) atBot (𝓝 p) :=
  ⟨fun h => by simpa [comp_def, reverse_flow] using h.comp tendsto_neg_atBot_atTop,
    fun h => h.comp tendsto_neg_atTop_atBot⟩

/-- The lower graph of the reversed flow is the upper graph. -/
theorem lowGraph_reverse : H.reverse.lowGraph = H.highGraph := by
  simp only [lowGraph, highGraph, reverse_zeros H (show 0 ≤ 3 by omega),
    reverse_zeros H (show 1 ≤ 3 by omega), Nat.sub_zero, H.tendsto_reverse_atTop_iff]

/-- The upper graph of the reversed flow is the lower graph. -/
theorem highGraph_reverse : H.reverse.highGraph = H.lowGraph := by
  simp only [lowGraph, highGraph, reverse_zeros H (show 3 ≤ 3 by omega),
    reverse_zeros H (show 2 ≤ 3 by omega), Nat.sub_self, H.tendsto_reverse_atBot_iff]

variable {H}

/-- Branches still end at sources and sinks after reversal. -/
theorem HasBranchesToExtrema.reverse (h : H.HasBranchesToExtrema) :
    H.reverse.HasBranchesToExtrema := by
  refine ⟨fun x q hq hx hlim => ?_, fun x q hq hx hlim => ?_⟩
  · rw [reverse_zeros H (by omega)] at hq
    obtain ⟨p, hp, hp'⟩ := h.2 x q hq hx (H.tendsto_reverse_atTop_iff.1 hlim)
    exact ⟨p, by rw [reverse_zeros H (by omega)]; exact hp, H.tendsto_reverse_atBot_iff.2 hp'⟩
  · rw [reverse_zeros H (by omega)] at hq
    obtain ⟨p, hp, hp'⟩ := h.1 x q hq hx (H.tendsto_reverse_atBot_iff.1 hlim)
    exact ⟨p, by rw [reverse_zeros H (by omega)]; exact hp, H.tendsto_reverse_atTop_iff.2 hp'⟩

end Canon.LinearZeroFlow

namespace Canon.HeegaardFlow

variable {M : ClosedOrientedManifold 3}

/-- A flow with one source and one sink, reversed. -/
def reverse (H : HeegaardFlow M) : HeegaardFlow M.reverse where
  toLinearZeroFlow := H.toLinearZeroFlow.reverse
  hasBranchesToExtrema := H.hasBranchesToExtrema.reverse
  card_zeros_zero := (congrArg Finset.card
    (H.toLinearZeroFlow.reverse_zeros (show 0 ≤ 3 by omega))).trans H.card_zeros_three
  card_zeros_three := (congrArg Finset.card
    (H.toLinearZeroFlow.reverse_zeros (show 3 ≤ 3 by omega))).trans H.card_zeros_zero

end Canon.HeegaardFlow
