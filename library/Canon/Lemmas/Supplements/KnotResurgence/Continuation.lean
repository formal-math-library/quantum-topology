/-
State integrals that are continued analytically in their parameters.
-/
import Canon.FurtherTheorems.StateIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic continuation of state integrals

A state integral whose parameters depend on a real number `t` may converge for small `t` only.  Its
analytic continuation to `t = 1` has one value at most.

## Main definitions

* `Supplements.StateIntegral.IsContinued`: the value of the continuation.

## Main results

* `Supplements.StateIntegral.IsContinued.unique`
* `Supplements.StateIntegral.isContinued_const_iff`
-/

noncomputable section

open Filter Set

open FurtherTheorems.StateIntegral (HasStateIntegral)

open scoped Topology

namespace Supplements.StateIntegral

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {b s s' : ℂ}

/-- A state integral has one value at most. -/
theorem eq_of_hasStateIntegral {B : ι → ℕ} {l m : ι → ℂ} (h : HasStateIntegral A B l m b s)
    (h' : HasStateIntegral A B l m b s') : s = s' := by
  obtain ⟨p, hp⟩ := h.2.1
  exact (h.2.2 p hp).symm.trans (h'.2.2 p hp)

/-- The state integral with the parameters `l t` and `m t` converges for small `t`, and its analytic
continuation along `[0, 1]` has the value `s` at `1`. -/
def IsContinued (A : Matrix ι ι ℂ) (l m : ℝ → ι → ℂ) (b s : ℂ) : Prop :=
  ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Icc 0 1) ∧ F 1 = s ∧
    ∀ᶠ t : ℝ in 𝓝 0, HasStateIntegral A 1 (l t) (m t) b (F t)

variable {l m : ℝ → ι → ℂ}

/-- The state integral converges at `t = 0`. -/
theorem IsContinued.exists_hasStateIntegral (h : IsContinued A l m b s) :
    ∃ s, HasStateIntegral A 1 (l 0) (m 0) b s := by
  obtain ⟨F, -, -, h⟩ := h
  exact ⟨_, h.self_of_nhds⟩

/-- A continuation is the value of any analytic function that agrees with the state integral for
small `t`. -/
theorem IsContinued.eq (h : IsContinued A l m b s) {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Icc 0 1))
    (h' : ∀ᶠ t : ℝ in 𝓝 0, HasStateIntegral A 1 (l t) (m t) b (F t)) : s = F 1 := by
  obtain ⟨G, hG, rfl, h⟩ := h
  exact hG.eqOn_of_preconnected_of_eventuallyEq hF isPreconnected_Icc (left_mem_Icc.2 zero_le_one)
    (h.mp (h'.mono fun t h h' => eq_of_hasStateIntegral h' h)) (right_mem_Icc.2 zero_le_one)

/-- **The continuation has one value at most.** -/
theorem IsContinued.unique (h : IsContinued A l m b s) (h' : IsContinued A l m b s') : s = s' := by
  obtain ⟨F, hF, rfl, h'⟩ := h'
  exact h.eq hF h'

/-- With constant parameters the continuation is the state integral itself. -/
theorem isContinued_const_iff {l m : ι → ℂ} :
    IsContinued A (fun _ => l) (fun _ => m) b s ↔ HasStateIntegral A 1 l m b s := by
  have h' {s : ℂ} (h : HasStateIntegral A 1 l m b s) :
      IsContinued A (fun _ => l) (fun _ => m) b s :=
    ⟨fun _ => s, analyticOnNhd_const, rfl, .of_forall fun _ => h⟩
  refine ⟨fun h => ?_, h'⟩
  obtain ⟨s', hs⟩ := h.exists_hasStateIntegral
  rwa [h.unique (h' hs)]

end Supplements.StateIntegral

end
