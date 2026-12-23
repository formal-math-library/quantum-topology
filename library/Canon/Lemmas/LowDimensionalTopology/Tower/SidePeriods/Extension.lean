/-
Extensions of maps to the circle whose periods are periods over a side.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Basic

/-!
# Extensions from periods

A map of a torus to the circle extends continuously over a set if its periods are periods over
the set.

## Main results

* `LowDimensionalTopology.Tower.exists_extension_of_mem_sidePeriods`: the extension.

This file contains auxiliary lemmas only.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E]

/-- Periods over a closed side come with an exact extension. -/
theorem exists_extension_of_mem_sidePeriods {T Y : Set E} {c : C(ℂ, T)} (hc : IsLatticeCover c)
    (hT : IsClosed T) (g : C(T, Circle)) (hg : periods c g ∈ sidePeriods c Y) :
    ∃ F : E → Circle, ContinuousOn F Y ∧ ∀ x : T, F x = g x := by
  obtain ⟨f, g₀, hf, hg₀, hk⟩ := hg
  obtain ⟨ψ, hψ⟩ := hc.periods_eq_zero_iff.1
    (show periods c (g / g₀) = 0 by rw [hc.periods_div, hk, sub_self])
  obtain ⟨Ψ, hΨ⟩ := ContinuousMap.exists_restrict_eq hT ψ
  refine ⟨fun x => f x * Circle.exp (2 * Real.pi * Ψ x),
    hf.mul (g := fun x => Circle.exp (2 * Real.pi * Ψ x)) (by fun_prop), fun x => ?_⟩
  have h1 : Ψ (x : E) = ψ x := DFunLike.congr_fun hΨ x
  simp only [h1, hψ, ← hg₀, ContinuousMap.div_apply, mul_div_cancel]

end LowDimensionalTopology.Tower
