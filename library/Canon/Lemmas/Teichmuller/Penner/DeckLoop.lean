/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The closed curves of deck transformations

Every deck transformation `g` of a covering space is carried by a closed curve of the base: the
image of a path from a point to its translate by `g`.  Conversely every closed curve carries one.

## Main statements

* `IsQuotientCoveringMap.exists_closedCurve_at`, `exists_closedCurve`: the curve of a deck
  transformation.
* `IsQuotientCoveringMap.exists_deck_of_closedCurve`: the deck transformation of a curve.
-/

open Topology Set

namespace IsQuotientCoveringMap

variable {E S : Type*} [TopologicalSpace E] [TopologicalSpace S] {G : Type*} [Group G]
  [MulAction G E] {p : E → S}

/-- **The closed curve of a deck transformation.**  In a path-connected cover every deck
transformation moves any given point to the end point of the lift from it of some closed curve. -/
theorem exists_closedCurve_at [PathConnectedSpace E] (hp : IsQuotientCoveringMap p G) (g : G)
    (e₀ : E) :
    ∃ (c : C(Circle, S)) (l : C(ℝ, E)),
      (∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) ∧ l 0 = e₀ ∧ l 1 = g • e₀ := by
  set ρ := PathConnectedSpace.somePath e₀ (g • e₀)
  set f : ℝ → S := fun s => p (ρ.extend s) with hf
  have hper : f 0 = f 1 := by
    simp only [hf, ρ.extend_zero, ρ.extend_one]
    exact hp.apply_eq_iff_mem_orbit.2 ⟨g⁻¹, inv_smul_smul g e₀⟩
  have hfc : Continuous f := hp.toIsQuotientMap.continuous.comp ρ.continuous_extend
  have hliftc : Continuous (AddCircle.liftIco (1 : ℝ) 0 f) :=
    AddCircle.liftIco_zero_continuous hper hfc.continuousOn
  let c : C(Circle, S) :=
    ⟨fun z => AddCircle.liftIco (1 : ℝ) 0 f ((AddCircle.homeomorphCircle one_ne_zero).symm z),
      hliftc.comp (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous⟩
  have hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = AddCircle.liftIco (1 : ℝ) 0 f s := by
    intro s
    have e : AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) (s : AddCircle (1 : ℝ)) =
        Circle.exp (2 * Real.pi * s) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    simp only [c, ContinuousMap.coe_mk, ← e, Homeomorph.symm_apply_apply]
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => c (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 e₀ (by
      show p e₀ = c (Circle.exp (2 * Real.pi * 0))
      rw [hc, AddCircle.liftIco_coe_apply (by simp)]
      simp [hf, ρ.extend_zero])
  have hl' : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)) := fun s => congrFun hl s
  have hIco : ∀ s ∈ Icc (0 : ℝ) 1, p (l s) = p (ρ.extend s) := by
    intro s hs
    rw [hl', hc]
    rcases hs.2.lt_or_eq with h | rfl
    · rw [AddCircle.liftIco_coe_apply (by simpa using ⟨hs.1, h⟩)]
    · have e : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
      rw [e, AddCircle.liftIco_coe_apply (by simp)]
      exact hper
  have heq := hp.isCoveringMap.eqOn_of_comp_eqOn isPreconnected_Icc l.continuous.continuousOn
    ρ.continuous_extend.continuousOn hIco (left_mem_Icc.2 zero_le_one)
    (by rw [hl0, ρ.extend_zero])
  exact ⟨c, l, hl', hl0, by rw [heq (right_mem_Icc.2 zero_le_one), ρ.extend_one]⟩

/-- Every deck transformation is carried by a closed curve. -/
theorem exists_closedCurve [PathConnectedSpace E] (hp : IsQuotientCoveringMap p G) (g : G) :
    ∃ (c : C(Circle, S)) (l : C(ℝ, E)),
      (∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) ∧ g • l 0 = l 1 := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨c, l, hl, h0, h1⟩ := hp.exists_closedCurve_at g e₀
  exact ⟨c, l, hl, by rw [h0, h1]⟩

/-- Every closed curve of the base has a lift, whose end points differ by a deck
transformation. -/
theorem exists_deck_of_closedCurve (hp : IsQuotientCoveringMap p G) (c : C(Circle, S)) :
    ∃ (l : C(ℝ, E)) (g : G),
      (∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) ∧ g • l 0 = l 1 := by
  obtain ⟨e₀, he₀⟩ := hp.toIsQuotientMap.surjective (c (Circle.exp (2 * Real.pi * 0)))
  obtain ⟨l, ⟨hl0, hl⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => c (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 e₀ he₀
  have hl' : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)) := fun s => congrFun hl s
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (l 1) = p (l 0) by simp [hl'])
  exact ⟨l, g, hl', hg⟩

end IsQuotientCoveringMap
