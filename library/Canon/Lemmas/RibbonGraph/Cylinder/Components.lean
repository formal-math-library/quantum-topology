/-
Parametrised components of open subsets of the line: the whole line, and the union of two
intervals.
-/
import Canon.Lemmas.RibbonGraph.Cylinder.Translate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Components of open subsets of the line that are intervals

A connected component of an open subset of a 1-manifold is an interval when a map parametrises it
by the open unit interval (`RibbonGraphB.IsIntervalComponent`). This file treats two open subsets
of the line. The whole line is one component; the map `x ↦ log x - log (1 - x)` parametrises it,
and no map that is affine in the chart does. In the union of the intervals `(0, 1)` and `(2, 3)`
each of the two intervals is a component.
-/

open Set TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

/-- The map `x ↦ log x - log (1 - x)` carries the open unit interval onto the whole line. -/
theorem image_logit_Ioo : (fun x : ℝ => Real.log x - Real.log (1 - x)) '' Ioo 0 1 = univ := by
  refine eq_univ_of_forall fun y => ?_
  have he : 0 < Real.exp y := Real.exp_pos y
  have h1 : (1 : ℝ) - Real.exp y / (1 + Real.exp y) = 1 / (1 + Real.exp y) := by
    field_simp
    ring
  refine ⟨Real.exp y / (1 + Real.exp y), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · show Real.log (Real.exp y / (1 + Real.exp y)) -
      Real.log (1 - Real.exp y / (1 + Real.exp y)) = y
    rw [h1, Real.log_div he.ne' (by positivity), Real.log_div one_ne_zero (by positivity),
      Real.log_exp, Real.log_one]
    ring

/-- The derivative of the map `x ↦ log x - log (1 - x)` at a point of the open unit interval. -/
theorem hasDerivAt_logit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.log x - Real.log (1 - x)) (x⁻¹ + (1 - x)⁻¹) x := by
  have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h := (Real.hasDerivAt_log hx.1.ne').sub
    ((Real.hasDerivAt_log h1).comp x ((hasDerivAt_id x).const_sub 1))
  have h2 : x⁻¹ + (1 - x)⁻¹ = x⁻¹ - (1 - x)⁻¹ * -1 := by ring
  rw [h2]
  exact h

/-- **The line is an interval.** The map `x ↦ log x - log (1 - x)` parametrises the whole line,
which is its own connected component, by the open unit interval. -/
theorem isIntervalComponent_logit :
    IsIntervalComponent (⊤ : Opens ℝ) (fun x => Real.log x - Real.log (1 - x)) := by
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · refine ContDiffOn.contMDiffOn fun x hx => ContDiffAt.contDiffWithinAt ?_
    have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
    exact (Real.contDiffAt_log.2 hx.1.ne').sub
      ((Real.contDiffAt_log.2 h1).comp x (contDiffAt_const.sub contDiffAt_id))
  · have hmono : StrictMonoOn (fun x : ℝ => Real.log x - Real.log (1 - x)) (Ioo 0 1) := by
      intro a ha b hb hab
      have h1 := Real.log_lt_log ha.1 hab
      have h2 := Real.log_lt_log (show (0 : ℝ) < 1 - b by linarith [hb.2])
        (show 1 - b < 1 - a by linarith)
      show Real.log a - Real.log (1 - a) < Real.log b - Real.log (1 - b)
      linarith
    exact hmono.injOn
  · intro x hx
    rw [mfderiv_eq_fderiv]
    have h : deriv (fun x : ℝ => Real.log x - Real.log (1 - x)) x = x⁻¹ + (1 - x)⁻¹ :=
      (hasDerivAt_logit hx).deriv
    have hpos : (0 : ℝ) < x⁻¹ + (1 - x)⁻¹ :=
      add_pos (inv_pos.2 hx.1) (inv_pos.2 (by linarith [hx.2]))
    exact lt_of_lt_of_eq hpos h.symm
  · show connectedComponentIn (univ : Set ℝ) 0 = _
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact image_logit_Ioo.symm

/-- No map that is affine in the chart of the line parametrises the whole line by the open unit
interval. -/
theorem not_isIntervalComponent_top_chartLine (σ : ℝ × ℝ × ℝ) :
    ¬ IsIntervalComponent (⊤ : Opens ℝ) (chartLine σ) := by
  intro h
  have hw := h.width_pos
  obtain ⟨-, -, -, x, hx⟩ := h
  have h1 : connectedComponentIn (univ : Set ℝ) x = univ := by
    rw [connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ x
  have h2 : (univ : Set ℝ) = Ioo σ.2.1 (σ.2.1 + σ.2.2) := by
    rw [← h1, ← image_affine_Ioo σ.2.1 hw, ← chartLine_real]
    exact hx
  have h3 : σ.2.1 ∈ Ioo σ.2.1 (σ.2.1 + σ.2.2) := by
    rw [← h2]
    exact mem_univ _
  exact lt_irrefl _ h3.1

/-- In the union of the open intervals `(0, 1)` and `(2, 3)` of the line, the connected component
of a point of one of the two intervals is that interval. -/
theorem connectedComponentIn_twoIntervals {l : ℝ} (hl : l = 0 ∨ l = 2) {x : ℝ}
    (hx : x ∈ Ioo l (l + 1)) :
    connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) x = Ioo l (l + 1) := by
  have hsub : Ioo l (l + 1) ⊆ Ioo (0 : ℝ) 1 ∪ Ioo 2 3 := by
    rcases hl with rfl | rfl
    · rw [zero_add]
      exact subset_union_left
    · norm_num
  refine Subset.antisymm (fun y hy => ?_) (isPreconnected_Ioo.subset_connectedComponentIn hx hsub)
  have hpre : (connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) x).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  have hxm : x ∈ connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) x :=
    mem_connectedComponentIn (hsub hx)
  have hyF := connectedComponentIn_subset _ _ hy
  by_contra hyl
  have h32 : (3 / 2 : ℝ) ∈ connectedComponentIn (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) x := by
    rcases hl with rfl | rfl
    · rw [zero_add] at hyl hx
      rcases hyF with h | h
      · exact absurd h hyl
      · exact hpre.out hxm hy ⟨by linarith [hx.2], by linarith [h.1]⟩
    · rcases hyF with h | h
      · exact hpre.out hy hxm ⟨by linarith [h.2], by linarith [hx.1]⟩
      · exact absurd (show y ∈ Ioo (2 : ℝ) (2 + 1) by norm_num; exact h) hyl
  have := connectedComponentIn_subset _ _ h32
  norm_num at this

end RibbonGraphB

end
