/-
Paths which run through curves on the real line.
-/
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Homotopy.Path

/-!
# Paths from curves on the real line

A curve on the real line with limits at both ends is a path, once the line is carried to the open
unit interval.  Translations of the line do not change the homotopy class of the path.

## Main definition

* `Supplements.linePath`: the path.

## Main results

* `Supplements.linePath_sigmoid`: the path runs through the curve.
* `Supplements.homotopic_linePath_add`: translations do not change the class.
-/

open Set Filter Topology unitInterval

noncomputable section

namespace Supplements

variable {X : Type*} [TopologicalSpace X] {x y : X} {f : ℝ → X}

/-- A point of the unit interval is an end or a value of the sigmoid function. -/
theorem eq_or_eq_or_exists_sigmoid (s : I) : s = 0 ∨ s = 1 ∨ ∃ t, sigmoid t = s := by
  by_cases h : s ∈ range sigmoid
  · exact .inr (.inr h)
  · rw [range_sigmoid, mem_Ioo, not_and_or, not_lt, not_lt] at h
    exact h.imp (le_antisymm · bot_le) fun h => .inl (le_antisymm le_top h)

/-- A function on the unit interval is continuous if it runs through a curve on the line with the
right limits. -/
private theorem continuous_of_sigmoid {F : I → X} (h : ∀ t, F (sigmoid t) = f t) (hf : Continuous f)
    (hx : Tendsto f atBot (𝓝 (F 0))) (hy : Tendsto f atTop (𝓝 (F 1))) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
  · refine fun U hU => mem_map.2 ?_
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hx hU)
    filter_upwards [Iio_mem_nhds (sigmoid_pos T)] with s hs
    obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
    · exact mem_preimage.2 (mem_of_mem_nhds hU)
    · exact absurd hs (le_top (a := sigmoid T)).not_gt
    · exact mem_preimage.2 ((h t).symm ▸ hT t (sigmoid_lt_iff.1 hs).le)
  · refine fun U hU => mem_map.2 ?_
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hy hU)
    filter_upwards [Ioi_mem_nhds (sigmoid_lt_one T)] with s hs
    obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
    · exact absurd hs (bot_le (a := sigmoid T)).not_gt
    · exact mem_preimage.2 (mem_of_mem_nhds hU)
    · exact mem_preimage.2 ((h t).symm ▸ hT t (sigmoid_lt_iff.1 hs).le)
  · have ho : IsOpenEmbedding sigmoid := ⟨isEmbedding_sigmoid, range_sigmoid ▸ isOpen_Ioo⟩
    rw [← ho.continuousAt_iff]
    exact hf.continuousAt.congr (.of_forall fun t => (h t).symm)

open Classical in
/-- The **path through a curve** on the real line with limits at both ends. -/
def linePath (hf : Continuous f) (hx : Tendsto f atBot (𝓝 x)) (hy : Tendsto f atTop (𝓝 y)) :
    Path x y where
  toFun s := if s = 0 then x else if s = 1 then y else f (Function.invFun sigmoid s)
  source' := if_pos rfl
  target' := by simp
  continuous_toFun := continuous_of_sigmoid (fun t => by
    rw [if_neg (sigmoid_pos t).ne', if_neg (sigmoid_lt_one t).ne,
      Function.leftInverse_invFun sigmoid_injective]) hf (by simpa using hx) (by simpa using hy)

variable (hf : Continuous f) (hx : Tendsto f atBot (𝓝 x)) (hy : Tendsto f atTop (𝓝 y))

/-- The path runs through the curve. -/
theorem linePath_sigmoid (t : ℝ) : linePath hf hx hy (sigmoid t) = f t := by
  refine (if_neg (sigmoid_pos t).ne').trans ((if_neg (sigmoid_lt_one t).ne).trans ?_)
  rw [Function.leftInverse_invFun sigmoid_injective]

/-- There is only one path through the curve. -/
theorem eq_linePath {p : Path x y} (h : ∀ t, p (sigmoid t) = f t) : p = linePath hf hx hy := by
  ext s
  obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
  · rw [p.source, Path.source]
  · rw [p.target, Path.target]
  · rw [h, linePath_sigmoid]

/-- **Translations** of a curve do not change the homotopy class of its path. -/
theorem homotopic_linePath_add {c : ℝ} (hf' : Continuous fun t => f (t + c))
    (hx' : Tendsto (fun t => f (t + c)) atBot (𝓝 x))
    (hy' : Tendsto (fun t => f (t + c)) atTop (𝓝 y)) :
    (linePath hf hx hy).Homotopic (linePath hf' hx' hy') := by
  let φ : Path (0 : I) 1 := linePath (f := fun t => sigmoid (t + c)) (by fun_prop)
    (tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ c tendsto_id))
    (tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ c tendsto_id))
  have h : (linePath hf hx hy).reparam φ φ.continuous φ.source φ.target = linePath hf' hx' hy' :=
    eq_linePath _ _ _ fun t => by
      rw [Path.coe_reparam, Function.comp_apply, linePath_sigmoid, linePath_sigmoid]
  exact h ▸ ⟨Path.Homotopy.reparam _ φ φ.continuous φ.source φ.target⟩

end Supplements
