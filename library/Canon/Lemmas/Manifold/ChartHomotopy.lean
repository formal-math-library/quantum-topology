/-
Paths inside the chart preimage of a convex set are homotopic as soon as they have the same
endpoints.
-/
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Convex.Topology

/-!
# Straight-line homotopies in a chart

* `Path.homotopic_of_extChartAt_mem_convex`: two paths with the same endpoints in a manifold
  that both stay in the domain of one extended chart, and whose chart coordinates stay in a
  convex subset of the target of the chart, are homotopic relative to their endpoints: the
  straight-line homotopy of the coordinates is pulled back by the chart.
-/

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Two paths with the same endpoints whose coordinates in one extended chart stay in a convex
subset of the target of that chart are homotopic relative to their endpoints. -/
theorem Path.homotopic_of_extChartAt_mem_convex (a : S) {C : Set E} (hC : Convex ℝ C)
    (hCt : C ⊆ (extChartAt I a).target) {x y : S} (p q : Path x y)
    (hp : ∀ t, p t ∈ (extChartAt I a).source ∧ extChartAt I a (p t) ∈ C)
    (hq : ∀ t, q t ∈ (extChartAt I a).source ∧ extChartAt I a (q t) ∈ C) : p.Homotopic q := by
  have hα : Continuous fun t : unitInterval => extChartAt I a (p t) :=
    (continuousOn_extChartAt a).comp_continuous p.continuous fun t => (hp t).1
  have hβ : Continuous fun t : unitInterval => extChartAt I a (q t) :=
    (continuousOn_extChartAt a).comp_continuous q.continuous fun t => (hq t).1
  let h : unitInterval × unitInterval → E := fun z =>
    ((1 : ℝ) - (z.1 : ℝ)) • extChartAt I a (p z.2) + (z.1 : ℝ) • extChartAt I a (q z.2)
  have hh : Continuous h := by
    have h1 : Continuous fun z : unitInterval × unitInterval => extChartAt I a (p z.2) :=
      hα.comp continuous_snd
    have h2 : Continuous fun z : unitInterval × unitInterval => extChartAt I a (q z.2) :=
      hβ.comp continuous_snd
    have h3 : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)
  have hhC : ∀ z, h z ∈ C := fun z =>
    hC (hp z.2).2 (hq z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
  refine ⟨{ toFun := fun z => (extChartAt I a).symm (h z)
            continuous_toFun :=
              (continuousOn_extChartAt_symm a).comp_continuous hh fun z => hCt (hhC z)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    simp only [h, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact (extChartAt I a).left_inv (hp t).1
  · intro t
    simp only [h, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    exact (extChartAt I a).left_inv (hq t).1
  · intro u t ht
    have key : ∀ s : unitInterval, p s = q s →
        (extChartAt I a).symm (h (u, s)) = p s := by
      intro s hs
      simp only [h]
      rw [← hs, ← add_smul, sub_add_cancel, one_smul]
      exact (extChartAt I a).left_inv (hp s).1
    rcases ht with rfl | ht
    · exact key 0 (by rw [p.source, q.source])
    · rw [Set.mem_singleton_iff] at ht
      subst ht
      exact key 1 (by rw [p.target, q.target])
