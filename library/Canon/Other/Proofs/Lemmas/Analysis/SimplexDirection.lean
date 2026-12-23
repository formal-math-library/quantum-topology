import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Directions of a simplex

Near each point of the convex hull of a finite set, every vector of the vector span of the set is,
up to a positive factor, a step inside the hull.
-/

open Set Filter
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near any point of a convex hull every vector of the span is a positive multiple of the
difference of two points of the hull. -/
theorem exists_step_mem_convexHull {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    {w : E} (hw : w ∈ vectorSpan ℝ (s : Set E)) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ a ∈ convexHull ℝ (s : Set E) ∩ U, ∃ t > (0 : ℝ),
      a + t • w ∈ convexHull ℝ (s : Set E) ∩ U := by
  classical
  have hne : s.Nonempty := by
    simpa [convexHull_nonempty_iff] using (Set.nonempty_of_mem hx)
  rw [← Subtype.range_coe (s := (s : Set E)), mem_vectorSpan_iff_eq_weightedVSub] at hw
  obtain ⟨t, cw, hcw, rfl⟩ := hw
  rw [Finset.weightedVSub_eq_linear_combination _ hcw]
  let W : E → ℝ := Function.extend Subtype.val (fun i ↦ if i ∈ t then cw i else 0) 0
  have hW : ∀ i : (s : Set E), W i = if i ∈ t then cw i else 0 := fun i ↦
    Subtype.val_injective.extend_apply _ _ i
  set w := ∑ i ∈ t, cw i • (i : E) with hwdef
  have hW0 : ∑ v ∈ s, W v = 0 := by
    rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun i _ ↦ hW i).trans (by
      rwa [Finset.sum_ite_mem, Finset.univ_inter])
  have hWw : ∑ v ∈ s, W v • v = w := by
    rw [hwdef, ← Finset.sum_coe_sort s]
    refine (Finset.sum_congr rfl fun i _ ↦ by rw [hW i]).trans ?_
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  obtain ⟨η, hη, hpos⟩ : ∃ η > (0 : ℝ), ∀ v ∈ s, 0 ≤ (s.card : ℝ)⁻¹ + η * W v := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ v ∈ s, 0 < (s.card : ℝ)⁻¹ + η * W v := by
      rw [Finset.eventually_all]
      intro v _
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      refine (continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
        |>.eventually_const_lt ?_
      simpa using inv_pos.2 hk
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists.imp
      fun η h ↦ ⟨h.1, fun v hv ↦ (h.2 v hv).le⟩
  set p := ∑ v ∈ s, (s.card : ℝ)⁻¹ • v with hpdef
  have hp : p ∈ convexHull ℝ (s : Set E) := Finset.mem_convexHull'.2
    ⟨fun _ ↦ (s.card : ℝ)⁻¹, fun _ _ ↦ by positivity, by simp [hk.ne'], rfl⟩
  have hq : p + η • w ∈ convexHull ℝ (s : Set E) := Finset.mem_convexHull'.2
    ⟨fun v ↦ (s.card : ℝ)⁻¹ + η * W v, hpos,
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hW0]; simp [hk.ne'],
      by simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hWw, hpdef]⟩
  let a : ℝ → E := fun θ ↦ x + θ • (p - x)
  have ht : Tendsto (fun θ ↦ (a θ, a θ + (θ * η) • w)) (𝓝[>] 0) (𝓝 (x, x)) := by
    have : Continuous fun θ ↦ (a θ, a θ + (θ * η) • w) := by fun_prop
    simpa [a] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, ⟨haU, hbU⟩, hθ0, hθ1⟩ :=
    ((ht.eventually_mem (prod_mem_nhds hU hU)).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hmem : ∀ y ∈ convexHull ℝ (s : Set E), x + θ • (y - x) ∈ convexHull ℝ (s : Set E) :=
    fun y hy ↦ (convex_convexHull ℝ _).add_smul_sub_mem hx hy ⟨hθ0.le, hθ1⟩
  refine ⟨a θ, ⟨hmem p hp, haU⟩, θ * η, mul_pos hθ0 hη, ?_, hbU⟩
  convert hmem _ hq using 1
  simp only [a]
  module

end Canon
