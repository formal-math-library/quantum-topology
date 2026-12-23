/-
General position with respect to finitely many differentiable curves.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Avoiding finitely many curves

In a real normed space of dimension at least three the cone from a point over finitely many
continuously differentiable curves has Hausdorff dimension at most two, so its complement is
dense. Hence the complement of the curves in a convex open set is dense and is connected by
broken segments.

## Main results

* `exists_mem_forall_segment_notMem_curves`: two points off the curves see a common point of
  every nonempty open set along segments that miss the curves.
* `isPathConnected_diff_curves`: a nonempty convex open set minus the curves is path-connected.
-/

open Set MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Finite ι] {γ : ι → ℝ → E}

/-- The cone from a point over finitely many continuously differentiable curves has dense
complement in dimension at least three. -/
theorem dense_compl_cone_curves (hE : 2 < Module.finrank ℝ E) (hγ : ∀ i, ContDiff ℝ 1 (γ i))
    (x : E) : Dense (⋃ i, range fun q : ℝ × ℝ => x + q.1 • (γ i q.2 - x))ᶜ := by
  refine dense_compl_of_dimH_lt_finrank ?_
  have : Countable ι := Finite.to_countable
  rw [dimH_iUnion]
  refine lt_of_le_of_lt (iSup_le fun i => ?_) (Nat.cast_lt.2 hE)
  refine le_trans (ContDiff.dimH_range_le ?_) (by simp [Module.finrank_prod])
  exact contDiff_const.add (contDiff_fst.smul (((hγ i).comp contDiff_snd).sub contDiff_const))

/-- The complement of finitely many continuously differentiable curves is dense in dimension at
least three. -/
theorem dense_compl_curves (hE : 2 < Module.finrank ℝ E) (hγ : ∀ i, ContDiff ℝ 1 (γ i)) :
    Dense (⋃ i, range (γ i))ᶜ :=
  (dense_compl_cone_curves hE hγ 0).mono <| compl_subset_compl.2 <|
    iUnion_mono fun i => by
      rintro _ ⟨t, rfl⟩
      exact ⟨(1, t), by simp⟩

/-- Two points off finitely many continuously differentiable curves see a common point of every
nonempty open set along segments that miss the curves. -/
theorem exists_mem_forall_segment_notMem_curves (hE : 2 < Module.finrank ℝ E)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) {x y : E} (hx : x ∉ ⋃ i, range (γ i))
    (hy : y ∉ ⋃ i, range (γ i)) {W : Set E} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ z ∈ W, (∀ w ∈ segment ℝ x z, w ∉ ⋃ i, range (γ i)) ∧
      ∀ w ∈ segment ℝ y z, w ∉ ⋃ i, range (γ i) := by
  have key : ∀ {x z : E}, x ∉ ⋃ i, range (γ i) →
      z ∉ ⋃ i, range (fun q : ℝ × ℝ => x + q.1 • (γ i q.2 - x)) →
      ∀ w ∈ segment ℝ x z, w ∉ ⋃ i, range (γ i) := by
    intro x z hx hz w hw hmem
    rw [segment_eq_image'] at hw
    obtain ⟨a, -, rfl⟩ := hw
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hmem
    rcases eq_or_ne a 0 with rfl | ha
    · exact hx (by simpa using hmem)
    · refine hz (mem_iUnion.2 ⟨i, (a⁻¹, t), ?_⟩)
      simp only [ht, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha, one_smul,
        add_sub_cancel]
  have hd : Dense ((⋃ i : ι ⊕ ι,
      range fun q : ℝ × ℝ => Sum.elim (fun i => x + q.1 • (γ i q.2 - x))
        (fun i => y + q.1 • (γ i q.2 - y)) i)ᶜ) := by
    refine dense_compl_of_dimH_lt_finrank ?_
    have : Countable ι := Finite.to_countable
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (Nat.cast_lt.2 hE)
    refine le_trans (ContDiff.dimH_range_le ?_) (by simp [Module.finrank_prod])
    rcases i with i | i <;>
      exact contDiff_const.add (contDiff_fst.smul (((hγ i).comp contDiff_snd).sub contDiff_const))
  obtain ⟨z, hz, hzW⟩ := hd.exists_mem_open hW hne
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hz
  exact ⟨z, hzW, key hx fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hz (Sum.inl i) hi, key hy fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hz (Sum.inr i) hi⟩

/-- A nonempty convex open set minus finitely many continuously differentiable curves is
path-connected in dimension at least three. -/
theorem isPathConnected_diff_curves (hE : 2 < Module.finrank ℝ E)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) {W : Set E} (hW : IsOpen W) (hc : Convex ℝ W)
    (hne : W.Nonempty) : IsPathConnected (W \ ⋃ i, range (γ i)) := by
  obtain ⟨x, hxC, hxW⟩ := (dense_compl_curves hE hγ).exists_mem_open hW hne
  refine ⟨x, ⟨hxW, hxC⟩, fun {y} hy => ?_⟩
  obtain ⟨z, hz, h1, h2⟩ := exists_mem_forall_segment_notMem_curves hE hγ hxC hy.2 hW hne
  have e1 : segment ℝ x z ⊆ W \ ⋃ i, range (γ i) := fun w hw =>
    ⟨hc.segment_subset hxW hz hw, h1 w hw⟩
  have e2 : segment ℝ y z ⊆ W \ ⋃ i, range (γ i) := fun w hw =>
    ⟨hc.segment_subset hy.1 hz hw, h2 w hw⟩
  exact (JoinedIn.of_segment_subset e1).trans (JoinedIn.of_segment_subset e2).symm

/-- A nonempty convex open set minus a closed subset of finitely many continuously
differentiable curves is path-connected in dimension at least three. -/
theorem isPathConnected_diff_of_subset_curves (hE : 2 < Module.finrank ℝ E)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) {C : Set E} (hC : IsClosed C) (hCγ : C ⊆ ⋃ i, range (γ i))
    {W : Set E} (hW : IsOpen W) (hc : Convex ℝ W) (hne : W.Nonempty) :
    IsPathConnected (W \ C) := by
  have hpc := isPathConnected_diff_curves hE hγ hW hc hne
  obtain ⟨x, hx⟩ := hpc.nonempty
  refine ⟨x, ⟨hx.1, fun h => hx.2 (hCγ h)⟩, fun {y} hy => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hW.sdiff hC).mem_nhds hy)
  obtain ⟨z, hzC, hzb⟩ := (dense_compl_curves hE hγ).exists_mem_open Metric.isOpen_ball
    ⟨y, Metric.mem_ball_self hr⟩
  have e : segment ℝ z y ⊆ W \ C :=
    ((convex_ball y r).segment_subset hzb (Metric.mem_ball_self hr)).trans hball
  exact ((hpc.joinedIn x hx z ⟨(hball hzb).1, hzC⟩).mono
    (sdiff_subset_sdiff_right hCγ)).trans (JoinedIn.of_segment_subset e)
