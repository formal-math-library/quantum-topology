/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Every nonempty manifold contains an embedded closed ball

A nonempty space with an atlas of charts in the half-space `EuclideanHalfSpace n`, `n ≠ 0`,
contains an embedded copy of the closed unit ball of `ℝⁿ`: a small closed ball placed in
the interior of the image of a chart. No separation axiom on the space is needed.

## Main results

* `EuclideanHalfSpace.exists_isEmbedding_closedBall`: every open neighbourhood of a point
  of the half-space contains an embedded closed unit ball.
* `Manifold.exists_isEmbedding_closedBall`: the same for a nonempty charted space.
-/

open Metric Topology

namespace EuclideanHalfSpace

variable {n : ℕ} [NeZero n]

/-- An open subset of the half-space containing a point contains an embedded copy of the
closed unit ball: a small round ball pushed off the bounding hyperplane. -/
theorem exists_isEmbedding_closedBall {U : Set (EuclideanHalfSpace n)} (hU : IsOpen U)
    {p : EuclideanHalfSpace n} (hp : p ∈ U) :
    ∃ g : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanHalfSpace n,
      IsEmbedding g ∧ ∀ v, g v ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV p.1 hp
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he
  have he0 : e 0 = 1 := by simp [he]
  have hen : ‖e‖ = 1 := by simp [he]
  set c : EuclideanSpace ℝ (Fin n) := p.1 + (ε / 2) • e with hc
  have hc0 : ε / 2 ≤ c 0 := by
    have : 0 ≤ p.1 0 := p.2
    simp only [hc, PiLp.add_apply, PiLp.smul_apply, he0, smul_eq_mul, mul_one]
    linarith
  have hnorm : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(v : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := fun v => mem_closedBall_zero_iff.1 v.2
  have hcoord : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(v : EuclideanSpace ℝ (Fin n)) 0| ≤ 1 := fun v =>
    (PiLp.norm_apply_le (v : EuclideanSpace ℝ (Fin n)) 0).trans (hnorm v)
  have hpos : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 ≤ (c + (ε / 4) • (v : EuclideanSpace ℝ (Fin n))) 0 := by
    intro v
    have h1 := abs_le.1 (hcoord v)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [h1.1, h1.2]
  let g : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanHalfSpace n := fun v =>
    ⟨c + (ε / 4) • (v : EuclideanSpace ℝ (Fin n)), hpos v⟩
  have hgc : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hgi : Function.Injective g := by
    intro v w hvw
    have h1 : c + (ε / 4) • (v : EuclideanSpace ℝ (Fin n)) =
        c + (ε / 4) • (w : EuclideanSpace ℝ (Fin n)) := congrArg Subtype.val hvw
    have h2 : (ε / 4) • (v : EuclideanSpace ℝ (Fin n)) =
        (ε / 4) • (w : EuclideanSpace ℝ (Fin n)) := add_left_cancel h1
    exact Subtype.ext (smul_right_injective _ (by positivity : ε / 4 ≠ 0) h2)
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hval : IsEmbedding (Subtype.val ∘ g) :=
    ((continuous_subtype_val.comp hgc).isClosedEmbedding
      (Subtype.val_injective.comp hgi)).isEmbedding
  refine ⟨g, IsEmbedding.of_comp hgc continuous_subtype_val hval, fun v => ?_⟩
  refine hball ?_
  simp only [g, mem_ball, dist_eq_norm, hc]
  have h3 : p.1 + (ε / 2) • e + (ε / 4) • (v : EuclideanSpace ℝ (Fin n)) - p.1 =
      (ε / 2) • e + (ε / 4) • (v : EuclideanSpace ℝ (Fin n)) := by abel
  rw [h3]
  calc ‖(ε / 2) • e + (ε / 4) • (v : EuclideanSpace ℝ (Fin n))‖
      ≤ ‖(ε / 2) • e‖ + ‖(ε / 4) • (v : EuclideanSpace ℝ (Fin n))‖ :=
        norm_add_le _ _
    _ = ε / 2 * 1 + ε / 4 * ‖(v : EuclideanSpace ℝ (Fin n))‖ := by
        rw [norm_smul, norm_smul, hen, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    _ ≤ ε / 2 * 1 + ε / 4 * 1 := by
        have := hnorm v
        gcongr
    _ < ε := by linarith

end EuclideanHalfSpace

namespace Manifold

/-- A nonempty space with an atlas of charts in the half-space of dimension `n ≠ 0`
contains an embedded closed unit ball of `ℝⁿ`. -/
theorem exists_isEmbedding_closedBall {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [Nonempty M] :
    ∃ B : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, M), IsEmbedding B := by
  obtain ⟨x⟩ := ‹Nonempty M›
  set φ := chartAt (EuclideanHalfSpace n) x with hφ
  obtain ⟨g, hg, hgU⟩ := EuclideanHalfSpace.exists_isEmbedding_closedBall φ.open_target
    (φ.map_source (mem_chart_source _ x))
  -- the ball as a map into the target of the chart
  let g' : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → φ.target := fun v => ⟨g v, hgU v⟩
  have hg' : IsEmbedding g' := by
    refine IsEmbedding.of_comp (hg.continuous.subtype_mk _) continuous_subtype_val ?_
    exact hg
  have hsymm : IsEmbedding (fun y : φ.target => φ.symm y) := by
    have h1 : IsEmbedding (fun y : φ.target => (φ.toHomeomorphSourceTarget.symm y : M)) :=
      IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.symm.isEmbedding
    exact h1
  refine ⟨⟨fun v => φ.symm (g v), (hsymm.comp hg').continuous⟩, hsymm.comp hg'⟩

end Manifold
