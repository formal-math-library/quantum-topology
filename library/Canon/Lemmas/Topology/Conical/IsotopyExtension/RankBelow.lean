/-
The open sets of the strata of bounded depth.
-/
import Canon.Lemmas.Topology.Conical.Maps

/-!
# Points with links of bounded rank

The points which have a chart whose link has rank less than `n` form an open set, which grows
with `n` from the empty set to the whole space.  Off the cone-locus of a chart with link of rank
`n` all points are of this kind.

## Main definitions

* `Topology.ConicallySmoothStratifiedSpace.rankBelow Y n`.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.map_mem_rankBelow`: off the cone-locus.
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

variable {Y : ConicallySmoothStratifiedSpace}

/-- The points which lie in a chart with link of rank less than `n`. -/
def rankBelow (Y : ConicallySmoothStratifiedSpace) (n : ℕ∞) : Set Y.carrier :=
  {y | ∃ φ ∈ Y.charts, φ.str.1 < n ∧ y ∈ range φ.map}

theorem range_map_subset_rankBelow {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}
    (hφ : φ ∈ Y.charts) {n : ℕ∞} (hn : φ.str.1 < n) : range φ.map ⊆ Y.rankBelow n :=
  fun _ hy => ⟨φ, hφ, hn, hy⟩

theorem isOpen_rankBelow (n : ℕ∞) : IsOpen (Y.rankBelow n) :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨φ, hφ, hn, hy⟩ =>
    ⟨range φ.map, range_map_subset_rankBelow hφ hn, (Y.str.isOpenEmbedding_map hφ).isOpen_range,
      hy⟩

theorem rankBelow_zero : Y.rankBelow 0 = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => not_lt_bot h

/-- The points off the cone-locus of a chart have charts with links of smaller rank. -/
theorem map_mem_rankBelow {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}
    (hφ : φ ∈ Y.charts) {p : EuclideanSpace ℝ (Fin φ.dim)} {c : OpenCone φ.link.carrier}
    (hc : c ≠ OpenCone.apex) : φ.map (p, c) ∈ Y.rankBelow φ.str.1 := by
  have := Y.str.compactSpace_link hφ
  obtain ⟨t, x, ht, rfl⟩ := (OpenCone.eq_apex_or_eq_mk c).resolve_left hc
  obtain ⟨η, hη, v, hv⟩ := φ.str.exists_mem_range_map x
  let n := φ.dim + (1 + η.dim)
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  obtain ⟨hσ, hσs⟩ := φ.str.isSmoothOpenEmbedding_coneChart_comp hη e
  refine ⟨_, Y.str.comp_mem_charts hφ n η.str (φ.str.compactSpace_link hη)
    ((φ.str.rank_lt_of_mem hη).trans (Y.str.rank_lt_of_mem hφ)) _
    ((Y.str.isStratifiedOpenEmbedding_map hφ).comp hσs) hσ, φ.str.rank_lt_of_mem hη,
    (e.symm (p, Real.log t, v.1), v.2), ?_⟩
  show φ.map (η.coneChart _ (e (e.symm (p, Real.log t, v.1)), v.2)) = _
  simp only [e.apply_symm_apply, BasicChart.coneChart, Real.exp_log (NNReal.coe_pos.2 ht),
    Real.toNNReal_coe, Prod.eta, hv]

end Topology.ConicallySmoothStratifiedSpace
