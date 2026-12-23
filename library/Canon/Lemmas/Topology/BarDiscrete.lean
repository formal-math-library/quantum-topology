/-
The middles of the edges of the classifying space of a discrete monoid do not move.
-/
import Canon.Lemmas.Topology.BarEdge

/-!
# Edges of the classifying space of a discrete monoid

In the classifying space of a monoid with the discrete topology, the middles of the edges of
different elements cannot be joined through middles of edges: a family `γ t` of elements of the
monoid, indexed by the unit interval, for which the middle of the edge of `γ t` depends
continuously on `t`, has `γ 0 = γ 1`
(`Monoid.classifyingSpace.eq_of_continuous_cell_single_mid`).
-/

universe u

noncomputable section

namespace Monoid.classifyingSpace

open BarSimplex

variable {M : Type u} [Monoid M] [TopologicalSpace M] [DiscreteTopology M]

/-- For a monoid with the discrete topology: if the middle of the edge of `γ t` depends
continuously on `t` in the unit interval, then `γ 0 = γ 1`. -/
theorem eq_of_continuous_cell_single_mid (γ : unitInterval → M)
    (h : Continuous fun t => cell (single (γ t)) mid) : γ 0 = γ 1 := by
  classical
  by_contra hne
  let φ : C(M, ℝ) := ⟨fun m => if m = γ 0 then 1 else 0, continuous_of_discreteTopology⟩
  have hw : Continuous fun t => weight φ (cell (single (γ t)) mid) := (weight φ).continuous.comp h
  have key : ∀ t, weight φ (cell (single (γ t)) mid) = (φ 1 + φ (γ t)) / 2 :=
    fun t => weight_cell_single_mid φ (γ t)
  have h0 : weight φ (cell (single (γ 0)) mid) = (φ 1 + 1) / 2 := by
    rw [key]
    show (φ 1 + if γ 0 = γ 0 then (1 : ℝ) else 0) / 2 = _
    rw [if_pos rfl]
  have h1 : weight φ (cell (single (γ 1)) mid) = (φ 1 + 0) / 2 := by
    rw [key]
    show (φ 1 + if γ 1 = γ 0 then (1 : ℝ) else 0) / 2 = _
    rw [if_neg (Ne.symm hne)]
  have hmem : (φ 1 + 1 / 2) / 2 ∈
      Set.Icc (weight φ (cell (single (γ 1)) mid)) (weight φ (cell (single (γ 0)) mid)) := by
    rw [h0, h1]
    constructor <;> linarith
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hw hmem
  have ht' : (φ 1 + φ (γ t)) / 2 = (φ 1 + 1 / 2) / 2 := (key t).symm.trans ht
  have h2 : φ (γ t) = 1 / 2 := by linarith
  have h3 : (if γ t = γ 0 then (1 : ℝ) else 0) = 1 / 2 := h2
  split_ifs at h3 <;> norm_num at h3

end Monoid.classifyingSpace

end
