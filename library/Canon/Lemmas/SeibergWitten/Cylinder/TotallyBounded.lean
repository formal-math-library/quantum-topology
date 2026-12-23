/-
Sets with Cauchy subsequences are totally bounded.
-/
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sets with Cauchy subsequences are totally bounded

* `SeibergWitten.Cylinder.totallyBounded_of_forall_subseq_cauchySeq`: a set in which every sequence
  has a Cauchy subsequence is totally bounded.
-/

open Filter

namespace SeibergWitten.Cylinder

/-- A set in a complete space in which every sequence has a Cauchy subsequence is totally
bounded. -/
theorem totallyBounded_of_forall_subseq_cauchySeq {X : Type*} [PseudoMetricSpace X]
    [CompleteSpace X] {s : Set X}
    (h : ∀ x : ℕ → X, (∀ n, x n ∈ s) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (x ∘ φ)) :
    TotallyBounded s := by
  have hc : IsSeqCompact (closure s) := fun y hy => by
    choose x hx hd using fun n : ℕ => Metric.mem_closure_iff.1 (hy n) (1 / (n + 1)) (by positivity)
    obtain ⟨φ, hφ, hcau⟩ := h x hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
    exact ⟨a, isClosed_closure.mem_of_tendsto ha
      (Eventually.of_forall fun n => subset_closure (hx _)), φ, hφ,
      (tendsto_iff_of_dist (squeeze_zero (fun n => dist_nonneg) (fun n => (hd (φ n)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))).2 ha⟩
  exact hc.totallyBounded.subset subset_closure

end SeibergWitten.Cylinder
