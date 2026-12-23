import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Perturbation
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Position

/-!
# Brackets of Y-graphs are combinations of insertion brackets

A bracket of disjoint Y-graphs in a homology sphere is presented by the heights of a layout, and
so it is spanned by insertion brackets with as many insertions as there are Y-graphs.

## Main results

* `Canon.yGraphBrackets_subset_span_insertionBrackets`
* `Canon.yGraphFiltration_le_span_insertionBrackets`
-/

noncomputable section

namespace Canon

open BraidGroup

/-- The bracket of `d` disjoint Y-graphs is a combination of insertion brackets with `d`
insertions. -/
theorem yGraphBrackets_subset_span_insertionBrackets (d : ℕ) :
    yGraphBrackets ℚ d ⊆
      (Submodule.span ℚ (insertionBrackets d) : Set (HomologySphereClass →₀ ℚ)) := by
  rintro x ⟨M, e, τ, N, hY, hN, rfl⟩
  obtain ⟨L, P, φ, h⟩ := YGraphModel.exists_switchLayout hY hN
  exact P.surgeryAlternatingSum_mem_span φ N h

/-- The Y-graph filtration lies in the span of the insertion brackets of the same degree. -/
theorem yGraphFiltration_le_span_insertionBrackets (d : ℕ) :
    yGraphFiltration ℚ d ≤ Submodule.span ℚ (insertionBrackets d) :=
  Submodule.span_le.2 (yGraphBrackets_subset_span_insertionBrackets d)

end Canon

end
