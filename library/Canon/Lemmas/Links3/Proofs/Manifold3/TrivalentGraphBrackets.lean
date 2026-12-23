import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.ClosureBracket
import Canon.Lemmas.Clasper.GraphLink.Admissible
import Canon.Published3.Manifold3.TrivalentGraphBrackets

/-!
# The values of the trivalent graphs

The proofs span a space by the alternating sums of the links along trivalent graphs with `2 n`
vertices.  These graphs have `3 n` edges, and in the graded piece of degree `3 n` of Ohtsuki's
filtration the space becomes the span of the official values of the graphs.

## Main results

* `Published3.Links.map_graphBrackets_eq`: this comparison.
-/

open Manifold3

namespace Published3.Links

/-- The alternating sums of the links along trivalent graphs with `2 n` vertices lie in the step
`3 n` of the filtration. -/
theorem graphBrackets_le (n : ℕ) : graphBrackets n ≤ asFiltration ℚ (3 * n) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨G, L, T, ends, marked, -, h, hx⟩
  exact h.mem_asFiltration hx

/-- **The space of the proofs becomes the span of the values of the graphs** with `3 n` edges. -/
theorem map_graphBrackets_eq (n : ℕ) :
    ((graphBrackets n).submoduleOf (asFiltration ℚ (3 * n))).map (Submodule.mkQ _) =
      Submodule.span ℚ {y : OhtsukiGradedPiece (3 * n) |
        ∃ G ends marked, IsTrivalentGraphBracket G ends marked y} := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have key : ∀ z ∈ graphBrackets n, ∀ hz : z ∈ asFiltration ℚ (3 * n),
        Submodule.mkQ ((asFiltration ℚ (3 * n + 1)).submoduleOf (asFiltration ℚ (3 * n))) ⟨z, hz⟩ ∈
          Submodule.span ℚ {y : OhtsukiGradedPiece (3 * n) |
            ∃ G ends marked, IsTrivalentGraphBracket G ends marked y} := by
      intro z hz
      refine Submodule.span_induction (fun z hz hm => ?_) (fun _ => ?_)
        (fun z w hz hw ihz ihw hm => ?_) (fun c z hz ihz hm => ?_) hz
      · obtain ⟨G, L, T, ends, marked, -, h, hx⟩ := hz
        exact Submodule.subset_span ⟨G, ends, marked, L, T, ⟨z, hm⟩, h, hx, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (ihz (graphBrackets_le n hz)) (ihw (graphBrackets_le n hw))
      · exact Submodule.smul_mem _ c (ihz (graphBrackets_le n hz))
    exact key x.1 hx x.2
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨G, ends, marked, L, T, x, h, hx, rfl⟩
    refine ⟨x, Submodule.subset_span ⟨G, L, T, ends, marked, ?_, h, hx⟩, rfl⟩
    obtain ⟨hl, hd, -, -, -, σ, -⟩ := h
    have h1 := Fintype.card_congr ends
    have h2 := Fintype.card_congr σ
    simp [hl, hd] at h1 h2
    omega

end Published3.Links
