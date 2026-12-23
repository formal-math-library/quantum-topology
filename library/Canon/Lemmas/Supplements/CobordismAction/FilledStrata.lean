import Canon.Lemmas.Supplements.CobordismAction.FilledBeads
import Canon.Lemmas.Supplements.CobordismAction.FilledStrands

/-!
# The cut region with its strands and beads filled

When the strands and the beads of the cut region are filled by discs and balls, the strand region as
a framed family over itself comes back.

## Main results

* `Supplements.mem_fillGraph_cutGraphs_iff`: the filled cut region is the strand region.
-/

open CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-- The points of the discs that fill the strands of the cut region have a first radial coordinate
that is not negative. -/
theorem zero_le_of_mem_cap {z : FramedGraph l}
    (h : z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (cutGraphs len l 2)) :
    0 ≤ z.1.1.1 0 := by
  obtain ⟨zS, hS, s, u, -, -, e, -⟩ := h
  obtain ⟨v, t, c, -, h₀, f, -⟩ := mem_cutGraphs_two_iff.1 hS
  rw [e]
  show 0 ≤ zS.1.1.1 0 + Function.extend ![1, 2, 3, 4] s 0 0
  rw [← show extendZero 7 (strandCurve v t).1 = zS.1.1.1 from congrArg Prod.fst f,
    Function.extend_apply' _ _ _ (by decide), Pi.zero_apply, add_zero]
  exact h₀

/-- **The cut region with its strands and beads filled is the strand region**, over the part where
the lines through the centres of the gaps are strands. -/
theorem mem_fillGraph_cutGraphs_iff {z : FramedGraph l} (hq : z.1.1.2.1 ∈ labelledRegion len) :
    z ∈ fillGraph (cutGraphs len l 0) (cutGraphs len l 2) (cutGraphs len l 3) ↔
      z ∈ filledRegion l := by
  constructor
  · rintro ((h | ⟨h, h₁⟩) | ⟨h, h₀⟩)
    · exact (mem_strandComplement_cutGraphs_iff.1 h).1
    · exact (mem_filledRegion_iff_strand (h₁.trans_lt one_pos) (zero_le_of_mem_cap h) hq).2 h
    · exact mem_filledRegion_of_ball (h₀.trans_lt one_pos) h
  · intro h
    rcases le_or_gt (z.1.1.1 0) 0 with h₀ | h₀
    · exact Or.inr ⟨(mem_filledRegion_iff_bead (h₀.trans_lt one_pos) hq).1 h, h₀⟩
    rcases le_or_gt (z.1.1.1 1) 0 with h₁ | h₁
    · exact Or.inl (Or.inr ⟨(mem_filledRegion_iff_strand (h₁.trans_lt one_pos) h₀.le hq).1 h, h₁⟩)
    · exact Or.inl (Or.inl (mem_strandComplement_cutGraphs_iff.2 ⟨h, h₀.le, h₁.le⟩))

end Supplements
