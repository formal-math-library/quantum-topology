/-
Parts of graphs over the height, moved down.
-/
import Canon.Lemmas.Tangle.GraphBraid.Product

/-!
# Parts of graphs over the height

Between two heights the points of a graph, with their velocities or with their framing, moved
down to the bottom, are those of the graph of the shifted curve.

## Main results

* `StatementNotions.BlowDown.mem_graphRays_shift`, `mem_graphFrames_shift`
-/

open Set Real

noncomputable section

namespace StatementNotions.BlowDown

open TangleB.Curve (graphRays graphFrames)

/-- The part of a graph between two heights, moved down, is the graph of the shifted curve. -/
theorem mem_graphRays_shift {H h z₀ : ℝ} (h0 : 0 ≤ z₀) (h1 : z₀ + h ≤ H) (P : ℝ → ℝ × ℝ)
    (d : Bool) (p v : ℝ × ℝ × ℝ) :
    (p + (0, 0, z₀), v) ∈ graphRays H P d ∧ p.2.2 ∈ Icc 0 h ↔
      (p, v) ∈ graphRays h (fun z => P (z + z₀)) d := by
  obtain ⟨x, y, z⟩ := p
  simp only [graphRays, mem_ofPred_eq, Prod.mk_add_mk, add_zero, Prod.mk.injEq,
    deriv_comp_add_const]
  constructor
  · rintro ⟨⟨z', -, k, hk, ⟨rfl, rfl, e⟩, rfl⟩, hz⟩
    subst e
    exact ⟨z, hz, k, hk, ⟨rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨z', hz, k, hk, ⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨⟨z + z₀, ⟨by linarith [hz.1], by linarith [hz.2]⟩, k, hk, ⟨rfl, rfl, rfl⟩, rfl⟩, hz⟩

/-- The part of a framed graph between two heights, moved down. -/
theorem mem_graphFrames_shift {H h z₀ : ℝ} (h0 : 0 ≤ z₀) (h1 : z₀ + h ≤ H) (P : ℝ → ℝ × ℝ)
    (θ : ℝ → ℝ) (p v : ℝ × ℝ × ℝ) :
    (p + (0, 0, z₀), v) ∈ graphFrames H P θ ∧ p.2.2 ∈ Icc 0 h ↔
      (p, v) ∈ graphFrames h (fun z => P (z + z₀)) (fun z => θ (z + z₀)) := by
  obtain ⟨x, y, z⟩ := p
  simp only [graphFrames, mem_ofPred_eq, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z', -, ⟨rfl, rfl, e⟩, rfl⟩, hz⟩
    subst e
    exact ⟨z, hz, ⟨rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨z', hz, ⟨rfl, rfl, rfl⟩, rfl⟩
    exact ⟨⟨z + z₀, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hz⟩

end StatementNotions.BlowDown

end
