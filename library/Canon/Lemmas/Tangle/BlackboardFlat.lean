/-
A framed tangle with the blackboard framing near the end points of its arcs carries the framing
`(0, -1, 0)` near its bottom face and near its top face.
-/
import Canon.Lemmas.Tangle.LevelCut

namespace FramedTangleB

variable {a c : ℕ}

/-- A framed tangle whose framing is `(0, -1, 0)` near the end points of its arcs has this
framing vector at all its points near its bottom face and near its top face. This is the
framed companion of `TangleB.HasVerticalEnds.isVerticalAt`. -/
theorem HasBlackboardEnds.isFlatAt {T : FramedTangleB a c} (h : T.HasBlackboardEnds) {z₀ : ℝ}
    (hz₀ : z₀ = 0 ∨ z₀ = T.height) : T.IsFlatAt z₀ := by
  obtain ⟨ρ, hρ, H⟩ := h.exists_pos_forall_mem_framing
  refine ⟨ρ, hρ, fun q hq hlt => H q hq ?_⟩
  rw [abs_lt] at hlt
  rcases hz₀ with rfl | rfl
  · exact Or.inl (by linarith [hlt.2])
  · exact Or.inr (by linarith [hlt.1])

end FramedTangleB
