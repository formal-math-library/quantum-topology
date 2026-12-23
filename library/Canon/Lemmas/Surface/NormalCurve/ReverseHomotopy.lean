/-
Free homotopies of closed curves which are run backwards.
-/
import Canon.Lemmas.Surface.NormalCurve

/-!
# Free homotopies and reversed curves

Closed curves are maps of the line with period `1`, and a free homotopy of closed curves
(`Surface.LoopHomotopic`) is a homotopy through such maps.  The curve `γ` run backwards is
`s ↦ γ (-s)`; curve systems are compared up to renumbering and reversing their curves, the
direction of a curve being recorded by a sign `ε = ±1` and the curve `s ↦ γ (ε * s)`.

## Main results

* `Surface.LoopHomotopic.comp_mul`: a free homotopy from `γ` to `γ'` gives a free homotopy from
  `s ↦ γ (ε * s)` to `s ↦ γ' (ε * s)`, for `ε = 1` and for `ε = -1`.
-/

namespace Surface

variable {X : Type*} [TopologicalSpace X] {γ γ' : ℝ → X}

/-- A free homotopy of closed curves gives a free homotopy of the two curves both run forwards
or both run backwards. -/
theorem LoopHomotopic.comp_mul (h : LoopHomotopic γ γ') {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    LoopHomotopic (fun s => γ (ε * s)) fun s => γ' (ε * s) := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  refine ⟨fun p => H (p.1, ε * p.2), hH.comp (by fun_prop), fun t => h0 _, fun t => h1 _,
    fun u t => ?_⟩
  rcases hε with rfl | rfl
  · simp only [one_mul]
    exact hp u t
  · have e : (-1 : ℝ) * (t + 1) + 1 = -1 * t := by ring
    change H (u, -1 * (t + 1)) = H (u, -1 * t)
    rw [← hp u (-1 * (t + 1)), e]

end Surface
