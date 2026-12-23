import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovFunctor

/-!
# The state of a vertex of the cube

The state of a vertex of the cube is the set of crossings at which it is one, and it determines
the vertex.
-/

namespace Canon.LinkHomology

variable {n : ℕ}

/-- A crossing is in the state of a vertex when the vertex is one there. -/
theorem mem_vertexState {v : CubeVertex n} {i : Fin n} : i ∈ vertexState v ↔ v i = true := by
  simp [vertexState]

/-- A vertex is determined by its state. -/
theorem vertexState_injective : Function.Injective (vertexState (n := n)) := fun v w h =>
  funext fun i => Bool.eq_iff_iff.2 (by rw [← mem_vertexState, h, mem_vertexState])

end Canon.LinkHomology
