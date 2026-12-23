import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A birth inserted in a function

`IsBirth G G' s s' a c ψ` says that in the chart `ψ` the function `G` is the model without
critical points, `G'` the one with a birth of the signs `s`, `s'`, both rescaled by `a` and
raised by `c`, and that the two functions agree elsewhere.

## Main results

* `IsBirth.eq_of_notMem`: the functions agree outside the ball of radius `46`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- In the chart `ψ`, `G'` is `G` with a birth inserted. -/
structure IsBirth (G G' : M → ℝ) (s s' a c : ℝ) (ψ : OpenPartialHomeomorph M Space) : Prop where
  sq : s ^ 2 = 1
  sq' : s' ^ 2 = 1
  scale_pos : 0 < a
  mem_atlas : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  closedBall_subset : closedBall 0 128 ⊆ ψ.target
  eq_flat : ∀ x ∈ ψ.source, G x = a * flat s s' (ψ x) + c
  eq_height : ∀ x ∈ ψ.source, G' x = a * height s s' 0 (ψ x) + c
  eq_outside : ∀ x ∉ ψ.source, G' x = G x

omit [IsManifold (𝓡 3) ∞ M] in
/-- Outside the ball in which the cut-off lives the two functions agree. -/
theorem IsBirth.eq_of_notMem {G G' : M → ℝ} {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M Space}
    (h : IsBirth G G' s s' a c ψ) {x : M} (hx : x ∉ ψ.source ∩ ψ ⁻¹' ball 0 46) :
    G' x = G x := by
  by_cases hxs : x ∈ ψ.source
  · rw [h.eq_height x hxs, h.eq_flat x hxs, height_zero_eq_flat]
    have h46 : (46 : ℝ) ≤ ‖ψ x‖ := not_lt.1 fun hlt => hx ⟨hxs, mem_ball_zero_iff.2 hlt⟩
    nlinarith
  · exact h.eq_outside x hxs

end Canon
