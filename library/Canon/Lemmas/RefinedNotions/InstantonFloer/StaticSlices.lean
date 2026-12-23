/-
The static slices near a parameter and a time belong to one vertex.
-/
import Canon.InstantonFloer.CubeFamily

/-!
# The static slices near one parameter and one time

Over the families of metrics of a cube a piece lasts one unit of time.  So near one translation of the
pieces and one time all slices without a piece in progress belong to the same vertex.

## Main result

* `RefinedNotions.InstantonFloer.eventually_sliceVertex_eq`
-/

open SingularInstanton
open scoped Topology

namespace RefinedNotions.InstantonFloer

variable {N : ℕ}

/-- **Near one parameter and one time** the slices without a piece in progress belong to one vertex:
to that of half a unit of time earlier for all pieces. -/
theorem eventually_sliceVertex_eq (v u : Fin N → Fin 2) (τ₀ : Fin N → ℝ) (t₀ : ℝ) :
    ∀ᶠ q : (Fin N → ℝ) × ℝ in 𝓝 (τ₀, t₀), IsStatic (differing v u) q.1 q.2 →
      sliceVertex v u q.1 q.2 = sliceVertex v u (fun i => τ₀ i + 1 / 2) t₀ := by
  have h1 (i : Fin N) : ∀ᶠ q : (Fin N → ℝ) × ℝ in 𝓝 (τ₀, t₀),
      |q.2 - q.1 i - (t₀ - τ₀ i)| < 1 / 2 := by
    have h2 : Continuous fun q : (Fin N → ℝ) × ℝ => |q.2 - q.1 i - (t₀ - τ₀ i)| := by fun_prop
    exact h2.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [Filter.eventually_all.2 h1] with q hq hs
  funext i
  by_cases hi : v i = u i
  · simp [sliceVertex, hi]
  have h2 := abs_lt.1 (hq i)
  unfold sliceVertex
  rcases hs i (by simp [differing, hi]) with h | h
  · rw [if_pos h, if_pos (by linarith)]
  · rw [if_neg (by linarith), if_neg (by linarith)]

end RefinedNotions.InstantonFloer
