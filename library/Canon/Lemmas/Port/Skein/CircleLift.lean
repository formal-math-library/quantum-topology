import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting loops of the circle to the real line

A loop `ℝ → Circle` of period one that is injective modulo the period has no periodic lift through
`Circle.exp`, while having a periodic lift is invariant under homotopy of periodic loops.
-/

open Real Set

namespace Port

/-- Every continuous map from a simply connected, locally path-connected space to the circle has a
continuous lift to the real line. -/
theorem exists_continuous_circleExp_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {g : A → Circle} (hg : Continuous g) :
    ∃ θ : A → ℝ, Continuous θ ∧ ∀ a, Circle.exp (θ a) = g a := by
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hg⟩ a₀
    (Complex.arg (g a₀)) (Circle.exp_arg _)
  exact ⟨F, F.continuous, congrFun hF⟩

/-- A continuous real function on a connected space all of whose values are integral multiples of
`2π` is constant. -/
theorem eq_of_forall_mem_two_pi_multiples {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, ∃ n : ℤ, f x = n * (2 * π)) (x y : X) :
    f x = f y := by
  wlog hxy : f x ≤ f y generalizing x y
  · exact (this y x (le_of_not_ge hxy)).symm
  obtain ⟨m, hm⟩ := h x
  obtain ⟨n, hn⟩ := h y
  by_contra hne
  have hmn : m < n := by
    have : (m : ℝ) * (2 * π) < n * (2 * π) := hm ▸ hn ▸ lt_of_le_of_ne hxy hne
    exact_mod_cast lt_of_mul_lt_mul_right this two_pi_pos.le
  have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  obtain ⟨z, hz⟩ := intermediate_value_univ x y hf
    (show f x + π ∈ Icc (f x) (f y) from ⟨by linarith [pi_pos], by rw [hm, hn]; nlinarith [pi_pos]⟩)
  obtain ⟨k, hk⟩ := h z
  have h2 : ((2 * (k - m) - 1 : ℤ) : ℝ) * π = 0 := by push_cast; linear_combination hz - hk + hm
  rcases mul_eq_zero.1 h2 with h0 | h0
  · have : (2 * (k - m) - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  · exact pi_ne_zero h0

end Port
