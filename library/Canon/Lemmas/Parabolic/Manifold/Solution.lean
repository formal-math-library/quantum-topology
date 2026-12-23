/-
Existence of positive solutions of linear parabolic equations on a compact manifold.
-/
import Canon.Lemmas.Parabolic.Manifold.Existence
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Existence

/-!
# Linear parabolic equations on a compact manifold: the theorems

* `Parabolic.IsEllipticFamily.exists_solution`: the equation `∂u/∂t = L u` of an elliptic family
  over `[0, τ]` has a solution with any smooth initial value.
* `Parabolic.IsEllipticFamily.exists_positive_solution`: it is positive if the initial value is.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Parabolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] {τ : ℝ} {L : ℝ → (M → ℝ) → M → ℝ}

/-- **Linear parabolic existence on a compact manifold**: a smooth solution on all of `[0, τ]`
with a given smooth initial value. -/
theorem IsEllipticFamily.exists_solution (hτ : 0 < τ) (hL : IsEllipticFamily n τ L) {u₀ : M → ℝ}
    (hu₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u₀) :
    ∃ u, IsSolutionOnManifold n L 0 τ u ∧ u 0 = u₀ := by
  refine hL.exists_solution_of_local hτ (fun N S hS R τ' => ?_) hu₀
  obtain ⟨T, hT, -, C, h⟩ := QuasilinearSystem.exists_solution hS R τ'
  refine ⟨T, hT, fun t₀ ht₀ U₀ hU₀ hR => ?_⟩
  obtain ⟨U, hU, h0, -⟩ := h t₀ ht₀ U₀ hU₀ hR
  exact ⟨U, hU, h0⟩

/-- A smooth positive initial value has a smooth positive solution on all of `[0, τ]`. -/
theorem IsEllipticFamily.exists_positive_solution (hτ : 0 < τ) (hL : IsEllipticFamily n τ L)
    {u₀ : M → ℝ} (hu₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u₀) (hpos : ∀ x, 0 < u₀ x) :
    ∃ u, IsSolutionOnManifold n L 0 τ u ∧ u 0 = u₀ ∧ ∀ t ∈ Icc 0 τ, ∀ x, 0 < u t x := by
  obtain ⟨u, hu, h0⟩ := hL.exists_solution hτ hu₀
  exact ⟨u, hu, h0, fun t ht x => hu.pos hL le_rfl le_rfl (fun y => by rw [h0]; exact hpos y) ht x⟩

end Parabolic
