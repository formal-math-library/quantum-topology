/-
Framings standard at infinity of closed oriented three-manifolds.
-/
import Canon.Bordism.Basic
import Canon.Bridge.Proofs.Manifold.Parallelisable
import Canon.Lemmas.Manifold.StandardFraming.Existence

/-!
# Framings standard at infinity exist

A closed oriented three-manifold is parallelisable, so the complement of a point has a framing
standard at infinity.

## Main results

* `BordismB.ClosedOrientedManifold.exists_isStandardAtInfinity`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

/-- Framings standard at infinity exist for parametrisations into a given open set. -/
theorem exists_isStandardAtInfinity_mem (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {O : Set M.carrier} (hO : IsOpen O) {x₀ : M.carrier}
    (hx₀ : x₀ ∈ O) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → M.carrier) (r : ℝ)
      (τ : (p : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      e 0 = x₀ ∧ (∀ w, e w ∈ O) ∧ Manifold.IsStandardAtInfinity M.orientation e r τ := by
  obtain ⟨A, hA, hc⟩ := M.exists_coframe
  exact Manifold.exists_isStandardAtInfinity_of_coframe M.orientation A hA hc hO hx₀

/-- **Existence of framings standard at infinity.**  A closed connected oriented three-manifold
has a framing of the complement of any of its points which is standard at infinity. -/
theorem exists_isStandardAtInfinity (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (x₀ : M.carrier) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → M.carrier) (r : ℝ)
      (τ : (p : M.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
      e 0 = x₀ ∧ Manifold.IsStandardAtInfinity M.orientation e r τ := by
  obtain ⟨e, r, τ, h0, -, h⟩ := M.exists_isStandardAtInfinity_mem isOpen_univ (mem_univ x₀)
  exact ⟨e, r, τ, h0, h⟩

end BordismB.ClosedOrientedManifold

end
