/-
Composites of diffeomorphisms that turn the points of a handle about its axis.
-/
import Canon.Lemmas.Manifold.IsotopyClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields

/-!
# Composites of windings

The lines of a handle are turned about its axis in several steps, one after another.

## Main definition

* `SeibergWitten.HeegaardPlug.IsWindingPath`: an isotopy of three-space that turns the points about
  the axis, and all points near the axis by the same angle.

## Main results

* `SeibergWitten.HeegaardPlug.IsWinding.trans`: two windings.
* `SeibergWitten.HeegaardPlug.IsWindingPath.trans`: **two isotopies**, each with its clock.
-/

open Manifold Metric
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Two windings**, one after another. -/
theorem IsWinding.trans {r l : ℝ}
    {Ψ Ψ' : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (h : IsWinding r l Ψ) (h' : IsWinding r l Ψ') : IsWinding r l (Ψ.trans Ψ') where
  sq_add_sq p := (h'.sq_add_sq _).trans (h.sq_add_sq p)
  apply_two p hp := by
    have h1 := h.apply_two p hp
    exact (h'.apply_two (Ψ p) (by rwa [h.sq_add_sq, h1])).trans h1
  abs_apply_two_lt p hp := h'.abs_apply_two_lt _ (h.abs_apply_two_lt p hp)
  apply_two_eq_zero p hp := h'.apply_two_eq_zero _ (h.apply_two_eq_zero p hp)

/-- The isotopy `ψ` turns the points of a handle about its axis. The inner part is turned by the
angles `2 π α s`. -/
structure IsWindingPath (r l C : ℝ) (α : ℝ → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) : Prop where
  isIsotopy : IsCompactlySupportedIsotopy (𝓡 3) ψ
  isWinding (s : ℝ) : IsWinding r l (ψ s)
  apply_eq (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hr : √(p 0 ^ 2 + p 1 ^ 2) ≤ r)
    (hp : |p 2| ≤ 2 * l) : ψ s p = !₂[
      Real.cos (2 * π * α s) * p 0 - Real.sin (2 * π * α s) * p 1,
      Real.sin (2 * π * α s) * p 0 + Real.cos (2 * π * α s) * p 1, p 2]
  apply_of_le (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : C ≤ ‖p‖) : ψ s p = p

/-- **Two windings**, one after another, each with its clock. -/
theorem IsWindingPath.trans {r l C : ℝ} {α β σ τ : ℝ → ℝ}
    {ψ φ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (h : IsWindingPath r l C α ψ) (h' : IsWindingPath r l C β φ) (hσ : ContDiff ℝ ∞ σ)
    (hτ : ContDiff ℝ ∞ τ) (hσ0 : σ 0 = 0) (hτ0 : τ 0 = 0) :
    IsWindingPath r l C (fun s => α (σ s) + β (τ s)) fun s => (ψ (σ s)).trans (φ (τ s)) where
  isIsotopy := h.isIsotopy.trans h'.isIsotopy hσ hτ hσ0 hτ0
  isWinding s := (h.isWinding _).trans (h'.isWinding _)
  apply_eq s p hr hp := by
    have h1 := (h.isWinding (σ s)).apply_two p (.inl hr)
    have h2 := h'.apply_eq (τ s) (ψ (σ s) p) (by rwa [(h.isWinding _).sq_add_sq]) (by rwa [h1])
    have h3 := h.apply_eq (σ s) p hr hp
    change φ (τ s) (ψ (σ s) p) = _
    rw [h2, h3, mul_add, Real.cos_add, Real.sin_add]
    ext i
    fin_cases i
    · simp
      ring
    · simp
      ring
    · rfl
  apply_of_le s p hp := by
    change φ (τ s) (ψ (σ s) p) = p
    rw [h.apply_of_le _ p hp, h'.apply_of_le _ p hp]

/-- The points of a large ball stay in it. -/
theorem IsWindingPath.apply_mem_ball {r l C B : ℝ} {α : ℝ → ℝ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (h : IsWindingPath r l C α ψ) (hB : C ≤ B) (s : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 B) : ψ s p ∈ ball 0 B := by
  by_contra h1
  rw [mem_ball_zero_iff, not_lt] at h1
  have h2 : ψ s p = p := (ψ s).injective (h.apply_of_le s _ (hB.trans h1))
  rw [h2] at h1
  exact (mem_ball_zero_iff.1 hp).not_ge h1

end SeibergWitten.HeegaardPlug
