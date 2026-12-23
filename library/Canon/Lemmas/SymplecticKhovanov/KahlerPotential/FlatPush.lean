/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Flat
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Push

/-!
# Pushes by a Morse function in a submanifold of a Hermitian space

## Main result

* `EmbeddedKahler.IsCompactExactLagrangian.eventually_push`: the push of a compact exact Lagrangian
  submanifold by a Morse function meets it in the critical points, and the degrees are the indices.
-/

open Filter Topology KahlerPotential

namespace EmbeddedKahler

/-- **The push by a Morse function**, for the form of a Hermitian space: the Hamiltonian flow of a
Morse function moves a compact exact Lagrangian submanifold so that after a short time it meets its
image in the critical points, transversely, and the Maslov degree of such a point is its index. -/
theorem IsCompactExactLagrangian.eventually_push {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : E → ℝ} {Y L P : Set E} {i : E → ℕ} {Ψ : ℝ → E → E}
    (hL : IsCompactExactLagrangian Y L) (hf : SymplecticKhovanov.IsMorseOn L f P i)
    (hΨ : IsExactHamiltonianIsotopy Y (fun _ => f) Ψ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), L ∩ Ψ t '' L = P ∧
      (∀ p ∈ P, tangent L p ⊓ tangent (Ψ t '' L) p = ⊥) ∧
      ∀ p ∈ P, ∀ (a b : ℝ) (k : ℤ), |b - a| < 1 / 2 →
        HasMaslovDegree Y p (tangent L p) a (tangent (Ψ t '' L) p) b k → k = i p :=
  ((isCompactExactLagrangian_flat.2 hL).eventually_push isKahlerPotential_flat hf
    (isExactHamiltonianIsotopy_flat.2 hΨ)).mono fun _ h => ⟨h.1, h.2.1, fun p hp a b k hab hk =>
      h.2.2 p hp a b k hab <| hk.imp fun _ => .imp fun _ => .imp fun _ h =>
        ⟨h.1.linearIndependent, h.2⟩⟩

end EmbeddedKahler
