import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Necklace

/-!
# Crossings of a necklace

A curve crosses the necklace at a time when it meets there one circle, away from the vertices,
and passes from one of its sides to the other with non-zero speed.

## Main definitions

* `Canon.Necklace.IsCrossing`: a transversal crossing of one circle.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  (N : Necklace F n)

/-- At the time `t` the curve `u` crosses the circle `i` transversally off the vertices: read in
the band it reaches height zero with non-zero speed, at no whole or half turn. -/
def IsCrossing (u : ℝ → F) (t : ℝ) (i : ZMod n) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ γ t ∧ u =ᶠ[𝓝 t] N.band i ∘ γ ∧ (γ t).2 = 0 ∧
    deriv (fun τ => (γ τ).2) t ≠ 0 ∧ Real.sin (2 * π * (γ t).1) ≠ 0

variable {N}

/-- A crossing point is on its circle and on no other. -/
theorem IsCrossing.mem_core_iff [T2Space F] {u : ℝ → F} {t : ℝ} {i j : ZMod n}
    (h : N.IsCrossing u t i) : u t ∈ N.core j ↔ j = i := by
  obtain ⟨γ, -, he, h0, -, hs⟩ := h
  rw [he.self_of_nhds, comp_apply, ← Prod.mk.eta (p := γ t), N.mem_band_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨⟨m, hm⟩, -⟩ | ⟨⟨m, hm⟩, -⟩)
    · exact h
    · exact absurd (sin_two_pi_mul_eq_zero_iff.2 ⟨m, .inl hm⟩) hs
    · exact absurd (sin_two_pi_mul_eq_zero_iff.2 ⟨m, .inr hm⟩) hs
  · exact fun h => .inl ⟨h0, h⟩

end Canon.Necklace

end
