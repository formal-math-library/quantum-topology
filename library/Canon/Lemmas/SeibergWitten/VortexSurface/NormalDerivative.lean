/-
The derivative of a normal section.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal

/-!
# The derivative of a normal section

At the zeros the derivative of a normal section does not increase lengths.
-/

open Set
open scoped ContDiff Manifold Quaternion

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

/-- At the zeros the derivative does not increase lengths. -/
theorem IsNormalSection.norm_derivMap_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hσ : IsNormalSection he u v Ω σ P B) (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) (h : ℍ[ℝ]) :
    ‖derivMap e σ p h‖ ≤ ‖h‖ := by
  set w := derivMap e σ p h
  have h1 : ‖w‖ * ‖w‖ ≤ ‖w‖ * ‖h‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← inner_normalVector]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [hσ.norm_normalVector h0 hp (hσ.imQ_mul_derivMap hn hv h0 h)]
  rcases eq_or_ne w 0 with h2 | h2
  · simp [h2]
  · exact le_of_mul_le_mul_left h1 (norm_pos_iff.2 h2)

end SeibergWitten.VortexSurface
