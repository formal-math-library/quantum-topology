/-
Solutions of the Seiberg-Witten equations whose zeros tend to a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Basic

/-!
# Solutions whose zeros tend to a ray

For a fixed field and large perturbations the zeros of a solution tend to a curve. We describe what
this says at a fixed scale near a flat ray, where nothing is known yet about smaller scales.

## Main definition

* `SeibergWitten.FlatRay.IsNearRay`: solutions of bounded energy whose zeros are very near the ray.
-/

open Complex MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- A solution for the field near a ray, over a disc of radius `L`. At the distance `η` from the ray
and further away it is near the field, so that it has no zeros there, and its phase winds once round
the ray. The integral of its curvature divided by `κ` is at most `D`. So is its energy over discs of
radius one, except near the point `0` of the ray, where the field may have a zero. -/
structure IsNearRay (D η L κ : ℝ) (k : ℝ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (α β : ℂ × ℂ → ℂ) :
    Prop where
  isSolutionOn : IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β
  integral_le (b : ℂ) (hb : ball b 1 ⊆ ball 0 L) (h2 : 2 ≤ |b.im|) (Q : Set (ℂ × ℂ))
    (hQ : IsCompact Q) (hQb : Q ⊆ ball b 1 ×ˢ ball 0 2) :
    ∫ p in Q, κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤ D
  integral_curvature_le (Q : Set (ℂ × ℂ)) (hQ : IsCompact Q) (hQL : Q ⊆ ball 0 L ×ˢ ball 0 2) :
    ∫ p in Q, ∑ i, ∑ j, |curvature A i j p| ≤ D * κ
  norm_sub_le (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) (hη : η ≤ ‖p.2‖) :
    |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p| ≤ ‖p.2‖ / 16 ∧
      ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16
  exists_phase : ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 L ×ˢ ball 0 2 | 1 < ‖p.2‖} ∧
    ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2, 1 < ‖p.2‖ →
      α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p)

/-- Zeros that are nearer to the ray are near. -/
theorem IsNearRay.mono {D η η' L κ : ℝ} {k : ℝ → ℝ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}
    (h : IsNearRay D η L κ k A α β) (hη : η ≤ η') : IsNearRay D η' L κ k A α β where
  isSolutionOn := h.isSolutionOn
  integral_le := h.integral_le
  integral_curvature_le := h.integral_curvature_le
  norm_sub_le p hp hp' := h.norm_sub_le p hp (hη.trans hp')
  exists_phase := h.exists_phase

end SeibergWitten.FlatRay
