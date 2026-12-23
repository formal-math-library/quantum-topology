/-
Cut-off functions of different size near a zero of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinPiece
import Canon.Lemmas.SeibergWitten.ZeroLine.Static

/-!
# Pieces of different size near a zero

Near a zero of the perturbation solutions of the Seiberg-Witten equations change on the length
`1 / √fieldSize`, and everything else changes on the length of the perturbation. So we estimate
small variations on pieces of this size.

## Main definitions

* `SeibergWitten.VortexSurface.HasPieces`: a function that is cut into such pieces.
* `SeibergWitten.ZeroLine.IsZeroPiece`: the cut-off function of one piece.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The square of the function `η` is the sum of the squares of cut-off functions of different size,
which is `(Λ / ρ) ^ 2` up to constants. Near each of them small variations of the pair `(A, φ)`
satisfy the estimates `HasSmallSquares` and `HasSmallMeans`, and all of them together are bounded by
the linearised equations. -/
def VortexSurface.HasPieces [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ) (K τ ρ : ℝ) (η Λ : ℝ → Y → ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → ℝ → Y → ℝ) (l : ι → ℝ),
    (∀ t y, ∑ i, ξ i t y ^ 2 = η t y ^ 2) ∧ ∑ i, l i ≤ K ∧
    (∀ p, ({i | p ∈ tsupport fun p : ℝ × Y => ξ i p.1 p.2}.ncard : ℝ) ≤ K) ∧
    (∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
      ∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) V / l i) ^ 2 ≤
        K * (pathMean e V ^ 2 + pathMean e (pathHessian he u 1 A φ V) ^ 2)) ∧
    ∀ i, 0 < l i ∧ l i ≤ 1 ∧ (∀ t y, (t, y) ∈ tsupport (fun p : ℝ × Y => ξ i p.1 p.2) →
      Λ t y ^ 2 ≤ K * (ρ ^ 2 * l i) ∧ ρ ^ 2 * l i ≤ K * Λ t y ^ 2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ i p.1 p.2) ∧
      HasLocalSquares he u v m K (ρ ^ (1 / 2 + τ)) (ρ ^ τ) (l i) (fun _ _ => 1) (ξ i) Λ A φ ∧
      HasLocalMeans he u K (l i) (ξ i) Λ A φ

/-- The function `ξ` cuts off at a part of the region `D` of the size `l`, where the perturbation is
at most a multiple of `‖μ‖ l`. There `Λ` is the size of the spinor, up to constants. -/
structure ZeroLine.IsZeroPiece (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (D : Set (ℝ × ℂ))
    (f : ℝ × ℂ → Y) (μ : ℂ) (c : ℝ → ℝ) (K l : ℝ) (ξ Λ : ℝ → Y → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2
  abs_le (t : ℝ) (y : Y) (j : Fin 4) : |ξ t y| ≤ 1 ∧ l * |pathDeriv e ξ t y (unit j)| ≤ K
  subset : tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆ {p | p.2 ∈ f '' D}
  exists_near : ∃ s : ℝ, ∀ t, ∀ p ∈ D, (t, f p) ∈ tsupport (fun p : ℝ × Y => ξ p.1 p.2) →
    |p.1 - s| ≤ K * l ∧ ‖p.2‖ ≤ K * l ∧ |c p.1| ≤ K * (‖μ‖ * l) ∧
      Λ t (f p) ≤ K * √(fieldSize (c p.1) μ p.2) ∧ √(fieldSize (c p.1) μ p.2) ≤ K * Λ t (f p)

end SeibergWitten
