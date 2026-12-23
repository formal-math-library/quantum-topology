/-
Exact fields for a line that slides with a given speed.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingField
import Canon.Manifold.CompactIsotopy

/-!
# Lines that slide

An isotopy moves the fields of a path of exact fields with one frame, and part of one of their
lines. For each place on the way and each speed we want an exact field for which the surface of the
moving line is holomorphic.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsSlidingLine`: lines that slide.
* `SeibergWitten.HeegaardPlug.IsSpeedFamily`: fields for all places and speeds.
-/

open Manifold Metric Set SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The points near the part `a ≤ t ≤ b` of the line `z = 0`, for coordinates `(z, t)`. -/
def lineBox (a b η : ℝ) : Set (ℂ × ℝ) := ball 0 η ×ˢ Ioo (a - η) (b + η)

/-- The isotopy `Θ` with the velocity `Z` moves the fields `K s`. In the coordinates `n` it moves
the line `z = 0` of these fields for `a ≤ t ≤ b` only. Along the moved line the fields have length
one, to second order. -/
structure IsSlidingLine (K : ℝ → ExactField o) (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (Z : ℝ → M → Fin 3 → ℝ) (n : ℂ × ℝ → M) (a b η : ℝ) : Prop where
  isIsotopy : IsCompactlySupportedIsotopy (𝓡 3) Θ
  frame_eq (s : ℝ) : (K s).frame = (K 0).frame
  pullback_form (s : ℝ) : pullback (𝓡 3) (𝓡 3) (Θ s) (K s).form = (K 0).form
  velocity_eq (s : ℝ) (y : M) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s y) s (1 : ℝ) =
    (K 0).vector (Z s (Θ s y)) (Θ s y)
  isLocalDiffeomorphAt (p : ℂ × ℝ) (hp : p ∈ lineBox a b η) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n p
  injOn : InjOn n (lineBox a b η)
  exists_smul_eq (t : ℝ) (ht : t ∈ Ioo (a - η) (b + η)) : ∃ c : ℝ,
    (K 0).vector ((K 0).field (n (0, t))) (n (0, t)) =
      c • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (0, t) ((0 : ℂ), (1 : ℝ))
  dotProduct_self (s t : ℝ) (ht : t ∈ Ioo (a - η) (b + η)) : let y := Θ s (n (0, t))
    (K s).field y ⬝ᵥ (K s).field y = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (K s).field y ⬝ᵥ (K s).field y) y = 0
  cross_eq_zero (s t : ℝ) (ht : t ∈ Ioo (a - η) (b + η)) (h : t ∉ Icc a b) :
    let y := Θ s (n (0, t))
    Z s y ⨯₃ (K s).field y = 0

/-- The exact field `G s r` belongs to the line at the place `s` when it moves with the speed `r`.
For `r = 0` it is the field `K s`. It differs from this field near the moving part of the line only,
and it is such that the surface of the moving line is holomorphic. -/
structure IsSpeedFamily (K : ℝ → ExactField o) (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (Z : ℝ → M → Fin 3 → ℝ) (n : ℂ × ℝ → M) (a b η : ℝ) (G : ℝ → ℝ → ExactField o) : Prop where
  frame_eq (s r : ℝ) : (G s r).frame = (K 0).frame
  eq_static (s : ℝ) : G s 0 = K s
  contMDiff_form : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun q : (ℝ × ℝ) × M => formField (K 0).frame (G q.1.1 q.1.2).form q.2
  form_eq (s r : ℝ) (y : M)
    (hy : y ∉ n '' (closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2))) :
    (G s r).form (Θ s y) = (K s).form (Θ s y)
  field_eq (s r t : ℝ) (ht : t ∈ Ioo (a - η) (b + η)) : let y := Θ s (n (0, t))
    let x := r • (Z s y ⨯₃ (K s).field y)
    √(1 + x ⬝ᵥ x) • (G s r).field y = (K s).field y + x ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (G s r).field y ⬝ᵥ (G s r).field y) y = 0
  exists_norm_le : ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ y,
    (∀ k, ‖frameDeriv (K 0).frame k (fun y => (G s r).field y - (K s).field y) y‖ ≤ C * |r|) ∧
    let x := r • (Z s (Θ s y) ⨯₃ (K s).field (Θ s y))
    let d := ‖√(1 + x ⬝ᵥ x) • (G s r).field (Θ s y) - ((K s).field (Θ s y) + x)‖
    d ≤ C * |r| ∧ ∀ p ∈ closedBall 0 (η / 2) ×ˢ Icc (a - η / 2) (b + η / 2), n p = y →
      d ≤ C * |r| * ‖p.1‖

end SeibergWitten.HeegaardPlug
