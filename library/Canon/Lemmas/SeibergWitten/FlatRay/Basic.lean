/-
Solutions of the Seiberg-Witten equations near a flat ray.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Basic

/-!
# Solutions near a flat ray

Let `t`, `y` and `z` be the coordinates of a flat three-manifold near a ray that starts at a zero of
the field, where the field is `(k t, (1 - k' t) y, -z)` and `k` is small. With the time as fourth
coordinate we get a field on `ℂ × ℂ`: the time and `t` are the coordinates of the first factor. We
consider solutions with one sheet of zeros, which stay near the ray, at all scales.

## Main definitions

* `SeibergWitten.FlatRay.IsFlatProfile`: the length `k` of the field along the ray.
* `SeibergWitten.FlatRay.rayFst`, `SeibergWitten.FlatRay.raySnd`, `SeibergWitten.FlatRay.rayLength`:
  the components of the field and its length.
* `SeibergWitten.FlatRay.IsRaySolution`: solutions whose zeros are within the distance one from the
  ray.
* `SeibergWitten.FlatRay.zoomForm`, `SeibergWitten.FlatRay.zoomSection`,
  `SeibergWitten.FlatRay.zoomProfile`: the same solution in coordinates of another scale.
-/

open Complex MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The function `k` and its derivatives are at most `δ` for `|t| < L`. -/
structure IsFlatProfile (δ L : ℝ) (k : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ k
  abs_iteratedDeriv_le (t : ℝ) (ht : |t| < L) (n : ℕ) (hn : n ≤ 4) : |iteratedDeriv n k t| ≤ δ

/-- The component along the first factor of the field near a ray. -/
def rayFst (k : ℝ → ℝ) (p : ℂ × ℂ) : ℝ := k p.1.im

/-- The component across the first factor of the field near a ray. -/
def raySnd (k : ℝ → ℝ) (p : ℂ × ℂ) : ℂ :=
  -(I / 2) * (conj p.2 - (deriv k p.1.im * p.2.re : ℝ))

/-- The length of the field near a ray. -/
def rayLength (k : ℝ → ℝ) (p : ℂ × ℂ) : ℝ := √(rayFst k p ^ 2 + 4 * ‖raySnd k p‖ ^ 2)

/-- A solution for the field near a ray, over a disc of radius `L`. Its zeros are at most at the
distance one from the ray, and wind once round it. The energy of compact sets over each disc of
radius one is at most `D`. -/
structure IsRaySolution (D L κ : ℝ) (k : ℝ → ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ)
    (α β : ℂ × ℂ → ℂ) : Prop where
  isSolutionOn : IsSolutionOn κ (rayFst k) (raySnd k) (ball 0 L ×ˢ ball 0 2) A α β
  sum_sq_le (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) :
    ∑ i, antiSelfDual A p i ^ 2 ≤ (8 * κ) ^ 2
  integral_le (b : ℂ) (hb : ball b 1 ⊆ ball 0 L) (Q : Set (ℂ × ℂ)) (hQ : IsCompact Q)
    (hQb : Q ⊆ ball b 1 ×ˢ ball 0 2) :
    ∫ p in Q, κ * (rayLength k p * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)|) ≤ D
  le_norm_sq (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2) (h1 : 1 ≤ ‖p.2‖) :
    ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2
  exists_phase : ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 L ×ˢ ball 0 2 | 1 < ‖p.2‖} ∧
    ∀ p ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2, 1 < ‖p.2‖ →
      α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p)

/-- The connection `A` in coordinates of scale `l` at the point `b` of the ray. -/
def zoomForm (b : ℂ) (l : ℝ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  l • A ((b, 0) + l • p)

/-- The part `η` of the spinor in coordinates of scale `l` at the point `b` of the ray. -/
def zoomSection (b : ℂ) (l : ℝ) (η : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ((√l)⁻¹ : ℝ) * η ((b, 0) + l • p)

/-- The length `k` of the field in coordinates of scale `l` at the point `t` of the ray. -/
def zoomProfile (t l : ℝ) (k : ℝ → ℝ) (x : ℝ) : ℝ := k (t + l * x) / l

end SeibergWitten.FlatRay
