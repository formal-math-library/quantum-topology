/-
The data of the plane model of a crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneModel

/-!
# The data of the plane model of a crossing

`Skein.KCF.IsPlaneData` collects what the plane model `Skein.KCF.planeModel` of a crossing needs:
the crossing of two different bands of a family in a ball (`Skein.KCF.IsCrossing`), and
reparametrisations `S₁`, `S₂` of the cores of the two bands which are affine, with the speeds of
the crossing, on the window of the model.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The data of the plane model of a crossing: the bands `b i₁` and `b i₂`, `i₁ ≠ i₂`, cross in
the ball `φ` as in `Skein.KCF.IsCrossing`, and `S₁`, `S₂` are smooth reparametrisations of the
line with nowhere zero derivative which shift by `1` or `-1` when the variable grows by `1` and
which are, on the window `|x - 1/2| ≤ 5/16`, the affine functions `x ↦ t₁ + c₁ (8 (x - 1/2))`,
`y ↦ t₂ + c₂ (8 (y - 1/2))` which read the two bands in the ball. -/
structure IsPlaneData (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) (S₁ S₂ : ℝ → ℝ) : Prop where
  /-- The two bands cross in the ball. -/
  crossing : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂
  /-- The two bands are different. -/
  ne : i₁ ≠ i₂
  /-- The first reparametrisation is smooth. -/
  contDiff₁ : ContDiff ℝ ∞ S₁
  /-- The first reparametrisation has nowhere zero derivative. -/
  deriv_ne₁ : ∀ x, deriv S₁ x ≠ 0
  /-- The first reparametrisation shifts by `1` or `-1` over a period. -/
  shift₁ : ∃ m : ℤ, |m| = 1 ∧ ∀ x, S₁ (x + 1) = S₁ x + m
  /-- The first reparametrisation is affine on the window. -/
  window₁ : ∀ x, |x - 1 / 2| ≤ 5 / 16 → S₁ x = t₁ + c₁ * (8 * (x - 1 / 2))
  /-- The second reparametrisation is smooth. -/
  contDiff₂ : ContDiff ℝ ∞ S₂
  /-- The second reparametrisation has nowhere zero derivative. -/
  deriv_ne₂ : ∀ y, deriv S₂ y ≠ 0
  /-- The second reparametrisation shifts by `1` or `-1` over a period. -/
  shift₂ : ∃ m : ℤ, |m| = 1 ∧ ∀ y, S₂ (y + 1) = S₂ y + m
  /-- The second reparametrisation is affine on the window. -/
  window₂ : ∀ y, |y - 1 / 2| ≤ 5 / 16 → S₂ y = t₂ + c₂ * (8 * (y - 1 / 2))

end Skein.KCF
