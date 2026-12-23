/-
A chart of the level about the band of a handle slide.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.PlanarCore

/-!
# Charts about the band of a handle slide

A handle slide replaces the core of the tube `i` by a band sum with a parallel of the core of the
tube `j`.  In a chart of the level about the band the parallels of the two cores are the lines
`s = 0` and `s = 1`, and the new core stays in the plane of the band.

## Main definitions

* `Links5.Cerf.IsSlideChart`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {m : ℕ}

/-- The chart `β` of the level about the unit square in the middle slice of the thickened square of
a slide of the tube `i` over the tube `j`, and the tube `V` about the new core: the new core runs
over the parallel of the core `i` at the distance `1/2`, over the square and over the parallel of
the core `j` at the distance `5/6`. -/
structure IsSlideChart (h : M → ℝ) (T : Fin m → ℝ × ℂ → M) (i j : Fin m) (V : ℝ × ℂ → M)
    (β : ℝ × ℝ × ℝ → M) (δ : ℝ) : Prop where
  /-- The box is not empty. -/
  pos : 0 < δ
  /-- The depths lie between `0` and `1`. -/
  lt_half : δ < 1 / 2
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ β (squareBox (1 / 2) δ)
  /-- The chart is injective. -/
  injOn : InjOn β (squareBox (1 / 2) δ)
  /-- The chart is immersed. -/
  mfderiv_injective : ∀ q ∈ squareBox (1 / 2) δ,
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β q)
  /-- The chart lies in the level. -/
  level : ∀ q ∈ squareBox (1 / 2) δ, h (β q) = 0
  /-- The plane `s = 0` consists of parallels of the core `i`. -/
  left : ∀ q ∈ squareBox (1 / 2) δ, q.2.1 = 0 → ∃ t : ℝ, β q = T i (t, q.1)
  /-- The plane `s = 1` consists of parallels of the core `j`. -/
  right : ∀ q ∈ squareBox (1 / 2) δ, q.2.1 = 1 → ∃ t : ℝ, β q = T j (t, (2 + q.1) / 3)
  /-- The parallels of the core `i` meet the box in the plane `s = 0` alone. -/
  eq_left : ∀ q ∈ squareBox (1 / 2) δ, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T i (t, u) → q.2.1 = 0
  /-- The parallels of the core `j` meet the box in the plane `s = 1` alone. -/
  eq_right : ∀ q ∈ squareBox (1 / 2) δ, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T j (t, u) → q.2.1 = 1
  /-- The other cores do not meet the box. -/
  ne_core : ∀ q ∈ squareBox (1 / 2) δ, ∀ k, k ≠ i → k ≠ j → ∀ t : ℝ, β q ≠ T k (t, 0)
  /-- The new core runs over the parallels and the square. -/
  core : ∀ t : ℝ, (∃ s : ℝ, V (t, 0) = T i (s, (1 / 2 : ℝ))) ∨
    (∃ x ∈ Icc (0 : ℝ × ℝ) 1, V (t, 0) = β (1 / 2, x)) ∨ ∃ s : ℝ, V (t, 0) = T j (s, (5 / 6 : ℝ))
  /-- It runs over the parallel of the core `i` outside the side of the square. -/
  exists_left : ∀ s : ℝ, (∃ t : ℝ, V (t, 0) = T i (s, (1 / 2 : ℝ))) ∨
    ∃ τ ∈ Ioo (0 : ℝ) 1, T i (s, (1 / 2 : ℝ)) = β (1 / 2, 0, τ)
  /-- It runs over the parallel of the core `j` outside the side of the square. -/
  exists_right : ∀ s : ℝ, (∃ t : ℝ, V (t, 0) = T j (s, (5 / 6 : ℝ))) ∨
    ∃ τ ∈ Ioo (0 : ℝ) 1, T j (s, (5 / 6 : ℝ)) = β (1 / 2, 1, τ)
  /-- It avoids the two sides. -/
  ne_side : ∀ t : ℝ, ∀ τ ∈ Ioo (0 : ℝ) 1, V (t, 0) ≠ β (1 / 2, 0, τ) ∧ V (t, 0) ≠ β (1 / 2, 1, τ)
  /-- In the box it is framed to the side of growing depth. -/
  framed : ∀ (t : ℝ) (x : ℝ × ℝ), (1 / 2, x) ∈ squareBox (1 / 2) δ → V (t, 0) = β (1 / 2, x) →
    ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
      IsFramed V t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (1 / 2, x) v)
  /-- Off the square it is framed as the core `i`. -/
  framed_left : ∀ t s : ℝ, V (t, 0) = T i (s, (1 / 2 : ℝ)) →
    (∀ x ∈ Icc (0 : ℝ × ℝ) 1, V (t, 0) ≠ β (1 / 2, x)) →
      IsFramed V t (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T i) (s, ((1 / 2 : ℝ) : ℂ))
        ((0 : ℝ), (1 : ℂ)))
  /-- Off the square it is framed as the core `j`. -/
  framed_right : ∀ t s : ℝ, V (t, 0) = T j (s, (5 / 6 : ℝ)) →
    (∀ x ∈ Icc (0 : ℝ × ℝ) 1, V (t, 0) ≠ β (1 / 2, x)) →
      IsFramed V t (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (T j) (s, ((5 / 6 : ℝ) : ℂ))
        ((0 : ℝ), (1 : ℂ)))

end Links5.Cerf
