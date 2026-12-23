/-
The relative twist of two families of bands with the same cores.
-/
import Canon.Lemmas.Skein.RelTwist.Thickening

/-!
# The relative twist of framings on common cores

Two families of annuli and Möbius bands `b` and `g` in an oriented three-manifold with the same
cores differ by the number of full turns which the bands of `g` make about the cores relative
to the bands of `b`.  This file states this relation without global coordinates along the
cores.

* `Skein.IsThickeningAt o b N s`: the map `N` of `ℝ³` is, near the point `(s, 0, 0)`, an
  orientation preserving extension of the band `b` from the plane of the first two coordinates.
* `Skein.HasRelTwist o b g k`: the bands of `g` make `k i` full turns about the `i`-th core
  relative to the bands of `b`.  The turning is recorded by a continuous angle along each core;
  at a parameter `s` the angle is either read exactly in some thickening of `b i` at `s`, or it
  is a multiple of `2π` and the band of `g` does not leave the core in the direction opposite to
  the band of `b`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The map `N` of `ℝ³` is a **thickening of the band `b` at the parameter `s`** of its core: it
is smooth at the point `(s, 0, 0)`, it is the band on the plane of the first two coordinates
near this point, and it preserves orientation there. -/
def IsThickeningAt (o : Manifold.Orientation I M) (b : ℝ × ℝ → M)
    (N : EuclideanSpace ℝ (Fin 3) → M) (s : ℝ) : Prop :=
  ContMDiffAt (𝓡 3) I ∞ N !₂[s, 0, 0] ∧
    (∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), N !₂[q.1, q.2, 0] = b q) ∧
    (Manifold.Orientation.euclidean 3).PreservesAt o N !₂[s, 0, 0]

/-- The bands of the family `g` make `k i` full turns about the `i`-th core **relative to** the
bands of the family `b` with the same cores.  For every `i` there is a continuous angle `θ`
along the core which increases by `2π k i` once around, such that at every parameter `s` either
the direction in which the band `g i` leaves the core is, read in some thickening of `b i` at
`s`, the direction of angle `θ s` in the plane of the last two coordinates, up to a multiple of
the direction of the core, or `θ s` is a multiple of `2π` and the direction in which `g i`
leaves the core is not opposite to that of `b i`, up to a multiple of the direction of the
core. -/
def HasRelTwist (o : Manifold.Orientation I M) (b g : Fin n → ℝ × ℝ → M) (k : Fin n → ℤ) :
    Prop :=
  ∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ (∀ s, θ (s + 2 * Real.pi) = θ s + 2 * Real.pi * k i) ∧
    ∀ s, (∃ N, IsThickeningAt o (b i) N s ∧ ∃ a r : ℝ, 0 < r ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
          mfderiv (𝓡 3) I N !₂[s, 0, 0]
            (!₂[a, r * Real.cos (θ s), r * Real.sin (θ s)] : EuclideanSpace ℝ (Fin 3))) ∨
      ((∃ m : ℤ, θ s = 2 * Real.pi * m) ∧ ¬ ∃ a r : ℝ, 0 < r ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
          a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1, 0) : ℝ × ℝ) : E) -
            r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E))

end Skein
