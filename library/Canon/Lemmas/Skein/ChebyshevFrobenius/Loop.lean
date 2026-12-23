/-
Simple closed curves of a surface, parametrised by the line, and their transverse crossings.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Parametrised simple closed curves and crossing charts

The vocabulary for two simple closed curves of a surface which cross transversally, used to move
the vertical band over one curve from above the vertical band over the other to below it, one
crossing at a time.

## Main definitions

* `Skein.KCF.IsLoop I γ`: the map `γ : ℝ → S` is a smooth simple closed curve in the interior of
  `S`, of period `1`.
* `Skein.KCF.velocity I γ t`, `Skein.KCF.IsTransverseAt I γ c t t'`: the velocity of a curve, and
  transversality of two curves at a pair of parameters.
* `Skein.KCF.IsCrossingChart I γ c ψ t₀ t₁ a`: a chart of the surface in which the two curves are
  the coordinate axes near the crossing `γ t₀ = c t₁`.
* `Skein.KCF.IsCrossingSystem I γ c ψ t₀ t₁ a`: finitely many crossing charts which account for
  all the common points of the two curves.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A parametrised smooth simple closed curve in the interior of `S`: the map `γ` is smooth, has
period `1`, has nonzero velocity everywhere, takes the same value at two parameters only if they
differ by an integer, and all its values are interior points of `S`. -/
structure IsLoop (γ : ℝ → S) : Prop where
  /-- The curve is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ
  /-- The curve has period `1`. -/
  periodic : Function.Periodic γ 1
  /-- The curve is immersed. -/
  mfderiv_ne_zero : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0
  /-- The curve is injective up to its period. -/
  eq_add_int : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k
  /-- The curve lies in the interior of `S`. -/
  isInteriorPoint : ∀ t, I.IsInteriorPoint (γ t)

/-- The velocity of a curve of `S` at the parameter `t`, as a vector of the model space. -/
def velocity (γ : ℝ → S) (t : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)

/-- The curves `γ` and `c` are transverse at the parameters `t` and `t'`, where they are meant to
meet: their velocities there are linearly independent. -/
def IsTransverseAt (γ c : ℝ → S) (t t' : ℝ) : Prop :=
  ∀ x y : ℝ, x • velocity I γ t + y • velocity I c t' = 0 → x = 0 ∧ y = 0

/-- A chart of `S` in which the curves `γ` and `c` are the coordinate axes near a crossing: `ψ` is
a smooth injective immersion of the plane into the interior of `S`; on the closed square of
half-side `a` it satisfies `ψ (x, 0) = γ (t₀ + x)` and `ψ (0, y) = c (t₁ + y)`, and the two curves
meet the image of the square only along these two arcs.  Nothing is asked about orientations. -/
structure IsCrossingChart (γ c : ℝ → S) (ψ : ℝ × ℝ → S) (t₀ t₁ a : ℝ) : Prop where
  /-- The half-side of the square is positive. -/
  pos : 0 < a
  /-- The arcs in the square are shorter than the period of the curves. -/
  lt : a < 1 / 2
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ψ
  /-- The chart is an immersion. -/
  mfderiv_injective : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ψ p)
  /-- The chart is injective. -/
  injective : Function.Injective ψ
  /-- The image of the chart lies in the interior of `S`. -/
  isInteriorPoint : ∀ p, I.IsInteriorPoint (ψ p)
  /-- The first axis is an arc of `γ`. -/
  map_left : ∀ x, |x| ≤ a → ψ (x, 0) = γ (t₀ + x)
  /-- The second axis is an arc of `c`. -/
  map_right : ∀ y, |y| ≤ a → ψ (0, y) = c (t₁ + y)
  /-- The curve `γ` meets the image of the square only along its arc. -/
  left_mem : ∀ t, γ t ∈ ψ '' (Icc (-a) a ×ˢ Icc (-a) a) → ∃ k : ℤ, |t - t₀ - k| ≤ a
  /-- The curve `c` meets the image of the square only along its arc. -/
  right_mem : ∀ t, c t ∈ ψ '' (Icc (-a) a ×ˢ Icc (-a) a) → ∃ k : ℤ, |t - t₁ - k| ≤ a

/-- The curves `γ` and `c` meet in `n` points, the `j`-th of them `γ (t₀ j) = c (t₁ j)`, each the
centre of a crossing chart `ψ j` on a square of half-side `a j`: every common point of the two
curves is one of these, and different indices give different points. -/
structure IsCrossingSystem (γ c : ℝ → S) {n : ℕ} (ψ : Fin n → ℝ × ℝ → S)
    (t₀ t₁ a : Fin n → ℝ) : Prop where
  /-- Each crossing has its chart. -/
  chart : ∀ j, IsCrossingChart I γ c (ψ j) (t₀ j) (t₁ j) (a j)
  /-- Every common point of the two curves is one of the crossings. -/
  exists_eq : ∀ t t', γ t = c t' → ∃ j, ∃ k : ℤ, t = t₀ j + k
  /-- Different indices give different crossings. -/
  injective : ∀ i j, ∀ k : ℤ, t₀ i = t₀ j + k → i = j

end Skein.KCF
