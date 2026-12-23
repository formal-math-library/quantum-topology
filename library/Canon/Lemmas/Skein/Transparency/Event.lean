/-
A moving core that crosses a fixed core once.
-/
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The event of a moving core crossing a fixed one

Let `B u`, `|u| ≤ δ`, be a smooth family of germs of bands in a three-manifold in which only the
band `i₂` moves.  An *event* (`Skein.IsEvent`) is the situation in which the moving core meets
the other cores exactly once, at the time `0`, in a point of the core of the band `i₁`, and
crosses it transversally: the velocity of the moving core, its direction and the direction of
the fixed core span the tangent space.  The event is *flat* (`Skein.IsFlatEvent`) in coordinates
`χ` in which, near the common point, the moving band at the time `u` is the horizontal strip at
the height `u` along the first axis, and the fixed band is the horizontal strip at the height `0`
along the second axis.

## Main definitions

* `Skein.IsEvent I B i₁ i₂ s₁ s₂ δ`: the event.
* `Skein.IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r`: the event in flat coordinates.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **An event.**  In the family `B u`, `|u| ≤ δ`, of germs of bands only the band `i₂` moves,
and its core meets another core exactly once: at the time `0`, at its parameter `s₂`, in the
point of parameter `s₁` of the core of the band `i₁`, transversally. -/
structure IsEvent (I : ModelWithCorners ℝ E H) {n : ℕ} (B : ℝ → Fin n → ℝ × ℝ → M)
    (i₁ i₂ : Fin n) (s₁ s₂ δ : ℝ) : Prop where
  /-- The interval of times is not a point. -/
  pos : 0 < δ
  /-- The two bands of the event are different. -/
  ne : i₁ ≠ i₂
  /-- The bands depend smoothly on the time and the two variables of the band. -/
  smooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2
  /-- The bands have period `1`. -/
  periodic : ∀ u i s t, B u i (s + 1, t) = B u i (s, t)
  /-- Only the band `i₂` moves. -/
  fixed : ∀ u, ∀ i, i ≠ i₂ → B u i = B 0 i
  /-- The bands are immersed along their cores. -/
  immersed : ∀ u ∈ Icc (-δ) δ, ∀ i s,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B u i) (s, 0))
  /-- The cores lie in the interior. -/
  interior : ∀ u ∈ Icc (-δ) δ, ∀ i s, I.IsInteriorPoint (B u i (s, 0))
  /-- Each core is an embedded circle. -/
  embedded : ∀ u ∈ Icc (-δ) δ, ∀ i s s', B u i (s, 0) = B u i (s', 0) → ∃ k : ℤ, s' = s + k
  /-- The fixed cores are pairwise disjoint. -/
  disjoint : ∀ i j, i ≠ i₂ → j ≠ i₂ → i ≠ j → ∀ s s', B 0 i (s, 0) ≠ B 0 j (s', 0)
  /-- The moving core meets a fixed one only at the event. -/
  unique : ∀ u ∈ Icc (-δ) δ, ∀ i, i ≠ i₂ → ∀ s s', B u i₂ (s, 0) = B u i (s', 0) →
    u = 0 ∧ i = i₁ ∧ (∃ k : ℤ, s = s₂ + k) ∧ ∃ l : ℤ, s' = s₁ + l
  /-- The two cores meet at the event. -/
  meet : B 0 i₂ (s₂, 0) = B 0 i₁ (s₁, 0)
  /-- The moving core crosses the fixed one transversally. -/
  transverse : ∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => B q.2 i₂ (q.1, 0)) (s₂, 0) a) +
      (show E from mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => B 0 i₁ (y, 0)) s₁ c) = v

/-- **A flat event.**  An event together with coordinates `χ` about the common point in which,
for `|x|, |t|, |u| ≤ r`, the point `(s₂ + x, t)` of the moving band at the time `u` is `(x, t, u)`
and the point `(s₁ + y, t)` of the fixed band is `(t, y, 0)`. -/
structure IsFlatEvent (I : ModelWithCorners ℝ E H) {n : ℕ} (B : ℝ → Fin n → ℝ × ℝ → M)
    (χ : EuclideanSpace ℝ (Fin 3) → M) (i₁ i₂ : Fin n) (s₁ s₂ δ r : ℝ)
    : Prop extends IsEvent I B i₁ i₂ s₁ s₂ δ where
  /-- The size of the flat region is positive. -/
  radius_pos : 0 < r
  /-- The flat region lies in the interval of times. -/
  radius_le : r ≤ δ
  /-- The flat region is shorter than half a period. -/
  radius_lt : r < 1 / 2
  /-- The coordinates are smooth. -/
  chart_smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ χ
  /-- The coordinates are injective. -/
  chart_injective : Function.Injective χ
  /-- The coordinates are regular everywhere. -/
  chart_bijective : ∀ p,
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I χ p)
  /-- The moving band is flat. -/
  moving : ∀ u x t, |u| ≤ r → |x| ≤ r → |t| ≤ r → B u i₂ (s₂ + x, t) = χ !₂[x, t, u]
  /-- The fixed band is flat. -/
  fixed_flat : ∀ y t, |y| ≤ r → |t| ≤ r → B 0 i₁ (s₁ + y, t) = χ !₂[t, y, 0]

end Skein
