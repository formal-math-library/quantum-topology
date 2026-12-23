/-
Two strands of the shadows of a system of curves over a box of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.Shadow

/-!
# Two strands over a box of a fibre chart

The local pictures of a second Reidemeister move between the shadows of two systems of curves
in a fibred manifold are stated with the notions of this file: in a box of the base chart of a
fibre chart the shadows are two strands, graphs over the first coordinate, one above the other
in the fibre chart, which are disjoint or cross exactly twice.

## Main definitions

* `Skein.Fibred.InWindow`: a parameter of a curve lies in a window of parameters, up to
  integers.
* `Skein.Fibred.IsTwoStrandBox`: the shadows of a system of curves meet a box of the base chart
  in two strands only, along which the first coordinate is strictly monotone.
* `Skein.Fibred.StrandsDisjoint`, `Skein.Fibred.StrandsCrossTwice`: the two strands do not meet,
  respectively meet exactly twice, near the middle of the box.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The parameter `s` of the `l`-th curve lies, up to an integer, in the open window of half
width `w` about the parameter `s₀` of the `k`-th curve. -/
def InWindow {n : ℕ} (k : Fin n) (s₀ w : ℝ) (l : Fin n) (s : ℝ) : Prop :=
  l = k ∧ ∃ m : ℤ, |s - m - s₀| < w

/-- **Two strands over a box.**  Read in the fibre chart `ψ` over the chart `e` of the base, the
shadows of the curves `c` meet the box `|x| ≤ ℓ`, `|y| ≤ h` of the plane in two strands only:
the window of half width `w` about the parameter `s₁` of the `i`-th curve and the window about
the parameter `s₂` of the `j`-th curve.  Along each window the first coordinate of the shadow is
strictly monotone, increasing if the sign `ε₁` (`ε₂`) is `1` and decreasing if it is `-1`, and
runs from beyond one vertical side of the box to beyond the other; where it lies in `[-ℓ, ℓ]`
the second coordinate is less than `h` in absolute value; the two windows are disjoint, also up
to integers; and all the points of the first window lie above all the points of the second one
in the fibre chart if `ζ = 1`, below them if `ζ = -1`. -/
structure IsTwoStrandBox (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (c : Fin n → ℝ → M) (i j : Fin n)
    (s₁ s₂ w ℓ h ε₁ ε₂ ζ : ℝ) : Prop where
  /-- The windows have positive width. -/
  pos_width : 0 < w
  /-- The windows are shorter than a period. -/
  width_lt : w < 1 / 2
  /-- The box has positive width. -/
  pos_length : 0 < ℓ
  /-- The box has positive height. -/
  pos_height : 0 < h
  /-- The direction of the first strand is a sign. -/
  sign₁ : ε₁ = 1 ∨ ε₁ = -1
  /-- The direction of the second strand is a sign. -/
  sign₂ : ε₂ = 1 ∨ ε₂ = -1
  /-- The order of the heights is a sign. -/
  sign_height : ζ = 1 ∨ ζ = -1
  /-- The two windows are disjoint, also up to integers. -/
  disjoint : ¬ (i = j ∧ ∃ m : ℤ, |s₂ + m - s₁| ≤ 2 * w)
  /-- The first strand lies over the domain of the chart. -/
  mem_source₁ : ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), p (c i s) ∈ e.source
  /-- The second strand lies over the domain of the chart. -/
  mem_source₂ : ∀ s ∈ Set.Icc (s₂ - w) (s₂ + w), p (c j s) ∈ e.source
  /-- The first coordinate is strictly monotone along the first strand. -/
  deriv_pos₁ : ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), 0 < ε₁ * deriv (fun s => e (p (c i s)) 0) s
  /-- The first coordinate is strictly monotone along the second strand. -/
  deriv_pos₂ : ∀ s ∈ Set.Icc (s₂ - w) (s₂ + w), 0 < ε₂ * deriv (fun s => e (p (c j s)) 0) s
  /-- The first strand starts beyond a vertical side of the box. -/
  left₁ : ε₁ * e (p (c i (s₁ - w))) 0 < -ℓ
  /-- The first strand ends beyond the other vertical side of the box. -/
  right₁ : ℓ < ε₁ * e (p (c i (s₁ + w))) 0
  /-- The second strand starts beyond a vertical side of the box. -/
  left₂ : ε₂ * e (p (c j (s₂ - w))) 0 < -ℓ
  /-- The second strand ends beyond the other vertical side of the box. -/
  right₂ : ℓ < ε₂ * e (p (c j (s₂ + w))) 0
  /-- Between the vertical sides the first strand stays inside the box. -/
  abs_lt₁ : ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), |e (p (c i s)) 0| ≤ ℓ → |e (p (c i s)) 1| < h
  /-- Between the vertical sides the second strand stays inside the box. -/
  abs_lt₂ : ∀ s ∈ Set.Icc (s₂ - w) (s₂ + w), |e (p (c j s)) 0| ≤ ℓ → |e (p (c j s)) 1| < h
  /-- Only the two windows have shadows in the box. -/
  only : ∀ l s, p (c l s) ∈ e.source → |e (p (c l s)) 0| ≤ ℓ → |e (p (c l s)) 1| ≤ h →
    InWindow i s₁ w l s ∨ InWindow j s₂ w l s
  /-- The first strand lies above (`ζ = 1`) or below (`ζ = -1`) the second. -/
  height : ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), ∀ s' ∈ Set.Icc (s₂ - w) (s₂ + w),
    0 < ζ * (chartHeight ψ (c i s) - chartHeight ψ (c j s'))

/-- The shadows of the two strands of a box do not meet. -/
def StrandsDisjoint (p : M → F) {n : ℕ} (c : Fin n → ℝ → M) (i j : Fin n) (s₁ s₂ w : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), ∀ s' ∈ Set.Icc (s₂ - w) (s₂ + w), p (c i s) ≠ p (c j s')

/-- The shadows of the two strands of a box meet exactly twice, at points whose first coordinate
in the chart `e` is less than `d` in absolute value. -/
def StrandsCrossTwice (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    {n : ℕ} (c : Fin n → ℝ → M) (i j : Fin n) (s₁ s₂ w d : ℝ) : Prop :=
  ∃ t₁ t₂ t₁' t₂' : ℝ, t₁ ∈ Set.Icc (s₁ - w) (s₁ + w) ∧ t₂ ∈ Set.Icc (s₁ - w) (s₁ + w) ∧
    t₁' ∈ Set.Icc (s₂ - w) (s₂ + w) ∧ t₂' ∈ Set.Icc (s₂ - w) (s₂ + w) ∧ t₁ ≠ t₂ ∧
    p (c i t₁) = p (c j t₁') ∧ p (c i t₂) = p (c j t₂') ∧
    |e (p (c i t₁)) 0| < d ∧ |e (p (c i t₂)) 0| < d ∧
    ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), ∀ s' ∈ Set.Icc (s₂ - w) (s₂ + w), p (c i s) = p (c j s') →
      (s = t₁ ∧ s' = t₁') ∨ (s = t₂ ∧ s' = t₂')

end Skein.Fibred
