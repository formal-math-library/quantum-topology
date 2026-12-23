/-
Pushing two curves of the once-punctured torus off themselves: vocabulary.
-/
import Canon.Lemmas.Skein.Punctured.Basic

/-!
# Two lifted curves which cross once, in a window

Let `c₁`, `c₂` be lifts to the plane of two simple closed curves of the once-punctured torus
which meet in one point, at the parameters `0`.  Near the common point both curves are graphs in
the direction of a vector `e` over the parameter of `c₁`; away from it each curve has a tube, the
image of `(s, y) ↦ c s + y • ν s` for a field `ν` transverse to the curve.  This file fixes that
situation as `Skein.Punctured.IsPushSetup`.  A closed curve which runs once along `c₁` and once
along `c₂`, at the distance `η` below them, is described by its coordinates `(S u, Y u)` in the
tube of `c₁`, for the part along `c₁` and the two passages through the window; the conditions
on these coordinates are collected in `Skein.Punctured.IsTrack`.

## Main definitions

* `Skein.Punctured.IsCrossing`: two lifted curves have exactly one common point modulo the
  lattice, and their velocities there are linearly independent.
* `Skein.Punctured.IsWindow`: near their common point one of two curves is a graph over the other.
* `Skein.Punctured.IsPushSetup`: the window and the tubes of two curves which cross once.
* `Skein.Punctured.IsTrack`: the coordinates of a closed curve which runs once along each of the
  two curves and crosses each of them once.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- The lifted curves `c` and `c'` have exactly one common point modulo the lattice, up to the
periods of the parameters, and their velocities at that point are linearly independent. -/
def IsCrossing (c c' : ℝ → ℝ × ℝ) : Prop :=
  ∃ s₀ t₀ : ℝ, c s₀ - c' t₀ ∈ lattice ∧
    (deriv c s₀).1 * (deriv c' t₀).2 - (deriv c s₀).2 * (deriv c' t₀).1 ≠ 0 ∧
    ∀ s t, c s - c' t ∈ lattice → (∃ j : ℤ, s = s₀ + j) ∧ ∃ k : ℤ, t = t₀ + k

/-- **The window of two curves which cross once.**  The lifted curves `d₁`, `d₂` meet, modulo
the lattice, only at the integer parameters; for `|s| < δ` the curve `d₂` is the graph
`d₂ s = d₁ s + f s • e` over `d₁` in the direction of a vector `e` transverse to both curves,
below `d₁` before the common point and above it after. -/
structure IsWindow (d₁ d₂ : ℝ → ℝ × ℝ) (e : ℝ × ℝ) (f : ℝ → ℝ) (δ : ℝ) : Prop where
  contDiff_f : ContDiff ℝ ∞ f
  δ_pos : 0 < δ
  graph : ∀ s, |s| < δ → d₂ s = d₁ s + f s • e
  det₁ : ∀ s, |s| < δ → (deriv d₁ s).1 * e.2 - (deriv d₁ s).2 * e.1 ≠ 0
  det₂ : ∀ s, |s| < δ → (deriv d₂ s).1 * e.2 - (deriv d₂ s).2 * e.1 ≠ 0
  zero : f 0 = 0
  neg : ∀ s, -δ < s → s < 0 → f s < 0
  pos : ∀ s, 0 < s → s < δ → 0 < f s
  unique : ∀ s t, d₁ s - d₂ t ∈ lattice → (∃ j : ℤ, s = j) ∧ ∃ k : ℤ, t = k

/-- **The window and the tubes of two curves which cross once.**  The lifted curves `c₁`, `c₂`
meet only at the integer parameters, modulo the lattice; for `|s| < 2 δ` the curve `c₂` is the
graph `c₂ s = c₁ s + f s • e` over `c₁`, below it before the crossing and above it after; the
fields `ν₁`, `ν₂` are smooth, periodic, transverse to the curves and equal to `e` for
`|s| < 2 δ`; and the tubes `(s, y) ↦ cᵢ s + y • νᵢ s`, `|y| < ρ`, are immersed, miss the lattice,
are injective modulo the lattice and the period, and meet each other only in the window
`|s| < δ`, where `c₁ s + y • e = c₂ s + y' • e` means `y = f s + y'`. -/
structure IsPushSetup (c₁ c₂ : ℝ → ℝ × ℝ) (w₁ w₂ : ℤ × ℤ) (e : ℝ × ℝ) (f : ℝ → ℝ)
    (ν₁ ν₂ : ℝ → ℝ × ℝ) (δ ρ : ℝ) : Prop where
  loop₁ : IsPLoop c₁ w₁
  loop₂ : IsPLoop c₂ w₂
  contDiff_f : ContDiff ℝ ∞ f
  contDiff₁ : ContDiff ℝ ∞ ν₁
  contDiff₂ : ContDiff ℝ ∞ ν₂
  periodic₁ : ∀ s, ν₁ (s + 1) = ν₁ s
  periodic₂ : ∀ s, ν₂ (s + 1) = ν₂ s
  δ_pos : 0 < δ
  δ_lt : 2 * δ < 1 / 2
  ρ_pos : 0 < ρ
  window : ∀ s, |s| < 2 * δ → c₂ s = c₁ s + f s • e
  field₁ : ∀ s, |s| < 2 * δ → ν₁ s = e
  field₂ : ∀ s, |s| < 2 * δ → ν₂ s = e
  zero : f 0 = 0
  neg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0
  pos : ∀ s, 0 < s → s < 2 * δ → 0 < f s
  det₁ : ∀ s, (deriv c₁ s).1 * (ν₁ s).2 - (deriv c₁ s).2 * (ν₁ s).1 ≠ 0
  det₂ : ∀ s, (deriv c₂ s).1 * (ν₂ s).2 - (deriv c₂ s).2 * (ν₂ s).1 ≠ 0
  speed₁ : ∀ s y, |y| < ρ → deriv c₁ s + y • deriv ν₁ s ≠ 0
  speed₂ : ∀ s y, |y| < ρ → deriv c₂ s + y • deriv ν₂ s ≠ 0
  notMem₁ : ∀ s y, |y| < ρ → c₁ s + y • ν₁ s ∉ lattice
  notMem₂ : ∀ s y, |y| < ρ → c₂ s + y • ν₂ s ∉ lattice
  inj₁ : ∀ s s' y y', |y| < ρ → |y'| < ρ →
    c₁ s + y • ν₁ s - (c₁ s' + y' • ν₁ s') ∈ lattice → y = y' ∧ ∃ k : ℤ, s' = s + k
  inj₂ : ∀ s s' y y', |y| < ρ → |y'| < ρ →
    c₂ s + y • ν₂ s - (c₂ s' + y' • ν₂ s') ∈ lattice → y = y' ∧ ∃ k : ℤ, s' = s + k
  inj₁₂ : ∀ s t y y', |y| < ρ → |y'| < ρ →
    c₁ s + y • ν₁ s - (c₂ t + y' • ν₂ t) ∈ lattice →
      ∃ k l : ℤ, |s - k| < δ ∧ t - l = s - k ∧ y = f (s - k) + y'

/-- **The coordinates of a closed curve along two curves which cross once.**  In a setup with
window function `f`, half-width `δ` and tube radius `ρ`, the curve is
`u ↦ c₁ (S u) + Y u • ν₁ (S u)` for `u` in `[a, b]`, and then runs along `c₂` at the distance
`η` below it, forwards if `ε = 1` and backwards if `ε = -1`.  For `u` in `[d, 1 - d]` it runs
along `c₁` at the distance `η` below it.  For `u` in `[a, d]` and in `[1 - d, b]` it is in the
window, with coordinates `(S u, Y u)` and `(S u - 1, Y u)` in which `c₁` is the axis `y = 0` and
`c₂` the graph of `f`; there it stays within `ρ` of one of the two curves, is immersed, leaves
and enters along `c₂` near `a` and `b`, does not meet itself or the part along `c₂`, meets `c₁`
once and `c₂` once, near the parameter `1`, and has non-zero slope relative to them there. -/
structure IsTrack (f : ℝ → ℝ) (δ ρ η ε : ℝ) (S Y : ℝ → ℝ) (a b d : ℝ) : Prop where
  contDiff_S : ContDiff ℝ ∞ S
  contDiff_Y : ContDiff ℝ ∞ Y
  η_pos : 0 < η
  η_lt : η < ρ
  d_pos : 0 < d
  d_lt : d < δ
  a_lt : a < d
  lt_b : 1 - d < b
  along : ∀ u ∈ Icc d (1 - d), S u = u ∧ Y u = -η
  near₀ : ∀ u ∈ Icc a d, |S u| < δ
  near₁ : ∀ u ∈ Icc (1 - d) b, |S u - 1| < δ
  thin₀ : ∀ u ∈ Icc a d, |Y u| < ρ ∨ |Y u - f (S u)| < ρ
  thin₁ : ∀ u ∈ Icc (1 - d) b, |Y u| < ρ ∨ |Y u - f (S u - 1)| < ρ
  regular : ∀ u ∈ Icc a b, deriv S u ≠ 0 ∨ deriv Y u ≠ 0
  leave : ∀ᶠ u in 𝓝 a, S u = S a + ε * (u - a) ∧ Y u = f (S u) - η
  enter : ∀ᶠ u in 𝓝 b, S u = S b + ε * (u - b) ∧ Y u = f (S u - 1) - η
  inj₀ : ∀ u ∈ Ico a δ, ∀ u' ∈ Ico a δ, S u = S u' → Y u = Y u' → u = u'
  inj₁ : ∀ u ∈ Ioo (1 - δ) b, ∀ u' ∈ Ioo (1 - δ) b, S u = S u' → Y u = Y u' → u = u'
  inj₀₁ : ∀ u ∈ Ico a δ, ∀ u' ∈ Ioo (1 - δ) b, S u = S u' - 1 → Y u ≠ Y u'
  avoid₀ : ∀ u ∈ Ico a δ, 0 ≤ ε * (S u - (S b - 1)) ∨ ε * (S u - S a) < 0 →
    Y u ≠ f (S u) - η
  avoid₁ : ∀ u ∈ Ioo (1 - δ) b, 0 ≤ ε * (S u - S b) ∨ ε * (S u - 1 - S a) < 0 →
    Y u ≠ f (S u - 1) - η
  avoid : ∀ s, |s| < δ → 0 ≤ ε * (s - (S b - 1)) ∨ ε * (s - S a) < 0 → f s ≠ η
  cross₁ : ∃ u₁ ∈ Ioo a b, Y u₁ = 0 ∧ deriv Y u₁ ≠ 0 ∧ ∀ u ∈ Ico a b, Y u = 0 → u = u₁
  notMem₂ : ∀ u ∈ Ico a δ, Y u ≠ f (S u)
  cross₂ : ∃ u₂ ∈ Ioo (1 - δ) b, Y u₂ = f (S u₂ - 1) ∧
    deriv (fun u => Y u - f (S u - 1)) u₂ ≠ 0 ∧
    ∀ u ∈ Ioo (1 - δ) b, Y u = f (S u - 1) → u = u₂

end Skein.Punctured
