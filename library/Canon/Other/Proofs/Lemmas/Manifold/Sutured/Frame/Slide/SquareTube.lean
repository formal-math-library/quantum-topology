import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic

/-!
# Tubes about the part of a square under its top arc

Coordinates are `(Y + X i, s)`, where `Y + X i` runs through a quadrant of the square, the imaginary
axis along the core and the real one along the edge, and `s` leaves the square. Near `Y = 0` they
are those of the finger. Nothing depends on `s` but the discs, and the top arc is `X = a Y`.

## Main definitions

* `Canon.Sutured.squareBox`
* `Canon.Sutured.Frame.IsSquareTube`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The box of a square under the profile `a`: `0 ≤ Y ≤ r + δ`, `-δ ≤ X ≤ max (a Y) 0 + δ`,
`|s| ≤ δ`. -/
def squareBox (a : ℝ → ℝ) (r δ : ℝ) : Set (ℂ × ℝ) :=
  {p | p.1.re ∈ Icc 0 (r + δ) ∧ p.1.im ∈ Icc (-δ) (max (a p.1.re) 0 + δ) ∧ |p.2| ≤ δ}

/-- The closed part of the quadrant under the profile, in the square itself. -/
def underProfile (a : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {p | 0 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.im ≤ a p.1.re ∧ p.2 = 0}

/-- A tube about the part of the square `D` of the ray of `v` under the arc `A₀` of the sheet
through the finger at the level `T`, read at the scale `c`. -/
structure Frame.IsSquareTube (F : Frame O P) (φ : N → ℂ) (e : OpenPartialHomeomorph (ℂ × ℝ) N)
    (v : ℂ) (T c : ℝ) (W : Set N) (D A₀ : Set N) (a : ℝ → ℝ) (c₁ η r δ τ : ℝ) (C : Finset ℝ)
    (f : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  small : 0 < δ ∧ δ ≤ η ∧ η < r ∧ η ≤ 1 ∧ T / c + δ < 1 ∧ 1 ≤ c₁
  contDiff_profile : ContDiff ℝ ∞ a
  antitone_profile : Antitone a
  profile_left : ∀ Y ≤ η, a Y = T / c
  profile_edge : a r = 0 ∧ (∀ Y < r, 0 < a Y) ∧ ∀ Y, r < Y → a Y < 0
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target
  pos_iff : ∀ p ∈ f.source, 0 < P.height (f p) ↔ 0 < p.1.im
  eq_zero_iff : ∀ p ∈ f.source, P.height (f p) = 0 ↔ p.1.im = 0
  box_subset : squareBox a r δ ⊆ f.source
  target_subset : f.target ⊆ W
  /-- Near `Y = 0` the finger. -/
  finger : ∀ p ∈ squareBox a r δ, p.1.re ≤ η →
    f p = e (((1 + p.1.re / c₁ : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I) * v, c * p.1.im)
  core_neg : ∀ p ∈ squareBox a r δ, 0 ≤ p.1.im → 0 < p.1.re → ∀ j, F.core j (f p) < 0
  off_discs : ∀ p ∈ squareBox a r δ, 0 ≤ p.1.im → p.2 ≠ 0 → f p ∉ discSet P F.core F.disc
  sheet_iff : ∀ p ∈ squareBox a r δ, 0 ≤ p.1.im → (φ (f p) = 1 ↔ φ (f (p.1, 0)) = 1)
  /-- Above the profile there is no other sheet. -/
  top_iff : ∀ p ∈ squareBox a r δ, 0 ≤ p.1.im → a p.1.re ≤ p.1.im →
    (φ (f p) = 1 ↔ p.1.im = a p.1.re)
  regular : ∀ p ∈ squareBox a r δ, 0 ≤ p.1.im → φ (f p) = 1 →
    fderiv ℝ (fun z => (φ (f (z, p.2))).im) p.1 ≠ 0
  transverse : ∀ p ∈ squareBox a r δ, p.1.im = 0 → φ (f p) = 1 →
    fderiv ℝ (fun z => (φ (f (z, p.2))).im) p.1 1 ≠ 0
  suture_iff : ∀ p ∈ squareBox a r δ, p.1.im = 0 → (P.sign (f p) = 0 ↔ p.1.re ∈ C)
  sutures_between : ∀ Y ∈ C, η < Y ∧ Y < r
  /-- Off the finger the square does not meet it. -/
  apart : ∀ p ∈ squareBox a r δ, η / 2 ≤ p.1.re → ∀ q : ℂ × ℝ,
    ‖q.1‖ ≤ 1 + δ → q.2 ∈ Icc (-δ) (T / c + δ) → e (q.1, c * q.2) ≠ f p
  image_arc : f '' {p ∈ underProfile a | p.1.im = a p.1.re} = A₀
  image_under : f '' underProfile a ⊆ D
  /-- Off the arc the part under it is open in the square. -/
  under_open : ∀ z ∈ f '' underProfile a, z ∉ A₀ → ∀ᶠ z' in 𝓝 z, z' ∈ D → z' ∈ f '' underProfile a
  /-- What is reached from the finger above the arc is not under it. -/
  above_disjoint : ∀ ρ ∈ Icc (1 : ℝ) 4, ∀ x ∈ Ioc T c,
    Disjoint (connectedComponentIn (D \ A₀) (e ((ρ : ℂ) * v, x))) (f '' underProfile a)
  /-- The side of the sheet beyond the end of the arc. -/
  side : τ ≠ 0 ∧ (∀ᶠ Y : ℝ in 𝓝[>] r, ∀ s : ℝ, |s| ≤ δ → 0 < τ * (φ (f ((Y : ℂ), s))).im) ∧
    ∀ᶠ z in 𝓝 (f ((r : ℂ), 0)), z ∈ D → z ∉ f '' underProfile a → 0 < τ * (φ z).im

end Canon.Sutured

end
