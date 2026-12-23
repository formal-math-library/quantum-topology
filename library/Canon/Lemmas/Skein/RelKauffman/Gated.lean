/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Skein.Kauffman.StandardCrossing

/-!
# Gated families of bands in the cylinder

The relative framed links of the cylinder `D² × I` with `2n` standard framed points on its lateral
surface are studied through closed families of bands of `ℝ³`: a relative link is closed up by `n`
fixed planar strips outside the cylinder, which join the framed points in adjacent pairs.  A
closed family of bands which contains these strips, and lies otherwise in a box inside the
cylinder, is called *gated*; its part inside the cylinder is a relative link.

## Main definitions

* `Skein.RelKauffmanCylinder.IsOuterStrips`: the fixed outer strips.
* `Skein.RelKauffmanCylinder.IsGated`: gated families of bands.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

/-- The framed point at which the `l`-th outer strip begins. -/
def gateA {n : ℕ} (l : Fin n) : Fin (2 * n) := ⟨2 * l, by omega⟩

/-- The framed point at which the `l`-th outer strip ends. -/
def gateB {n : ℕ} (l : Fin n) : Fin (2 * n) := ⟨2 * l + 1, by omega⟩

/-- The open box inside the cylinder in which the variable part of a gated family lies. -/
def arena : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 < (7 / 8) ^ 2 ∧ |p 2 - 1 / 2| < 3 / 8}

/-- **The outer strips.**  The `l`-th strip `σ l` is a smooth planar strip in the plane `z = 1/2`,
parametrised on `[0, 1] × [-1, 1]`: for `x ≤ 1/4` it is the radial collar of the framed point
`gateA l`, of radius `3/4 + x`, so that it leaves the cylinder at `x = 1/4` through that framed
point, along its direction; for `1/4 < x < 3/4` it lies outside the cylinder; for `x ≥ 3/4` it is
the radial collar of the framed point `gateB l`, of radius `7/4 - x`, so that it enters the
cylinder at `x = 3/4` against the direction of that framed point.  The strips are embedded and
pairwise disjoint. -/
structure IsOuterStrips {n : ℕ} (θ : Fin (2 * n) → ℝ) (w : ℝ) (σ : Fin n → ℝ × ℝ → E3) :
    Prop where
  /-- The strips are smooth. -/
  contDiff : ∀ l, ContDiff ℝ ∞ (σ l)
  /-- The strips are immersed. -/
  injective_fderiv : ∀ l x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
    Function.Injective (fderiv ℝ (σ l) (x, t))
  /-- The strips are embedded and pairwise disjoint. -/
  inj : ∀ l l' x x' t t', 0 ≤ x → x ≤ 1 → 0 ≤ x' → x' ≤ 1 → |t| ≤ 1 → |t'| ≤ 1 →
    σ l (x, t) = σ l' (x', t') → l = l' ∧ x = x' ∧ t = t'
  /-- The strips lie in the plane at mid-height. -/
  planar : ∀ l x t, σ l (x, t) 2 = 1 / 2
  /-- The strip begins as the collar of its first framed point. -/
  start : ∀ l x t, x ≤ 1 / 4 → σ l (x, t) = collar (θ (gateA l)) w (3 / 4 + x) t
  /-- The strip ends as the collar of its second framed point. -/
  finish : ∀ l x t, 3 / 4 ≤ x → σ l (x, t) = collar (θ (gateB l)) w (7 / 4 - x) (-t)
  /-- In between the strip is outside the cylinder. -/
  outside : ∀ l x t, 1 / 4 < x → x < 3 / 4 → |t| ≤ 1 →
    1 < σ l (x, t) 0 ^ 2 + σ l (x, t) 1 ^ 2

/-! ### Gated families -/

/-- The parameter `s` of the `i`-th band lies, modulo `1`, in the piece `[a, b]` of one of the
windows of the band: `s = tW l + cW l x + m` for a window `l` of the band `i`, some `x` in
`[a, b]` and some integer `m`. -/
def InWindow {n k : ℕ} (iW : Fin n → Fin k) (tW cW : Fin n → ℝ) (a b : ℝ) (i : Fin k) (s : ℝ) :
    Prop :=
  ∃ (l : Fin n) (m : ℤ) (x : ℝ), iW l = i ∧ a ≤ x ∧ x ≤ b ∧ s = tW l + cW l * x + m

/-- **Gated families.**  The family of closed bands `Ψ` of `ℝ³` is *gated* by the outer strips
`σ`, with the window data `iW`, `tW`, `cW`, `eW`:

* every strip `σ l` is a lengthwise full-width piece of the band `iW l`, with the orientation of
  the band: `Ψ (iW l) (tW l + cW l x, eW l t) = σ l (x, t)` for `x` in `[0, 1]`, where
  `eW l = ± 1` and `cW l * eW l > 0`;
* beyond the two ends of a window, for the strip parameter `x` in `[-1/16, 0]` and in
  `[1, 17/16]`, the band is a lengthwise piece of the collar of the strip, of full or smaller
  width: the *collar pieces*, at the radii from `11/16` to `3/4`;
* further on, for `x` in `[-1/8, -1/16]` and in `[17/16, 9/8]`, the core of the band has the
  vertical projection of the core of the collar, at any height: the *transit pieces*, over the
  radii from `5/8` to `11/16`;
* every point of the bands outside the windows lies in the arena, and every point of the cores
  outside the windows, the collar pieces and the transit pieces lies over the open disc of
  radius `5/8`.

So all crossings of the vertical projection of the cores lie over that disc. -/
structure IsGated {n : ℕ} (σ : Fin n → ℝ × ℝ → E3) {k : ℕ} (Ψ : Fin k → ℝ × ℝ → E3)
    (iW : Fin n → Fin k) (tW cW eW : Fin n → ℝ) : Prop where
  /-- The bands are pairwise disjoint embedded closed bands. -/
  band : IsBandFamily 𝓘(ℝ, E3) Ψ
  /-- The windows keep the orientation of the band. -/
  sign : ∀ l, 0 < cW l * eW l ∧ |eW l| = 1
  /-- The strips are windows of the bands. -/
  window : ∀ l x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
    Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, t)
  /-- Beyond a window the band is a piece of the collar, of full or smaller width. -/
  collar : ∀ l x, (-(1 / 16) ≤ x ∧ x ≤ 0) ∨ (1 ≤ x ∧ x ≤ 17 / 16) →
    ∃ π : ℝ, 0 < π ∧ π ≤ 1 ∧ ∀ t, |t| ≤ 1 →
      Ψ (iW l) (tW l + cW l * x, eW l * t) = σ l (x, π * t)
  /-- Further on the core runs over the core of the collar. -/
  transit : ∀ l x, (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
    vertProj (Ψ (iW l) (tW l + cW l * x, 0)) = vertProj (σ l (x, 0))
  /-- Outside the windows the bands lie in the arena. -/
  inner : ∀ i s t, |t| ≤ 1 → ¬ InWindow iW tW cW 0 1 i s → Ψ i (s, t) ∈ arena
  /-- Outside the extended windows the cores lie over the disc of radius `5/8`. -/
  core : ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
    Ψ i (s, 0) 0 ^ 2 + Ψ i (s, 0) 1 ^ 2 < (5 / 8) ^ 2

/-! ### The cores of the collars -/

/-- The squared distance from the axis of a point of a radial collar is the square of the
radius. -/
theorem collar_sq_add_sq (θ w r t : ℝ) :
    collar θ w r t 0 ^ 2 + collar θ w r t 1 ^ 2 = r ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (θ + w * t)
  simp only [collar, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (r ^ 2) * h

/-- The cores of the radial collars of two framed points with standard angles meet, seen from
above, only if the two framed points are one and the radii agree: two of the angles do not
differ by a multiple of `2π`. -/
theorem IsStdAngles.eq_of_vertProj_collar_eq {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}
    (hθ : IsStdAngles θ w) {i i' : Fin (2 * n)} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : vertProj (collar (θ i) w r 0) = vertProj (collar (θ i') w r' 0)) :
    i = i' ∧ r = r' := by
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  simp only [vertProj, collar, mul_zero, add_zero, Fin.isValue, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have hrr : r = r' := by
    have h2 : r ^ 2 = r' ^ 2 := by
      have c1 := Real.cos_sq_add_sin_sq (θ i)
      have c2 := Real.cos_sq_add_sin_sq (θ i')
      calc r ^ 2 = (r * Real.cos (θ i)) ^ 2 + (r * Real.sin (θ i)) ^ 2 := by
            linear_combination (-(r ^ 2)) * c1
        _ = (r' * Real.cos (θ i')) ^ 2 + (r' * Real.sin (θ i')) ^ 2 := by rw [e0, e1]
        _ = r' ^ 2 := by linear_combination (r' ^ 2) * c2
    exact (sq_eq_sq₀ hr.le hr'.le).1 h2
  refine ⟨?_, hrr⟩
  subst hrr
  have hc : Real.cos (θ i) = Real.cos (θ i') := mul_left_cancel₀ hr.ne' e0
  have hs : Real.sin (θ i) = Real.sin (θ i') := mul_left_cancel₀ hr.ne' e1
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hw := hθ.pos
  have key : ∀ j j' : Fin (2 * n), j < j' → ∀ z : ℤ, θ j - θ j' ≠ 2 * Real.pi * z := by
    intro j j' hjj z hz
    have h1 := hθ.gap j j' hjj
    have h2 := hθ.wrap j j'
    have h3 : (-1 : ℝ) < z := by nlinarith [Real.pi_pos]
    have h4 : (z : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have h5 : (-1 : ℤ) < z := by exact_mod_cast h3
    have h6 : z < 0 := by exact_mod_cast h4
    omega
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd hz (key i i' hlt z)
  · exact heq
  · refine absurd ?_ (key i' i hgt (-z))
    rw [Int.cast_neg]
    linarith

end RelKauffmanCylinder

end Skein
