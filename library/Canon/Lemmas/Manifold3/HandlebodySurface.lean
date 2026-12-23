/-
The boundary surface of the standard handlebody of genus `g` is the closed surface of genus `g`.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TorusType

/-!
# The boundary surface of a handlebody

The standard handlebody of genus `g` is the product of the disc with `g` holes and the interval
`[0, 1]`. Its boundary surface consists of the top, the bottom and the walls over the `g + 1`
boundary circles of the disc with holes. Folding each wall out flat, into the hole or beyond the
outer circle, turns the boundary surface into the double of a slightly larger disc with `g`
holes, and a homeomorphism of the plane carries that disc with holes to the unit disc with the
holes of `Surface.standard g`.

## Main results

* `Manifold3.nonempty_homeomorph_frontier_handlebody_standard`: the frontier of
  `Manifold3.handlebody g` is homeomorphic to `Surface.standard g`.
* `Manifold3.isOfType_frontier_handlebody`: it is a closed orientable surface of genus `g`.

## Implementation

The construction lives in the namespace `Manifold3.HandlebodyBoundary`. The wall over the outer
circle `‖z‖ = g + 1` is folded out along the rays from the midpoint `(g - 1) / 2` of the centres
of the holes, up to the circle of radius `2 g + 2` about the midpoint; the wall over the circle
`‖z - k‖ = 1 / 4` is folded into the hole, down to the circle `‖z - k‖ = 1 / 6`
(`Manifold3.HandlebodyBoundary.collar`). The general statement that such a folding identifies the
boundary of a product with an interval with a double is `exists_homeomorph_collarDouble`. A radial
squeeze about the midpoint followed by a similarity (`Manifold3.HandlebodyBoundary.toStd`) carries
the enlarged disc with holes onto the unit disc with the holes of radius `1 / (3 g)` about the
points `-1 + (2 k + 1) / g`.
-/

open Set Metric Topology

namespace Manifold3

namespace HandlebodyBoundary

/-- The midpoint `(g - 1) / 2` of the centres `0, 1, …, g - 1` of the holes. -/
noncomputable def mid (g : ℕ) : ℂ := (((g : ℝ) - 1) / 2 : ℝ)

/-- The midpoint of the centres has norm `(g - 1) / 2`. -/
theorem norm_mid {g : ℕ} (hg : 0 < g) : ‖mid g‖ = ((g : ℝ) - 1) / 2 := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [mid, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- Every centre of a hole is within `(g - 1) / 2` of the midpoint. -/
theorem norm_natCast_sub_mid {g k : ℕ} (hk : k < g) : ‖(k : ℂ) - mid g‖ ≤ ((g : ℝ) - 1) / 2 := by
  have h1 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : (k : ℂ) - mid g = (((k : ℝ) - ((g : ℝ) - 1) / 2 : ℝ) : ℂ) := by
    rw [mid]
    push_cast
    ring
  rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Two different centres of holes are at distance at least one. -/
theorem one_le_norm_natCast_sub {j k : ℕ} (h : j ≠ k) : 1 ≤ ‖(j : ℂ) - k‖ := by
  have h3 : (j : ℂ) - k = ((((j : ℤ) - k : ℤ) : ℝ) : ℂ) := by push_cast; ring
  rw [h3, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
  have h4 : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast h))
  exact_mod_cast h4

/-- The displacement that folds the outer wall out: on the outer circle `‖z‖ = g + 1` it points
from `z` to the point of the circle of radius `2 g + 2` about the midpoint on the ray from the
midpoint through `z`; it vanishes for `‖z‖ ≤ g`. -/
noncomputable def pushOuter (g : ℕ) (z : ℂ) : ℂ :=
  ((max 0 (min 1 (‖z‖ - g)) * ((2 * g + 2) / max ‖z - mid g‖ (1 / 2) - 1) : ℝ) : ℂ) * (z - mid g)

/-- The displacement that folds the wall of the hole about `k` into the hole: on the circle
`‖z - k‖ = 1 / 4` it points from `z` to the point of the circle of radius `1 / 6` about `k` on
the same ray; it vanishes for `3 / 8 ≤ ‖z - k‖`. -/
noncomputable def pushHole (k : ℕ) (z : ℂ) : ℂ :=
  ((-(max 0 (min 1 (3 - 8 * ‖z - k‖)) / 3) : ℝ) : ℂ) * (z - k)

/-- The collar of the disc with holes: `collar g z τ` moves a boundary point `z` of the disc with
holes outwards, out of the disc with holes, as `τ` decreases from `1` to `0`. -/
noncomputable def collar (g : ℕ) (z : ℂ) (τ : ℝ) : ℂ :=
  z + ((1 - τ : ℝ) : ℂ) * (pushOuter g z + ∑ k ∈ Finset.range g, pushHole k z)

/-- The collar is continuous in the point and the parameter. -/
theorem continuous_collar (g : ℕ) : Continuous fun p : ℂ × ℝ => collar g p.1 p.2 := by
  have h1 : Continuous fun p : ℂ × ℝ => (2 * (g : ℝ) + 2) / max ‖p.1 - mid g‖ (1 / 2) :=
    Continuous.div continuous_const (by fun_prop)
      fun p => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  unfold collar pushOuter pushHole
  fun_prop

/-- At the parameter `1` the collar is the identity. -/
theorem collar_one (g : ℕ) (z : ℂ) : collar g z 1 = z := by
  simp [collar]

/-- Points of the outer circle are at distance at least `(g + 3) / 2` from the midpoint. -/
theorem le_norm_sub_mid {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : ‖z‖ = g + 1) :
    ((g : ℝ) + 3) / 2 ≤ ‖z - mid g‖ := by
  have h1 := norm_sub_norm_le z (mid g)
  rw [hz, norm_mid hg] at h1
  linarith

/-- Points of the closed disc of radius `g + 1` are within `(3 g + 1) / 2` of the midpoint. -/
theorem norm_sub_mid_le {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : ‖z‖ ≤ g + 1) :
    ‖z - mid g‖ ≤ (3 * (g : ℝ) + 1) / 2 := by
  have h1 := norm_sub_le z (mid g)
  rw [norm_mid hg] at h1
  linarith

/-- The displacement of the hole about `k` vanishes away from that hole. -/
theorem pushHole_eq_zero {k : ℕ} {z : ℂ} (h : 3 / 8 ≤ ‖z - k‖) : pushHole k z = 0 := by
  have h1 : min 1 (3 - 8 * ‖z - k‖) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [pushHole, max_eq_left h1]
  simp

/-- The outer displacement vanishes on the closed disc of radius `g`. -/
theorem pushOuter_eq_zero {g : ℕ} {z : ℂ} (h : ‖z‖ ≤ g) : pushOuter g z = 0 := by
  have h1 : min 1 (‖z‖ - g) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [pushOuter, max_eq_left h1]
  simp

/-- On the outer circle the collar runs along the ray from the midpoint. -/
theorem collar_outer {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : ‖z‖ = g + 1) (τ : ℝ) :
    collar g z τ =
      mid g + ((τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖) : ℝ) : ℂ) * (z - mid g) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hm := le_norm_sub_mid hg hz
  have hsum : ∑ k ∈ Finset.range g, pushHole k z = 0 := by
    refine Finset.sum_eq_zero fun k hk => pushHole_eq_zero ?_
    have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast Finset.mem_range.1 hk
    have h2 := norm_sub_norm_le z (k : ℂ)
    rw [hz, Complex.norm_natCast] at h2
    linarith
  have h3 : max 0 (min 1 (‖z‖ - g)) = 1 := by
    rw [hz, show (g : ℝ) + 1 - g = 1 by ring, min_self, max_eq_right zero_le_one]
  have h4 : max ‖z - mid g‖ (1 / 2) = ‖z - mid g‖ := max_eq_left (by linarith)
  rw [collar, hsum, pushOuter, h3, h4]
  push_cast
  ring

/-- On the circle about the hole `k` the collar runs along the ray from `k`, into the hole. -/
theorem collar_hole {g k : ℕ} (hk : k < g) {z : ℂ} (hz : ‖z - k‖ = 1 / 4) (τ : ℝ) :
    collar g z τ = k + (((2 + τ) / 3 : ℝ) : ℂ) * (z - k) := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hout : pushOuter g z = 0 := by
    refine pushOuter_eq_zero ?_
    have h2 := norm_le_norm_add_norm_sub' z (k : ℂ)
    rw [hz, Complex.norm_natCast] at h2
    linarith
  have hsum : ∑ j ∈ Finset.range g, pushHole j z = pushHole k z := by
    refine Finset.sum_eq_single k (fun j _ hjk => pushHole_eq_zero ?_) (fun h => ?_)
    · have h2 := one_le_norm_natCast_sub hjk
      have h3 : ‖(j : ℂ) - k‖ ≤ ‖z - j‖ + ‖z - k‖ := by
        have := norm_sub_le (z - k) (z - j)
        rwa [show z - k - (z - j) = (j : ℂ) - k by ring, add_comm] at this
      linarith
    · exact absurd (Finset.mem_range.2 hk) h
  have h3 : max 0 (min 1 (3 - 8 * ‖z - k‖)) = 1 := by
    rw [hz, show (3 : ℝ) - 8 * (1 / 4) = 1 by norm_num, min_self, max_eq_right zero_le_one]
  rw [collar, hout, hsum, pushHole, h3]
  push_cast
  ring

/-- The radial squeeze about the midpoint: the identity on the disc of radius `g / 2 - 1 / 6`
about the midpoint, which contains the holes, and outside of it the radius `s` becomes
`g / 2 - 1 / 6 + (s - (g / 2 - 1 / 6)) / (9 g + 13)`; the radius `2 g + 2` becomes `g / 2`. -/
noncomputable def squeeze (g : ℕ) (z : ℂ) : ℂ :=
  z - (((1 - 1 / (9 * g + 13)) *
    (max 0 (‖z - mid g‖ - (g / 2 - 1 / 6)) / max ‖z - mid g‖ (1 / 6)) : ℝ) : ℂ) * (z - mid g)

/-- The inverse of the radial squeeze. -/
noncomputable def unsqueeze (g : ℕ) (z : ℂ) : ℂ :=
  z + (((9 * g + 12) *
    (max 0 (‖z - mid g‖ - (g / 2 - 1 / 6)) / max ‖z - mid g‖ (1 / 6)) : ℝ) : ℂ) * (z - mid g)

/-- The squeeze is continuous. -/
theorem continuous_squeeze (g : ℕ) : Continuous (squeeze g) := by
  have h1 : Continuous fun z : ℂ =>
      max 0 (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) / max ‖z - mid g‖ (1 / 6) :=
    Continuous.div (by fun_prop) (by fun_prop)
      fun p => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  unfold squeeze
  fun_prop

/-- The inverse squeeze is continuous. -/
theorem continuous_unsqueeze (g : ℕ) : Continuous (unsqueeze g) := by
  have h1 : Continuous fun z : ℂ =>
      max 0 (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) / max ‖z - mid g‖ (1 / 6) :=
    Continuous.div (by fun_prop) (by fun_prop)
      fun p => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  unfold unsqueeze
  fun_prop

/-- The squeeze is the identity on the inner disc. -/
theorem squeeze_of_le {g : ℕ} {z : ℂ} (h : ‖z - mid g‖ ≤ g / 2 - 1 / 6) : squeeze g z = z := by
  rw [squeeze, max_eq_left (by linarith)]
  simp

/-- The inverse squeeze is the identity on the inner disc. -/
theorem unsqueeze_of_le {g : ℕ} {z : ℂ} (h : ‖z - mid g‖ ≤ g / 2 - 1 / 6) :
    unsqueeze g z = z := by
  rw [unsqueeze, max_eq_left (by linarith)]
  simp

/-- Outside the inner disc the squeeze rescales the vector from the midpoint. -/
theorem squeeze_sub_mid {g : ℕ} (hg : 0 < g) {z : ℂ} (h : (g : ℝ) / 2 - 1 / 6 ≤ ‖z - mid g‖) :
    squeeze g z - mid g =
      (((g / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13)) / ‖z - mid g‖ : ℝ) : ℂ) *
        (z - mid g) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
  have h2 : max ‖z - mid g‖ (1 / 6) = ‖z - mid g‖ := max_eq_left (by linarith)
  have h3 : max 0 (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) = ‖z - mid g‖ - (g / 2 - 1 / 6) :=
    max_eq_right (by linarith)
  have h4 : ((1 - 1 / (9 * (g : ℝ) + 13)) * ((‖z - mid g‖ - (g / 2 - 1 / 6)) / ‖z - mid g‖)) =
      1 - (g / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13)) / ‖z - mid g‖ := by
    field_simp
    ring
  rw [squeeze, h2, h3, h4]
  push_cast
  ring

/-- Outside the inner disc the inverse squeeze rescales the vector from the midpoint. -/
theorem unsqueeze_sub_mid {g : ℕ} (hg : 0 < g) {z : ℂ}
    (h : (g : ℝ) / 2 - 1 / 6 ≤ ‖z - mid g‖) :
    unsqueeze g z - mid g =
      (((g / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) * (9 * g + 13)) / ‖z - mid g‖ : ℝ) : ℂ) *
        (z - mid g) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
  have h2 : max ‖z - mid g‖ (1 / 6) = ‖z - mid g‖ := max_eq_left (by linarith)
  have h3 : max 0 (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) = ‖z - mid g‖ - (g / 2 - 1 / 6) :=
    max_eq_right (by linarith)
  have h4 : ((9 * (g : ℝ) + 12) * ((‖z - mid g‖ - (g / 2 - 1 / 6)) / ‖z - mid g‖)) =
      (g / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) * (9 * g + 13)) / ‖z - mid g‖ - 1 := by
    field_simp
    ring
  rw [unsqueeze, h2, h3, h4]
  push_cast
  ring

/-- The squeeze changes the distance `s` from the midpoint to
`g / 2 - 1 / 6 + (s - (g / 2 - 1 / 6)) / (9 g + 13)` outside the inner disc. -/
theorem norm_squeeze_sub_mid {g : ℕ} (hg : 0 < g) {z : ℂ}
    (h : (g : ℝ) / 2 - 1 / 6 ≤ ‖z - mid g‖) :
    ‖squeeze g z - mid g‖ = g / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
  have h5 : (0 : ℝ) ≤ (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13) :=
    div_nonneg (by linarith) (by positivity)
  rw [squeeze_sub_mid hg h, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (by linarith) hs.le), div_mul_cancel₀ _ hs.ne']

/-- The inverse squeeze changes the distance `s` from the midpoint to
`g / 2 - 1 / 6 + (s - (g / 2 - 1 / 6)) (9 g + 13)` outside the inner disc. -/
theorem norm_unsqueeze_sub_mid {g : ℕ} (hg : 0 < g) {z : ℂ}
    (h : (g : ℝ) / 2 - 1 / 6 ≤ ‖z - mid g‖) :
    ‖unsqueeze g z - mid g‖ =
      g / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) * (9 * g + 13) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
  have h5 : (0 : ℝ) ≤ (‖z - mid g‖ - (g / 2 - 1 / 6)) * (9 * g + 13) :=
    mul_nonneg (by linarith) (by positivity)
  rw [unsqueeze_sub_mid hg h, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (by linarith) hs.le), div_mul_cancel₀ _ hs.ne']

/-- The inverse squeeze undoes the squeeze. -/
theorem unsqueeze_squeeze {g : ℕ} (hg : 0 < g) (z : ℂ) : unsqueeze g (squeeze g z) = z := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rcases le_total ‖z - mid g‖ ((g : ℝ) / 2 - 1 / 6) with h | h
  · rw [squeeze_of_le h, unsqueeze_of_le h]
  · have ha : (0 : ℝ) < g / 2 - 1 / 6 := by linarith
    have hL : (0 : ℝ) < 9 * g + 13 := by positivity
    have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
    have hn := norm_squeeze_sub_mid hg h
    have h5 : (0 : ℝ) ≤ (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13) :=
      div_nonneg (by linarith) hL.le
    have h' : (g : ℝ) / 2 - 1 / 6 ≤ ‖squeeze g z - mid g‖ := by rw [hn]; linarith
    have hs' : (0 : ℝ) < ‖squeeze g z - mid g‖ := by linarith
    have h6 : unsqueeze g (squeeze g z) - mid g = z - mid g := by
      rw [unsqueeze_sub_mid hg h', hn, squeeze_sub_mid hg h, ← mul_assoc, ← Complex.ofReal_mul]
      have e1 : ((g : ℝ) / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13) -
          (g / 2 - 1 / 6)) * (9 * g + 13) = ‖z - mid g‖ - (g / 2 - 1 / 6) := by
        field_simp
        ring
      rw [e1, show (g : ℝ) / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) = ‖z - mid g‖ by ring,
        div_mul_div_cancel₀ (by rw [← hn]; exact hs'.ne'), div_self hs.ne']
      simp
    exact sub_left_injective h6

/-- The squeeze undoes the inverse squeeze. -/
theorem squeeze_unsqueeze {g : ℕ} (hg : 0 < g) (z : ℂ) : squeeze g (unsqueeze g z) = z := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rcases le_total ‖z - mid g‖ ((g : ℝ) / 2 - 1 / 6) with h | h
  · rw [unsqueeze_of_le h, squeeze_of_le h]
  · have ha : (0 : ℝ) < g / 2 - 1 / 6 := by linarith
    have hL : (0 : ℝ) < 9 * g + 13 := by positivity
    have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
    have hn := norm_unsqueeze_sub_mid hg h
    have h5 : (0 : ℝ) ≤ (‖z - mid g‖ - (g / 2 - 1 / 6)) * (9 * g + 13) :=
      mul_nonneg (by linarith) hL.le
    have h' : (g : ℝ) / 2 - 1 / 6 ≤ ‖unsqueeze g z - mid g‖ := by rw [hn]; linarith
    have hs' : (0 : ℝ) < ‖unsqueeze g z - mid g‖ := by linarith
    have h6 : squeeze g (unsqueeze g z) - mid g = z - mid g := by
      rw [squeeze_sub_mid hg h', hn, unsqueeze_sub_mid hg h, ← mul_assoc, ← Complex.ofReal_mul]
      have e1 : ((g : ℝ) / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) * (9 * g + 13) -
          (g / 2 - 1 / 6)) / (9 * g + 13) = ‖z - mid g‖ - (g / 2 - 1 / 6) := by
        field_simp
        ring
      rw [e1, show (g : ℝ) / 2 - 1 / 6 + (‖z - mid g‖ - (g / 2 - 1 / 6)) = ‖z - mid g‖ by ring,
        div_mul_div_cancel₀ (by rw [← hn]; exact hs'.ne'), div_self hs.ne']
      simp
    exact sub_left_injective h6

/-- The squeeze carries the disc of radius `2 g + 2` about the midpoint onto the disc of radius
`g / 2`. -/
theorem norm_squeeze_sub_mid_le_iff {g : ℕ} (hg : 0 < g) (z : ℂ) :
    ‖squeeze g z - mid g‖ ≤ g / 2 ↔ ‖z - mid g‖ ≤ 2 * g + 2 := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : (0 : ℝ) < 9 * g + 13 := by positivity
  rcases le_total ‖z - mid g‖ ((g : ℝ) / 2 - 1 / 6) with h | h
  · rw [squeeze_of_le h]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [norm_squeeze_sub_mid hg h]
    constructor
    · intro h2
      have h3 : (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) / (9 * g + 13) ≤ 1 / 6 := by linarith
      rw [div_le_iff₀ hL] at h3
      linarith
    · intro h2
      have h3 : (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) / (9 * g + 13) ≤ 1 / 6 := by
        rw [div_le_iff₀ hL]
        linarith
      linarith

/-- The squeeze carries the circle of radius `2 g + 2` about the midpoint onto the circle of
radius `g / 2`. -/
theorem norm_squeeze_sub_mid_eq_iff {g : ℕ} (hg : 0 < g) (z : ℂ) :
    ‖squeeze g z - mid g‖ = g / 2 ↔ ‖z - mid g‖ = 2 * g + 2 := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : (0 : ℝ) < 9 * g + 13 := by positivity
  rcases le_total ‖z - mid g‖ ((g : ℝ) / 2 - 1 / 6) with h | h
  · rw [squeeze_of_le h]
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [norm_squeeze_sub_mid hg h]
    constructor
    · intro h2
      have h3 : (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) / (9 * g + 13) = 1 / 6 := by linarith
      rw [div_eq_iff hL.ne'] at h3
      linarith
    · intro h2
      have h3 : (‖z - mid g‖ - ((g : ℝ) / 2 - 1 / 6)) / (9 * g + 13) = 1 / 6 := by
        rw [div_eq_iff hL.ne']
        linarith
      linarith

/-- Outside the inner disc, a point and its squeezed image are both far from every hole. -/
theorem lt_norm_sub_natCast {g k : ℕ} (hk : k < g) {w : ℂ}
    (h : (g : ℝ) / 2 - 1 / 6 ≤ ‖w - mid g‖) : 1 / 3 ≤ ‖w - k‖ := by
  have h2 := norm_natCast_sub_mid hk
  have h3 : ‖w - mid g‖ ≤ ‖w - k‖ + ‖(k : ℂ) - mid g‖ := by
    have := norm_add_le (w - k) ((k : ℂ) - mid g)
    rwa [show w - k + ((k : ℂ) - mid g) = w - mid g by ring] at this
  linarith

/-- The squeeze does not move the holes: a point is in the closed complement of the hole about
`k` if and only if its squeezed image is. -/
theorem le_norm_squeeze_sub_natCast_iff {g k : ℕ} (hk : k < g) (z : ℂ) :
    1 / 6 ≤ ‖squeeze g z - k‖ ↔ 1 / 6 ≤ ‖z - k‖ := by
  have hg : 0 < g := Nat.zero_lt_of_lt hk
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : (0 : ℝ) < 9 * g + 13 := by positivity
  rcases le_total ‖z - mid g‖ ((g : ℝ) / 2 - 1 / 6) with h | h
  · rw [squeeze_of_le h]
  · have h2 : (g : ℝ) / 2 - 1 / 6 ≤ ‖squeeze g z - mid g‖ := by
      rw [norm_squeeze_sub_mid hg h]
      have : (0 : ℝ) ≤ (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13) :=
        div_nonneg (by linarith) hL.le
      linarith
    have h3 := lt_norm_sub_natCast hk h
    have h4 := lt_norm_sub_natCast hk h2
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- The squeeze does not move the boundary circles of the holes. -/
theorem norm_squeeze_sub_natCast_eq_iff {g k : ℕ} (hk : k < g) (z : ℂ) :
    ‖squeeze g z - k‖ = 1 / 6 ↔ ‖z - k‖ = 1 / 6 := by
  have hg : 0 < g := Nat.zero_lt_of_lt hk
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : (0 : ℝ) < 9 * g + 13 := by positivity
  rcases le_total ‖z - mid g‖ ((g : ℝ) / 2 - 1 / 6) with h | h
  · rw [squeeze_of_le h]
  · have h2 : (g : ℝ) / 2 - 1 / 6 ≤ ‖squeeze g z - mid g‖ := by
      rw [norm_squeeze_sub_mid hg h]
      have : (0 : ℝ) ≤ (‖z - mid g‖ - (g / 2 - 1 / 6)) / (9 * g + 13) :=
        div_nonneg (by linarith) hL.le
      linarith
    have h3 := lt_norm_sub_natCast hk h
    have h4 := lt_norm_sub_natCast hk h2
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- The homeomorphism of the plane which carries the disc of radius `2 g + 2` about the midpoint
without the open discs of radius `1 / 6` about `0, …, g - 1` onto the unit disc with the holes of
the standard surface of genus `g`: the squeeze followed by `z ↦ (2 / g) (z - (g - 1) / 2)`. -/
noncomputable def toStd (g : ℕ) (z : ℂ) : ℂ := ((2 / g : ℝ) : ℂ) * (squeeze g z - mid g)

/-- The inverse of `toStd`. -/
noncomputable def ofStd (g : ℕ) (w : ℂ) : ℂ := unsqueeze g (mid g + ((g / 2 : ℝ) : ℂ) * w)

/-- The map to the standard coordinates is continuous. -/
theorem continuous_toStd (g : ℕ) : Continuous (toStd g) :=
  continuous_const.mul ((continuous_squeeze g).sub continuous_const)

/-- The map from the standard coordinates is continuous. -/
theorem continuous_ofStd (g : ℕ) : Continuous (ofStd g) :=
  (continuous_unsqueeze g).comp (continuous_const.add (continuous_const.mul continuous_id))

/-- `ofStd` is a left inverse of `toStd`. -/
theorem ofStd_toStd {g : ℕ} (hg : 0 < g) (z : ℂ) : ofStd g (toStd g z) = z := by
  have h1 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : mid g + ((g / 2 : ℝ) : ℂ) * toStd g z = squeeze g z := by
    rw [toStd]
    push_cast
    field_simp
    ring
  rw [ofStd, h2, unsqueeze_squeeze hg]

/-- `ofStd` is a right inverse of `toStd`. -/
theorem toStd_ofStd {g : ℕ} (hg : 0 < g) (w : ℂ) : toStd g (ofStd g w) = w := by
  have h1 : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [toStd, ofStd, squeeze_unsqueeze hg]
  push_cast
  field_simp
  ring

/-- The factor of the unit disc in the profile of the standard surface, in the coordinates of
the handlebody. -/
theorem one_sub_sq_toStd {g : ℕ} (hg : 0 < g) (z : ℂ) :
    1 - (toStd g z).re ^ 2 - (toStd g z).im ^ 2 =
      (2 / g) ^ 2 * ((g / 2) ^ 2 - ‖squeeze g z - mid g‖ ^ 2) := by
  have h1 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : (toStd g z).re ^ 2 + (toStd g z).im ^ 2 = ‖toStd g z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : ‖toStd g z‖ = 2 / g * ‖squeeze g z - mid g‖ := by
    rw [toStd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [sub_sub, h2, h3]
  field_simp

/-- The factor of the hole `i` in the profile of the standard surface, in the coordinates of the
handlebody. -/
theorem hole_toStd {g : ℕ} (i : Fin g) (z : ℂ) :
    Surface.StandardModel.hole g i (toStd g z).re (toStd g z).im =
      (2 / g) ^ 2 * (‖squeeze g z - (i : ℕ)‖ ^ 2 - (1 / 6) ^ 2) := by
  have hg : 0 < g := i.pos
  have h1 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have h1' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have h2 : toStd g z - ((-1 + (2 * ((i : ℕ) : ℝ) + 1) / g : ℝ) : ℂ) =
      ((2 / g : ℝ) : ℂ) * (squeeze g z - (i : ℕ)) := by
    rw [toStd, mid]
    push_cast
    field_simp
    ring
  have h3 : ((toStd g z).re - (-1 + (2 * ((i : ℕ) : ℝ) + 1) / g)) ^ 2 + (toStd g z).im ^ 2 =
      ‖toStd g z - ((-1 + (2 * ((i : ℕ) : ℝ) + 1) / g : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  rw [Surface.StandardModel.hole, h3, h2, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

/-- The profile of the standard surface of genus `g`, in the coordinates of the handlebody. -/
noncomputable def height (g : ℕ) (z : ℂ) : ℝ :=
  Surface.StandardModel.profile g (toStd g z).re (toStd g z).im

/-- The height function is continuous. -/
theorem continuous_height (g : ℕ) : Continuous (height g) := by
  have hre : Continuous fun z => (toStd g z).re := Complex.continuous_re.comp (continuous_toStd g)
  have him : Continuous fun z => (toStd g z).im := Complex.continuous_im.comp (continuous_toStd g)
  unfold height Surface.StandardModel.profile
  exact ((continuous_const.sub (hre.pow 2)).sub (him.pow 2)).mul
    (continuous_finsetProd _ fun i _ =>
      (((hre.sub continuous_const).pow 2).add (him.pow 2)).sub continuous_const)

/-- The height function is nonnegative exactly on the enlarged disc with holes. -/
theorem height_nonneg_iff {g : ℕ} (hg : 0 < g) (z : ℂ) :
    0 ≤ height g z ↔ ‖z - mid g‖ ≤ 2 * g + 2 ∧ ∀ k : ℕ, k < g → 1 / 6 ≤ ‖z - k‖ := by
  have h1 : (0 : ℝ) < g := by exact_mod_cast hg
  have h2 : (0 : ℝ) < (2 / (g : ℝ)) ^ 2 := by positivity
  rw [height, Surface.StandardModel.profile_nonneg_iff, one_sub_sq_toStd hg,
    mul_nonneg_iff_of_pos_left h2, sub_nonneg,
    pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,
    norm_squeeze_sub_mid_le_iff hg]
  refine and_congr Iff.rfl ⟨fun h k hk => ?_, fun h i => ?_⟩
  · have h3 := h ⟨k, hk⟩
    rw [hole_toStd, mul_nonneg_iff_of_pos_left h2, sub_nonneg,
      pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero] at h3
    exact (le_norm_squeeze_sub_natCast_iff hk z).1 h3
  · rw [hole_toStd, mul_nonneg_iff_of_pos_left h2, sub_nonneg,
      pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero]
    exact (le_norm_squeeze_sub_natCast_iff i.isLt z).2 (h i i.isLt)

/-- The height function vanishes exactly on the outer circle and on the circles of radius `1 / 6`
about the centres of the holes. -/
theorem height_eq_zero_iff {g : ℕ} (hg : 0 < g) (z : ℂ) :
    height g z = 0 ↔ ‖z - mid g‖ = 2 * g + 2 ∨ ∃ k : ℕ, k < g ∧ ‖z - k‖ = 1 / 6 := by
  have h1 : (0 : ℝ) < g := by exact_mod_cast hg
  have h2 : (2 / (g : ℝ)) ^ 2 ≠ 0 := by positivity
  rw [height, Surface.StandardModel.profile_eq_zero_iff, one_sub_sq_toStd hg,
    mul_eq_zero_iff_left h2, sub_eq_zero,
    pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero, eq_comm,
    norm_squeeze_sub_mid_eq_iff hg]
  refine or_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ⟨i, i.isLt, ?_⟩, fun ⟨k, hk, hk'⟩ => ⟨⟨k, hk⟩, ?_⟩⟩
  · rw [hole_toStd, mul_eq_zero_iff_left h2, sub_eq_zero,
      pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero] at hi
    exact (norm_squeeze_sub_natCast_eq_iff i.isLt z).1 hi
  · rw [hole_toStd, mul_eq_zero_iff_left h2, sub_eq_zero,
      pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero]
    exact (norm_squeeze_sub_natCast_eq_iff hk z).2 hk'

/-- A point of the segment from the midpoint to a point of the closed disc of radius `g + 1`,
other than the far end, lies in the open disc of radius `g + 1`. -/
theorem norm_lt_of_ray {g : ℕ} (hg : 0 < g) {w z : ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hw : ‖w‖ ≤ g + 1) (hz : z - mid g = (t : ℂ) * (w - mid g)) : ‖z‖ < g + 1 := by
  have hm := norm_mid hg
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hz' : z = ((1 - t : ℝ) : ℂ) * mid g + (t : ℂ) * w := by
    have h2 : z = mid g + (t : ℂ) * (w - mid g) := by
      rw [← hz]
      ring
    rw [h2]
    push_cast
    ring
  calc ‖z‖ ≤ ‖((1 - t : ℝ) : ℂ) * mid g‖ + ‖(t : ℂ) * w‖ := by
        rw [hz']
        exact norm_add_le _ _
    _ = (1 - t) * ‖mid g‖ + t * ‖w‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    _ < g + 1 := by
        rw [hm]
        nlinarith

/-- The factor by which the collar stretches the vector from the midpoint to a point of the outer
circle is larger than one. -/
theorem one_lt_outerFactor {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : ‖z‖ = g + 1) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) : 1 < τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h2 := le_norm_sub_mid hg hz
  have h3 := norm_sub_mid_le hg hz.le
  have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
  have h4 : 1 < (2 * (g : ℝ) + 2) / ‖z - mid g‖ := by
    rw [lt_div_iff₀ hs]
    linarith
  nlinarith [hτ.1, hτ.2]

/-- The distance from the midpoint along the outer collar. -/
theorem norm_collar_outer_sub_mid {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : ‖z‖ = g + 1) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    ‖collar g z τ - mid g‖ = τ * ‖z - mid g‖ + (1 - τ) * (2 * g + 2) := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h2 := le_norm_sub_mid hg hz
  have hs : (0 : ℝ) < ‖z - mid g‖ := by linarith
  have h3 := one_lt_outerFactor hg hz hτ
  rw [collar_outer hg hz, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  field_simp

/-- The outer collar leaves the closed disc of radius `g + 1`. -/
theorem lt_norm_collar_outer {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : ‖z‖ = g + 1) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) : (g : ℝ) + 1 < ‖collar g z τ‖ := by
  by_contra hcon
  have h3 := one_lt_outerFactor hg hz hτ
  have h4 : z - mid g = (((τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖))⁻¹ : ℝ) : ℂ) *
      (collar g z τ - mid g) := by
    rw [collar_outer hg hz, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by linarith)]
    simp
  have h5 := norm_lt_of_ray hg (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ h3)
    (not_lt.1 hcon) h4
  linarith

/-- The collar of the hole about `k` stays within the hole: its distance to `k`. -/
theorem norm_collar_hole_sub {g k : ℕ} (hk : k < g) {z : ℂ} (hz : ‖z - k‖ = 1 / 4) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) : ‖collar g z τ - k‖ = (2 + τ) / 12 := by
  rw [collar_hole hk hz, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hτ.1]), hz]
  ring

/-- Points of the outer circle are far from the holes. -/
theorem two_le_norm_sub_natCast {g k : ℕ} (hk : k < g) {z : ℂ} (hz : (g : ℝ) + 1 ≤ ‖z‖) :
    2 ≤ ‖z - k‖ := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have h2 := norm_sub_norm_le z (k : ℂ)
  rw [Complex.norm_natCast] at h2
  linarith

/-- A point at distance at most `1 / 4` from the centre of a hole is far from the other holes. -/
theorem le_norm_sub_natCast_of_ne {j k : ℕ} (hjk : j ≠ k) {z : ℂ} (hz : ‖z - k‖ ≤ 1 / 4) :
    3 / 4 ≤ ‖z - j‖ := by
  have h2 := one_le_norm_natCast_sub hjk
  have h3 : ‖(j : ℂ) - k‖ ≤ ‖z - j‖ + ‖z - k‖ := by
    have := norm_sub_le (z - k) (z - j)
    rwa [show z - k - (z - j) = (j : ℂ) - k by ring, add_comm] at this
  linarith

/-- A point at distance at most `1 / 4` from the centre of a hole lies in the open disc of radius
`g` about the origin and in the open disc of radius `2 g + 2` about the midpoint. -/
theorem norm_lt_of_norm_sub_natCast_le {g k : ℕ} (hk : k < g) {z : ℂ} (hz : ‖z - k‖ ≤ 1 / 4) :
    ‖z‖ < g ∧ ‖z - mid g‖ < 2 * g + 2 := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have h2 := norm_le_norm_add_norm_sub' z (k : ℂ)
  rw [Complex.norm_natCast] at h2
  have h3 := norm_natCast_sub_mid hk
  have h4 : ‖z - mid g‖ ≤ ‖z - k‖ + ‖(k : ℂ) - mid g‖ := by
    have := norm_add_le (z - k) ((k : ℂ) - mid g)
    rwa [show z - k + ((k : ℂ) - mid g) = z - mid g by ring] at this
  constructor <;> linarith

/-- The boundary points of the disc with holes: its points on the outer circle or on one of the
inner circles. -/
theorem mem_frontier_discWithHoles_iff {g : ℕ} {z : ℂ} :
    z ∈ frontier (discWithHoles g) ↔
      z ∈ discWithHoles g ∧ (‖z‖ = g + 1 ∨ ∃ k : ℕ, k < g ∧ ‖z - k‖ = 1 / 4) := by
  rw [frontier_discWithHoles]
  rfl

/-- The collar takes boundary points out of the disc with holes, into the enlarged disc with
holes. -/
theorem collar_mem {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : z ∈ frontier (discWithHoles g)) {τ : ℝ}
    (hτ : τ ∈ Ico (0 : ℝ) 1) :
    collar g z τ ∈ {x : ℂ | 0 ≤ height g x} \ discWithHoles g := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨-, hz | ⟨k, hk, hzk⟩⟩ := mem_frontier_discWithHoles_iff.1 hz
  · have h2 := lt_norm_collar_outer hg hz hτ
    refine ⟨(height_nonneg_iff hg _).2 ⟨?_, fun k hk => ?_⟩, fun h => ?_⟩
    · rw [norm_collar_outer_sub_mid hg hz hτ]
      have h3 := norm_sub_mid_le hg hz.le
      nlinarith [hτ.1, hτ.2]
    · have := two_le_norm_sub_natCast hk h2.le
      linarith
    · exact absurd h.1 (not_le.2 h2)
  · have h2 := norm_collar_hole_sub hk hzk hτ
    have h3 : ‖collar g z τ - k‖ ≤ 1 / 4 := by
      rw [h2]
      linarith [hτ.2]
    refine ⟨(height_nonneg_iff hg _).2 ⟨(norm_lt_of_norm_sub_natCast_le hk h3).2.le,
      fun j hj => ?_⟩, fun h => ?_⟩
    · by_cases hjk : j = k
      · rw [hjk, h2]
        linarith [hτ.1]
      · have := le_norm_sub_natCast_of_ne hjk h3
        linarith
    · have h4 := h.2 k hk
      rw [h2] at h4
      linarith [hτ.2]

/-- The height function vanishes on the collar exactly at its far end. -/
theorem height_collar_eq_zero_iff {g : ℕ} (hg : 0 < g) {z : ℂ}
    (hz : z ∈ frontier (discWithHoles g)) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) :
    height g (collar g z τ) = 0 ↔ τ = 0 := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  rw [height_eq_zero_iff hg]
  obtain ⟨-, hz | ⟨k, hk, hzk⟩⟩ := mem_frontier_discWithHoles_iff.1 hz
  · have h2 := lt_norm_collar_outer hg hz hτ
    have h3 := norm_sub_mid_le hg hz.le
    rw [norm_collar_outer_sub_mid hg hz hτ]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · have h4 : τ * ((2 * (g : ℝ) + 2) - ‖z - mid g‖) = 0 := by linarith
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact h5
        · linarith
      · have := two_le_norm_sub_natCast hk h2.le
        linarith
    · intro h
      left
      rw [h]
      ring
  · have h2 := norm_collar_hole_sub hk hzk hτ
    have h3 : ‖collar g z τ - k‖ ≤ 1 / 4 := by
      rw [h2]
      linarith [hτ.2]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · have := (norm_lt_of_norm_sub_natCast_le hk h3).2
        linarith
      · by_cases hjk : j = k
        · rw [hjk, h2] at h
          linarith
        · have := le_norm_sub_natCast_of_ne hjk h3
          linarith
    · intro h
      right
      refine ⟨k, hk, ?_⟩
      rw [h2, h]
      norm_num

/-- The height function is positive on the disc with holes. -/
theorem height_pos {g : ℕ} (hg : 0 < g) {z : ℂ} (hz : z ∈ discWithHoles g) : 0 < height g z := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h2 := norm_sub_mid_le hg hz.1
  have h3 : 0 ≤ height g z := (height_nonneg_iff hg z).2
    ⟨by linarith, fun k hk => by linarith [hz.2 k hk]⟩
  refine lt_of_le_of_ne h3 fun h => ?_
  rcases (height_eq_zero_iff hg z).1 h.symm with h4 | ⟨k, hk, h4⟩
  · linarith
  · linarith [hz.2 k hk]

/-- Two real multiples of complex vectors that agree: one vector is a real multiple of the
other. -/
theorem eq_div_mul_of_mul_eq {a b : ℝ} {u v : ℂ} (hb : b ≠ 0) (e : (a : ℂ) * u = (b : ℂ) * v) :
    v = ((a / b : ℝ) : ℂ) * u := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [Complex.ofReal_div, div_mul_eq_mul_div, e, mul_div_cancel_left₀ _ hb']

/-- The collar is injective. -/
theorem collar_injective {g : ℕ} (hg : 0 < g) {z z' : ℂ} (hz : z ∈ frontier (discWithHoles g))
    (hz' : z' ∈ frontier (discWithHoles g)) {τ τ' : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (hτ' : τ' ∈ Ico (0 : ℝ) 1) (h : collar g z τ = collar g z' τ') : z = z' ∧ τ = τ' := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨-, hz | ⟨k, hk, hzk⟩⟩ := mem_frontier_discWithHoles_iff.1 hz <;>
    obtain ⟨-, hz' | ⟨k', hk', hzk'⟩⟩ := mem_frontier_discWithHoles_iff.1 hz'
  · -- both on the outer circle
    have hμ := one_lt_outerFactor hg hz hτ
    have hμ' := one_lt_outerFactor hg hz' hτ'
    have e : ((τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖) : ℝ) : ℂ) * (z - mid g) =
        ((τ' + (1 - τ') * ((2 * g + 2) / ‖z' - mid g‖) : ℝ) : ℂ) * (z' - mid g) := by
      have := congrArg (fun x => x - mid g) h
      simpa only [collar_outer hg hz, collar_outer hg hz', add_sub_cancel_left] using this
    have hzz : z = z' := by
      rcases lt_trichotomy (τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖))
        (τ' + (1 - τ') * ((2 * g + 2) / ‖z' - mid g‖)) with hlt | heq | hgt
      · -- then `z'` would be strictly inside
        exfalso
        have e' : z' - mid g = (((τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖)) /
            (τ' + (1 - τ') * ((2 * g + 2) / ‖z' - mid g‖)) : ℝ) : ℂ) * (z - mid g) :=
          eq_div_mul_of_mul_eq (by linarith) e
        have := norm_lt_of_ray hg (div_nonneg (by linarith) (by linarith))
          ((div_lt_one (by linarith)).2 hlt) hz.le e'
        linarith
      · rw [heq] at e
        have hne : ((τ' + (1 - τ') * ((2 * g + 2) / ‖z' - mid g‖) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by linarith : (τ' + (1 - τ') * ((2 * g + 2) / ‖z' - mid g‖)) ≠ 0)
        exact sub_left_injective (mul_left_cancel₀ hne e)
      · exfalso
        have e' : z - mid g = (((τ' + (1 - τ') * ((2 * g + 2) / ‖z' - mid g‖)) /
            (τ + (1 - τ) * ((2 * g + 2) / ‖z - mid g‖)) : ℝ) : ℂ) * (z' - mid g) :=
          eq_div_mul_of_mul_eq (by linarith) e.symm
        have := norm_lt_of_ray hg (div_nonneg (by linarith) (by linarith))
          ((div_lt_one (by linarith)).2 hgt) hz'.le e'
        linarith
    refine ⟨hzz, ?_⟩
    have h2 := norm_collar_outer_sub_mid hg hz hτ
    have h3 := norm_collar_outer_sub_mid hg hz' hτ'
    rw [h, h3, ← hzz] at h2
    have h4 := norm_sub_mid_le hg hz.le
    have h5 : (τ' - τ) * ((2 * (g : ℝ) + 2) - ‖z - mid g‖) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
  · -- outer circle and inner circle
    exfalso
    have h2 := lt_norm_collar_outer hg hz hτ
    have h3 := norm_collar_hole_sub hk' hzk' hτ'
    rw [h] at h2
    have h4 := (norm_lt_of_norm_sub_natCast_le hk' (by rw [h3]; linarith [hτ'.2])).1
    linarith
  · exfalso
    have h2 := lt_norm_collar_outer hg hz' hτ'
    have h3 := norm_collar_hole_sub hk hzk hτ
    rw [← h] at h2
    have h4 := (norm_lt_of_norm_sub_natCast_le hk (by rw [h3]; linarith [hτ.2])).1
    linarith
  · -- both on inner circles
    have h2 := norm_collar_hole_sub hk hzk hτ
    have h3 := norm_collar_hole_sub hk' hzk' hτ'
    have hkk : k' = k := by
      by_contra hne
      have h4 := le_norm_sub_natCast_of_ne hne (z := collar g z τ) (by rw [h2]; linarith [hτ.2])
      rw [h, h3] at h4
      linarith [hτ'.2]
    subst hkk
    rw [h, h3] at h2
    have hττ : τ = τ' := by linarith
    refine ⟨?_, hττ⟩
    rw [collar_hole hk hzk, collar_hole hk' hzk', hττ] at h
    have hne : (((2 + τ') / 3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [hτ'.1] : (2 + τ') / 3 ≠ 0)
    exact sub_left_injective (mul_left_cancel₀ hne (add_left_cancel h))

/-- The collar parameter that reaches a given point of the ray. -/
theorem collar_param_aux {R n t : ℝ} (hD : R - t * n ≠ 0) (ht : t ≠ 0) (hn : n ≠ 0) :
    ((R - n) / (R - t * n) + (1 - (R - n) / (R - t * n)) * (R / (t * n))) * t = 1 := by
  obtain ⟨D, hDdef⟩ : ∃ D, D = R - t * n := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  field_simp
  rw [hDdef]
  ring

/-- Every point of the enlarged disc with holes outside the disc with holes lies on the collar. -/
theorem exists_collar_eq {g : ℕ} (hg : 0 < g) {x : ℂ} (hx : 0 ≤ height g x)
    (hxP : x ∉ discWithHoles g) :
    ∃ z ∈ frontier (discWithHoles g), ∃ τ ∈ Ico (0 : ℝ) 1, collar g z τ = x := by
  have h1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨hxm, hxk⟩ := (height_nonneg_iff hg x).1 hx
  by_cases hxn : ‖x‖ ≤ g + 1
  · -- the point lies in a hole
    have hex : ∃ k, k < g ∧ ‖x - k‖ < 1 / 4 := by
      by_contra hcon
      exact hxP ⟨hxn, fun k hk => not_lt.1 fun h => hcon ⟨k, hk, h⟩⟩
    obtain ⟨k, hk, hk4⟩ := hex
    have hk6 := hxk k hk
    have hpos : 0 < ‖x - k‖ := by linarith
    have hzk : ‖(k + (((1 / 4) / ‖x - k‖ : ℝ) : ℂ) * (x - k) : ℂ) - k‖ = 1 / 4 := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hpos.ne']
    have hzP : (k + (((1 / 4) / ‖x - k‖ : ℝ) : ℂ) * (x - k) : ℂ) ∈ discWithHoles g := by
      refine ⟨(norm_lt_of_norm_sub_natCast_le hk hzk.le).1.le.trans (by linarith),
        fun j hj => ?_⟩
      by_cases hjk : j = k
      · rw [hjk, hzk]
      · have := le_norm_sub_natCast_of_ne hjk hzk.le
        linarith
    refine ⟨_, mem_frontier_discWithHoles_iff.2 ⟨hzP, Or.inr ⟨k, hk, hzk⟩⟩,
      12 * ‖x - k‖ - 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [collar_hole hk hzk, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul]
    have h2 : (2 + (12 * ‖x - k‖ - 2)) / 3 * ((1 / 4) / ‖x - k‖) = 1 := by
      field_simp
      ring
    rw [h2]
    simp
  · -- the point lies outside the outer circle: go back along the ray to the midpoint
    have hxn' : (g : ℝ) + 1 < ‖x‖ := not_le.1 hxn
    have hm := norm_mid hg
    have hcont : Continuous fun t : ℝ => ‖mid g + (t : ℂ) * (x - mid g)‖ := by fun_prop
    have hmem : (g : ℝ) + 1 ∈ Icc ((fun t : ℝ => ‖mid g + (t : ℂ) * (x - mid g)‖) 0)
        ((fun t : ℝ => ‖mid g + (t : ℂ) * (x - mid g)‖) 1) := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
        add_sub_cancel]
      constructor <;> linarith
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem
    have htz' : ‖mid g + (t : ℂ) * (x - mid g)‖ = g + 1 := htz
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht.1 fun h0 => ?_
      rw [← h0] at htz'
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at htz'
      linarith
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne ht.2 fun h0 => ?_
      rw [h0] at htz'
      simp only [Complex.ofReal_one, one_mul, add_sub_cancel] at htz'
      linarith
    have hsm : ‖mid g + (t : ℂ) * (x - mid g) - mid g‖ = t * ‖x - mid g‖ := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hs2 := le_norm_sub_mid hg htz'
    rw [hsm] at hs2
    have hxm0 : 0 < ‖x - mid g‖ := by
      by_contra hcon
      have : ‖x - mid g‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
      rw [this] at hs2
      linarith
    have hlt : t * ‖x - mid g‖ < ‖x - mid g‖ := by nlinarith
    have hzP : mid g + (t : ℂ) * (x - mid g) ∈ discWithHoles g :=
      ⟨htz'.le, fun k hk => by linarith [two_le_norm_sub_natCast hk htz'.ge]⟩
    refine ⟨_, mem_frontier_discWithHoles_iff.2 ⟨hzP, Or.inl htz'⟩,
      (2 * g + 2 - ‖x - mid g‖) / (2 * g + 2 - t * ‖x - mid g‖),
      ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [collar_outer hg htz', hsm, add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul]
    have h2 : ((2 * (g : ℝ) + 2 - ‖x - mid g‖) / (2 * g + 2 - t * ‖x - mid g‖) +
        (1 - (2 * g + 2 - ‖x - mid g‖) / (2 * g + 2 - t * ‖x - mid g‖)) *
          ((2 * g + 2) / (t * ‖x - mid g‖))) * t = 1 := by
      exact collar_param_aux (by linarith) ht0.ne' hxm0.ne'
    rw [h2]
    simp

/-- The frontier of the standard handlebody, written as the bottom, the top and the wall of the
product of the disc with holes and the interval. -/
theorem frontier_handlebody_eq (g : ℕ) :
    frontier (handlebody g) = {p : ℂ × ℝ | p.1 ∈ discWithHoles g ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (p.2 = 0 ∨ p.2 = 1 ∨ p.1 ∈ frontier (discWithHoles g))} := by
  rw [frontier_handlebody]
  ext ⟨z, t⟩
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro (⟨hz, rfl | rfl⟩ | ⟨hz, ht⟩)
    · exact ⟨hz, ⟨le_rfl, zero_le_one⟩, Or.inl rfl⟩
    · exact ⟨hz, ⟨zero_le_one, le_rfl⟩, Or.inr (Or.inl rfl)⟩
    · exact ⟨(isClosed_discWithHoles g).frontier_subset hz, ht, Or.inr (Or.inr hz)⟩
  · rintro ⟨hz, ht, h | h | h⟩
    · exact Or.inl ⟨hz, Or.inl h⟩
    · exact Or.inl ⟨hz, Or.inr h⟩
    · exact Or.inr ⟨h, ht⟩

/-- The boundary surface of the standard handlebody of positive genus is the double of the
enlarged disc with holes: the two sheets `s = ± √(height g x)`. -/
theorem nonempty_homeomorph_frontier_handlebody_double {g : ℕ} (hg : 0 < g) :
    Nonempty (frontier (handlebody g) ≃ₜ
      {q : ℂ × ℝ | q.1 ∈ {x : ℂ | 0 ≤ height g x} ∧ q.2 ^ 2 = height g q.1}) := by
  have hc : IsCompact (frontier (handlebody g)) :=
    (isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (isClosed_handlebody g).frontier_subset
  rw [frontier_handlebody_eq] at hc ⊢
  exact exists_homeomorph_collarDouble hc (continuous_collar g) (continuous_height g)
    (collar_one g) (isClosed_discWithHoles g).frontier_subset
    (fun x hx => (height_pos hg hx).le) (fun x hx => height_pos hg hx) (fun x hx => hx)
    (fun z hz τ hτ => collar_mem hg hz hτ)
    (fun z hz τ hτ => height_collar_eq_zero_iff hg hz hτ)
    (fun z hz z' hz' τ hτ τ' hτ' h => collar_injective hg hz hz' hτ hτ' h)
    (fun x hx => exists_collar_eq hg hx.1 hx.2)

/-- The homeomorphism of `ℂ × ℝ` with Euclidean three-space which carries the double of the
enlarged disc with holes onto the standard surface of genus `g`. -/
noncomputable def toStdSpace {g : ℕ} (hg : 0 < g) : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[(toStd g p.1).re, (toStd g p.1).im, p.2]
  invFun q := (ofStd g ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I), q 2)
  left_inv p := by
    simp [Complex.re_add_im, ofStd_toStd hg]
  right_inv q := by
    ext i
    fin_cases i <;> simp [toStd_ofStd hg]
  continuous_toFun := by
    have hre : Continuous fun p : ℂ × ℝ => (toStd g p.1).re :=
      Complex.continuous_re.comp ((continuous_toStd g).comp continuous_fst)
    have him : Continuous fun p : ℂ × ℝ => (toStd g p.1).im :=
      Complex.continuous_im.comp ((continuous_toStd g).comp continuous_fst)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using hre
    · simpa using him
    · simpa using continuous_snd
  continuous_invFun := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 := PiLp.continuous_apply 2 _ 1
    have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := PiLp.continuous_apply 2 _ 2
    exact ((continuous_ofStd g).comp (by fun_prop)).prodMk h2

/-- The formula for `toStdSpace`. -/
theorem toStdSpace_apply {g : ℕ} (hg : 0 < g) (p : ℂ × ℝ) :
    toStdSpace hg p = !₂[(toStd g p.1).re, (toStd g p.1).im, p.2] := rfl

end HandlebodyBoundary

open HandlebodyBoundary in
/-- **The boundary surface of the standard handlebody of genus `g` is the closed surface of genus
`g`**: the frontier of `handlebody g` in `ℂ × ℝ` is homeomorphic to `Surface.standard g`. -/
theorem nonempty_homeomorph_frontier_handlebody_standard (g : ℕ) :
    Nonempty (frontier (handlebody g) ≃ₜ Surface.standard g) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨e⟩ := nonempty_homeomorph_frontier_handlebody_zero
    have h : Surface.standard 0 = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      ext q
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp only [Surface.standard, mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      constructor <;> intro h <;> linarith
    exact ⟨e.trans (Homeomorph.setCongr h.symm)⟩
  · obtain ⟨e⟩ := nonempty_homeomorph_frontier_handlebody_double hg
    refine ⟨e.trans ((toStdSpace hg).subtype fun q => ?_)⟩
    change (q.1 ∈ {x : ℂ | 0 ≤ height g x} ∧ q.2 ^ 2 = height g q.1) ↔
      toStdSpace hg q ∈ Surface.standard g
    have h1 : toStdSpace hg q ∈ Surface.standard g ↔ q.2 ^ 2 = height g q.1 := by
      rw [toStdSpace_apply]
      simp [Surface.standard, height, Surface.StandardModel.profile]
    rw [h1]
    exact ⟨fun h => h.2, fun h => ⟨by rw [mem_ofPred_eq, ← h]; exact sq_nonneg _, h⟩⟩

/-- The boundary surface of the standard handlebody of genus `g` is a closed orientable surface
of genus `g`. -/
theorem isOfType_frontier_handlebody (g : ℕ) :
    Surface.IsOfType (frontier (handlebody g)) g 0 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_frontier_handlebody_standard g
  exact Surface.isOfType_of_homeomorph_standard e

end Manifold3
