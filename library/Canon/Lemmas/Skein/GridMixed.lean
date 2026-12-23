import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.GridMoves
import Canon.Lemmas.Skein.GridState
import Canon.Lemmas.Skein.CheckerLattice
import Canon.Lemmas.Skein.BandShear

/-!
# The self-crossing band of a mixed state of the square grid

On the checkerboard quotient of the square grid there are two crossings: the grid points with
even and with odd coordinate sum.  Smoothing the even ones and keeping the odd ones leaves a
single curve which crosses itself once; its lift is a staircase with steps of length `2`, which
passes through the integer points `(1, 0)`, `(2, 0)`, `(2, 1)`, `(2, 2)`, `(3, 2)` and so on,
turning at the points with even coordinate sum and crossing the grid lines at the points with
odd coordinate sum.

The first part of this file studies the centre line of that staircase in the diagonal
coordinates `U = x + y`, `V = y - x`, where it is the graph of a smoothed triangle wave,
together with the height function of the crossings, and locates the strip around it in each
unit square of the grid.  The second part constructs a band around the staircase, modulo the
checkerboard lattice, which sweeps out the grid link of the mixed state and runs through the
two strands of the remaining crossing lengthwise, so that the skein relation can be applied
there.

## Main definitions and results

* `Skein.zigzag l`: the centre line `V = zigzag l U`, with corners rounded at scale `l`.
* `Skein.crossHeight l x y`: a hill where the horizontal steps cross the grid lines and a dip
  where the vertical steps do.
* `Skein.zigzag_strip_cases`: in the unit square around an integer point the strip of half-width
  `l / 2` around the zigzag is one arc of the `0`-smoothing, or one strand of the crossing.
* `Skein.zigzag_strip_lower`, `Skein.zigzag_strip_upper`, `Skein.zigzag_strip_over`,
  `Skein.zigzag_strip_under`: conversely the distance to the zigzag in the four kinds of unit
  squares which it meets.
* `Skein.zigzag_strip_separated`: points of the strip which differ by a vector of the
  checkerboard lattice and lie at the same height differ by a multiple of the period.
* `Skein.mixedSet ε l`: the strip around the staircase, with a hill and a dip at the crossings.
* `Skein.saturation_mixedSet`: its translates by the checkerboard lattice make up the grid link
  of the mixed state.
* `Skein.mixedBand ε l`: the band, obtained from the strip with cross-sections along the diagonal
  by shearing the cross-sections lengthwise until they are perpendicular to the grid lines at
  the crossings.
* `Skein.exists_mixedBand`: the band of the mixed state and its two strands at the crossing.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein

section Zigzag

/-- The centre line of the staircase with steps of length `2`, in diagonal coordinates: a
smoothed triangle wave of period `4` with values between `-2` and `0`, with its lower corners at
`U ≡ 2` and its upper corners at `U ≡ 0` modulo `4`, rounded at scale `l`. -/
def zigzag (l U : ℝ) : ℝ :=
  -2 + 2 * triWave (l / 2) ((U - 2) / 2)

/-- The zigzag is smooth. -/
theorem contDiff_zigzag {l : ℝ} (hl : 0 < l) (hl' : l < 4 / 3) : ContDiff ℝ ∞ (zigzag l) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_triWave (by linarith) (by linarith)).comp
    ((contDiff_id.sub contDiff_const).div_const 2)))

/-- The zigzag has period `4`. -/
theorem zigzag_add_four_mul_int (l U : ℝ) (k : ℤ) : zigzag l (U + 4 * k) = zigzag l U := by
  unfold zigzag
  rw [show (U + 4 * (k : ℝ) - 2) / 2 = (U - 2) / 2 + 2 * k by ring, triWave_add_two_mul_int]

/-- The zigzag has period `4`. -/
theorem zigzag_add_four (l U : ℝ) : zigzag l (U + 4) = zigzag l U := by
  have := zigzag_add_four_mul_int l U 1
  simpa using this

/-- Shifting the zigzag by half a period reflects it in the line `V = -1`. -/
theorem zigzag_add_two {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (U : ℝ) :
    zigzag l (U + 2) = -2 - zigzag l U := by
  unfold zigzag
  rw [show (U + 2 - 2) / 2 = (U - 2) / 2 + 1 by ring,
    triWave_add_one (by linarith) (by linarith)]
  ring

/-- Two rounded corners at half the scale make one rounded corner. -/
theorem two_mul_corner_half (l x : ℝ) : 2 * corner (l / 2) (x / 2) = corner l x := by
  unfold corner
  by_cases hl : l = 0
  · simp [hl]
  · rw [show x / 2 / (l / 2) = x / l by field_simp]
    ring

/-- Near its lower corners the zigzag is a rounded corner. -/
theorem zigzag_near_two {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) {U : ℝ}
    (h : |U - 2| ≤ 2 - 3 / 2 * l) : zigzag l U = -2 + corner l (U - 2) := by
  unfold zigzag
  have h1 : |(U - 2) / 2 - 2 * ((0 : ℤ) : ℝ)| ≤ 1 - 3 / 2 * (l / 2) := by
    rw [abs_le] at h ⊢
    constructor <;> push_cast <;> linarith [h.1, h.2]
  rw [triWave_near_even (by linarith) (by linarith) 0 h1]
  push_cast
  rw [mul_zero, sub_zero, two_mul_corner_half]

/-- Near its upper corners the zigzag is a rounded corner turned upside down. -/
theorem zigzag_near_zero {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) {U : ℝ}
    (h : |U| ≤ 2 - 3 / 2 * l) : zigzag l U = -corner l U := by
  have h1 := zigzag_add_two hl hl' U
  have h2 : zigzag l (U + 2) = -2 + corner l (U + 2 - 2) :=
    zigzag_near_two hl hl' (by rwa [add_sub_cancel_right])
  rw [add_sub_cancel_right] at h2
  linarith

/-- On the steps from an upper corner down to a lower corner the zigzag has slope `-1`. -/
theorem zigzag_of_le_two {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) {U : ℝ} (h1 : 3 / 2 * l ≤ U)
    (h2 : U ≤ 2 - 3 / 2 * l) : zigzag l U = -U := by
  rw [zigzag_near_two hl hl' (abs_le.2 ⟨by linarith, by linarith⟩),
    corner_eq_abs hl (U := U - 2) (by rw [abs_of_nonpos (by linarith)]; linarith),
    abs_of_nonpos (by linarith)]
  ring

/-- On the steps from a lower corner up to an upper corner the zigzag has slope `1`. -/
theorem zigzag_of_two_le {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) {U : ℝ} (h1 : 2 + 3 / 2 * l ≤ U)
    (h2 : U ≤ 4 - 3 / 2 * l) : zigzag l U = U - 4 := by
  rw [zigzag_near_two hl hl' (abs_le.2 ⟨by linarith, by linarith⟩),
    corner_eq_abs hl (U := U - 2) (by rw [abs_of_nonneg (by linarith)]; linarith),
    abs_of_nonneg (by linarith)]
  ring

/-- The train of hills vanishes in the gaps between the hills. -/
theorem hillWave_eq_zero_of_gap {l u : ℝ} (hl : 0 < l) (k : ℤ) (h1 : l ≤ u - k)
    (h2 : u - k ≤ 1 - l) : hillWave l u = 0 := by
  refine hillWave_eq_zero hl ?_
  have h3 := abs_le.1 (abs_sub_round u)
  have h4 : (k : ℝ) - 1 < round u := by linarith [h3.1, h3.2]
  have h5 : (round u : ℝ) < k + 2 := by linarith [h3.1, h3.2]
  have h6 : k - 1 < round u := by exact_mod_cast h4
  have h7 : round u < k + 2 := by exact_mod_cast h5
  have hcases : round u = k ∨ round u = k + 1 := by omega
  rcases hcases with hm | hm
  · rw [hm, abs_of_nonneg (by linarith)]
    exact h1
  · rw [hm]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- The height function of the crossings of the staircase: a hill of height `l` and half-width
`l` in the first coordinate at the odd integers, minus the same in the second coordinate. -/
def crossHeight (l x y : ℝ) : ℝ :=
  l * hillWave (l / 2) ((x - 1) / 2) - l * hillWave (l / 2) ((y - 1) / 2)

/-- The height function is smooth. -/
theorem contDiff_crossHeight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : ℝ}
    (hl : 0 < l) (hl' : l < 1) {x y : X → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun p => crossHeight l (x p) (y p) := by
  have h : ContDiff ℝ ∞ (hillWave (l / 2)) := contDiff_hillWave (by linarith) (by linarith)
  exact (contDiff_const.mul (h.comp ((hx.sub contDiff_const).div_const 2))).sub
    (contDiff_const.mul (h.comp ((hy.sub contDiff_const).div_const 2)))

/-- Near an odd integer `2 k + 1` the hills of the height function are `hill` at scale `l`. -/
theorem hillWave_half_of_odd {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1) (k : ℤ) {x X : ℝ}
    (hx : x = 2 * k + 1 + X) (hX : |X| ≤ 1) : hillWave (l / 2) ((x - 1) / 2) = hill (X / l) := by
  have h1 : |(x - 1) / 2 - k| ≤ 1 / 2 := by
    rw [hx, abs_le] at *
    constructor <;> linarith [hX.1, hX.2]
  rw [hillWave_eq (by linarith) (by linarith) k h1, hx]
  congr 1
  field_simp
  ring

/-- Near an even integer `2 k` the hills of the height function vanish. -/
theorem hillWave_half_of_even {l : ℝ} (hl : 0 < l) (k : ℤ) {x X : ℝ} (hx : x = 2 * k + X)
    (hX : |X| ≤ 1 - l) : hillWave (l / 2) ((x - 1) / 2) = 0 := by
  have hX' := abs_le.1 hX
  refine hillWave_eq_zero_of_gap (by linarith) (k - 1) ?_ ?_
  · rw [hx]
    push_cast
    linarith [hX'.1]
  · rw [hx]
    push_cast
    linarith [hX'.2]

/-- Around its lower corners the zigzag is a rounded corner, in local coordinates. -/
theorem zigzag_lower {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {P : ℝ} (hP : |P| ≤ 1) :
    zigzag l (4 * k + 2 + P) = -2 + corner l P := by
  rw [show (4 * (k : ℝ) + 2 + P) = (2 + P) + 4 * k by ring, zigzag_add_four_mul_int,
    zigzag_near_two hl hl' (by rw [add_sub_cancel_left]; linarith), add_sub_cancel_left]

/-- Around its upper corners the zigzag is a rounded corner turned upside down, in local
coordinates. -/
theorem zigzag_upper {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {P : ℝ} (hP : |P| ≤ 1) :
    zigzag l (4 * k + P) = -corner l P := by
  rw [show (4 * (k : ℝ) + P) = P + 4 * k by ring, zigzag_add_four_mul_int,
    zigzag_near_zero hl hl' (by linarith)]

/-- Around the midpoints of its descending steps the zigzag has slope `-1`, in local
coordinates. -/
theorem zigzag_down {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {P : ℝ}
    (hP : |P| ≤ 1 - 3 / 2 * l) : zigzag l (4 * k + 1 + P) = -1 - P := by
  have h := abs_le.1 hP
  rw [show (4 * (k : ℝ) + 1 + P) = (1 + P) + 4 * k by ring, zigzag_add_four_mul_int,
    zigzag_of_le_two hl hl' (by linarith) (by linarith)]
  ring

/-- Around the midpoints of its ascending steps the zigzag has slope `1`, in local
coordinates. -/
theorem zigzag_up {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {P : ℝ}
    (hP : |P| ≤ 1 - 3 / 2 * l) : zigzag l (4 * k + 3 + P) = P - 1 := by
  have h := abs_le.1 hP
  rw [show (4 * (k : ℝ) + 3 + P) = (3 + P) + 4 * k by ring, zigzag_add_four_mul_int,
    zigzag_of_two_le hl hl' (by linarith) (by linarith)]
  ring

/-- In the unit square about the integer point `(2 k + 2, 2 k)` the distance to the zigzag is the
distance to the upper left arc of the `0`-smoothing. -/
theorem zigzag_strip_lower {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {X Y : ℝ}
    (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2) :
    (2 * (k : ℝ) + Y) - (2 * k + 2 + X) - zigzag l ((2 * k + 2 + X) + (2 * k + Y)) =
      Y - X - corner l (X + Y) := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  rw [show (2 * (k : ℝ) + 2 + X) + (2 * k + Y) = 4 * k + 2 + (X + Y) by ring,
    zigzag_lower hl hl' k (abs_le.2 ⟨by linarith, by linarith⟩)]
  ring

/-- In the unit square about the integer point `(2 k, 2 k)` the distance to the zigzag is the
distance to the lower right arc of the `0`-smoothing. -/
theorem zigzag_strip_upper {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {X Y : ℝ}
    (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2) :
    (2 * (k : ℝ) + Y) - (2 * k + X) - zigzag l ((2 * k + X) + (2 * k + Y)) =
      Y - X + corner l (X + Y) := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  rw [show (2 * (k : ℝ) + X) + (2 * k + Y) = 4 * k + (X + Y) by ring,
    zigzag_upper hl hl' k (abs_le.2 ⟨by linarith, by linarith⟩)]
  ring

/-- Near the integer point `(2 k + 1, 2 k)` the distance to the zigzag is twice the distance to
the first grid line through that point. -/
theorem zigzag_strip_over {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {X Y : ℝ}
    (hXY : |X + Y| ≤ 1 - 3 / 2 * l) :
    (2 * (k : ℝ) + Y) - (2 * k + 1 + X) - zigzag l ((2 * k + 1 + X) + (2 * k + Y)) = 2 * Y := by
  rw [show (2 * (k : ℝ) + 1 + X) + (2 * k + Y) = 4 * k + 1 + (X + Y) by ring,
    zigzag_down hl hl' k hXY]
  ring

/-- Near the integer point `(2 k + 2, 2 k + 1)` the distance to the zigzag is twice the distance
to the second grid line through that point. -/
theorem zigzag_strip_under {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (k : ℤ) {X Y : ℝ}
    (hXY : |X + Y| ≤ 1 - 3 / 2 * l) :
    (2 * (k : ℝ) + 1 + Y) - (2 * k + 2 + X) - zigzag l ((2 * k + 2 + X) + (2 * k + 1 + Y)) =
      -(2 * X) := by
  rw [show (2 * (k : ℝ) + 2 + X) + (2 * k + 1 + Y) = 4 * k + 3 + (X + Y) by ring,
    zigzag_up hl hl' k hXY]
  ring

/-- The height function vanishes in the unit squares about the points with even coordinates. -/
theorem crossHeight_even_even {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (i j : ℤ) {X Y : ℝ}
    (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2) : crossHeight l (2 * i + X) (2 * j + Y) = 0 := by
  unfold crossHeight
  rw [hillWave_half_of_even hl i rfl (hX.trans (by linarith)),
    hillWave_half_of_even hl j rfl (hY.trans (by linarith))]
  ring

/-- In the unit square about a point with odd first and even second coordinate the height
function is the hill along the first coordinate. -/
theorem crossHeight_odd_even {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (i j : ℤ) {X Y : ℝ}
    (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2) :
    crossHeight l (2 * i + 1 + X) (2 * j + Y) = l * hill (X / l) := by
  unfold crossHeight
  rw [hillWave_half_of_odd hl (by linarith) i rfl (hX.trans (by linarith)),
    hillWave_half_of_even hl j rfl (hY.trans (by linarith))]
  ring

/-- In the unit square about a point with even first and odd second coordinate the height
function is minus the hill along the second coordinate. -/
theorem crossHeight_even_odd {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 2) (i j : ℤ) {X Y : ℝ}
    (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2) :
    crossHeight l (2 * i + X) (2 * j + 1 + Y) = -(l * hill (Y / l)) := by
  unfold crossHeight
  rw [hillWave_half_of_even hl i rfl (hX.trans (by linarith)),
    hillWave_half_of_odd hl (by linarith) j rfl (hY.trans (by linarith))]
  ring

/-- The rounded corner lies between the absolute value, the scale, and their sum. -/
theorem corner_bounds {l : ℝ} (hl : 0 < l) (P : ℝ) :
    l ≤ corner l P ∧ P ≤ corner l P ∧ -P ≤ corner l P ∧
      (corner l P ≤ P + l ∨ corner l P ≤ -P + l) := by
  refine ⟨le_corner hl P, (le_abs_self P).trans (abs_le_corner hl P),
    (neg_le_abs P).trans (abs_le_corner hl P), ?_⟩
  have h := corner_le hl P
  rcases abs_cases P with ⟨e, _⟩ | ⟨e, _⟩
  · left
    rwa [e] at h
  · right
    rwa [e] at h

/-- **The strip around the zigzag, square by square.**  A point of the strip of half-width
`l / 2` around the zigzag, written as `(a + X, b + Y)` in the unit square about an integer point
`(a, b)`, lies on the upper left arc of the `0`-smoothing at a point `(2 k + 2, 2 k)`, or on the
lower right arc of the `0`-smoothing at a point `(2 k, 2 k)`, or on the strip along the first
grid line at a point `(2 k + 1, 2 k)`, or on the strip along the second grid line at a point
`(2 k + 2, 2 k + 1)`. -/
theorem zigzag_strip_cases {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {a b : ℤ} {X Y : ℝ}
    (hX : |X| ≤ 1 / 2) (hY : |Y| ≤ 1 / 2)
    (h : |(b + Y) - (a + X) - zigzag l ((a + X) + (b + Y))| ≤ l / 2) :
    ∃ k : ℤ,
      (a = 2 * k + 2 ∧ b = 2 * k ∧ |Y - X - corner l (X + Y)| ≤ l / 2) ∨
      (a = 2 * k ∧ b = 2 * k ∧ |Y - X + corner l (X + Y)| ≤ l / 2) ∨
      (a = 2 * k + 1 ∧ b = 2 * k ∧ |Y| ≤ l / 4) ∨
      (a = 2 * k + 2 ∧ b = 2 * k + 1 ∧ |X| ≤ l / 4) := by
  have hX' := abs_le.1 hX
  have hY' := abs_le.1 hY
  have hl2 : l ≤ 1 / 2 := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, a + b = 4 * k ∨ a + b = 4 * k + 1 ∨ a + b = 4 * k + 2 ∨
      a + b = 4 * k + 3 := ⟨(a + b) / 4, by omega⟩
  refine ⟨k, ?_⟩
  rcases hk with hk | hk | hk | hk
  · -- an upper corner
    have hab : (a : ℝ) + b = 4 * k := by exact_mod_cast hk
    have hU : (a + X) + (b + Y) = 4 * k + (X + Y) := by linarith
    rw [hU, zigzag_upper hl hl2 k (abs_le.2 ⟨by linarith, by linarith⟩)] at h
    have h' := abs_le.1 h
    obtain ⟨c1, c2, c3, c4⟩ := corner_bounds hl (X + Y)
    have hn : b - a = 0 := by
      have h1 : ((b - a : ℤ) : ℝ) < 1 := by
        push_cast
        linarith
      have h2 : (-3 : ℝ) < ((b - a : ℤ) : ℝ) := by
        push_cast
        rcases c4 with c4 | c4 <;> linarith
      have h1' : b - a < 1 := by exact_mod_cast h1
      have h2' : -3 < b - a := by exact_mod_cast h2
      by_contra hne
      have h3 : b - a = -2 := by omega
      have h3' : (b : ℝ) - a = -2 := by exact_mod_cast h3
      rcases c4 with c4 | c4 <;> linarith
    refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
    have hn' : (b : ℝ) - a = 0 := by exact_mod_cast hn
    rw [show Y - X + corner l (X + Y) = (b + Y) - (a + X) - -corner l (X + Y) by linarith]
    exact h
  · -- a descending step, crossed over
    have hab : (a : ℝ) + b = 4 * k + 1 := by exact_mod_cast hk
    by_cases hP : |X + Y| ≤ 1 - 3 / 2 * l
    · have hU : (a + X) + (b + Y) = 4 * k + 1 + (X + Y) := by linarith
      rw [hU, zigzag_down hl hl2 k hP] at h
      have h' := abs_le.1 h
      have hn : b - a = -1 := by
        have h1 : ((b - a : ℤ) : ℝ) < 1 := by
          push_cast
          linarith
        have h2 : (-3 : ℝ) < ((b - a : ℤ) : ℝ) := by
          push_cast
          linarith
        have h1' : b - a < 1 := by exact_mod_cast h1
        have h2' : -3 < b - a := by exact_mod_cast h2
        omega
      have hn' : (b : ℝ) - a = -1 := by exact_mod_cast hn
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    · exfalso
      rw [not_le] at hP
      rcases abs_cases (X + Y) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e] at hP
        have hU : (a + X) + (b + Y) = 4 * k + 2 + (X + Y - 1) := by linarith
        rw [hU, zigzag_lower hl hl2 k (abs_le.2 ⟨by linarith, by linarith⟩)] at h
        have h' := abs_le.1 h
        obtain ⟨c1, c2, c3, c4⟩ := corner_bounds hl (X + Y - 1)
        have h1 : ((b - a + 2 : ℤ) : ℝ) < 1 := by
          push_cast
          rcases c4 with c4 | c4 <;> linarith
        have h2 : (-1 : ℝ) < ((b - a + 2 : ℤ) : ℝ) := by
          push_cast
          linarith
        have h1' : b - a + 2 < 1 := by exact_mod_cast h1
        have h2' : -1 < b - a + 2 := by exact_mod_cast h2
        omega
      · rw [e] at hP
        have hU : (a + X) + (b + Y) = 4 * k + (1 + X + Y) := by linarith
        rw [hU, zigzag_upper hl hl2 k (abs_le.2 ⟨by linarith, by linarith⟩)] at h
        have h' := abs_le.1 h
        obtain ⟨c1, c2, c3, c4⟩ := corner_bounds hl (1 + X + Y)
        have h1 : ((b - a : ℤ) : ℝ) < 1 := by
          push_cast
          linarith
        have h2 : (-1 : ℝ) < ((b - a : ℤ) : ℝ) := by
          push_cast
          rcases c4 with c4 | c4 <;> linarith
        have h1' : b - a < 1 := by exact_mod_cast h1
        have h2' : -1 < b - a := by exact_mod_cast h2
        omega
  · -- a lower corner
    have hab : (a : ℝ) + b = 4 * k + 2 := by exact_mod_cast hk
    have hU : (a + X) + (b + Y) = 4 * k + 2 + (X + Y) := by linarith
    rw [hU, zigzag_lower hl hl2 k (abs_le.2 ⟨by linarith, by linarith⟩)] at h
    have h' := abs_le.1 h
    obtain ⟨c1, c2, c3, c4⟩ := corner_bounds hl (X + Y)
    have hn : b - a = -2 := by
      have h1 : ((b - a : ℤ) : ℝ) < 1 := by
        push_cast
        rcases c4 with c4 | c4 <;> linarith
      have h2 : (-3 : ℝ) < ((b - a : ℤ) : ℝ) := by
        push_cast
        linarith
      have h1' : b - a < 1 := by exact_mod_cast h1
      have h2' : -3 < b - a := by exact_mod_cast h2
      by_contra hne
      have h3 : b - a = 0 := by omega
      have h3' : (b : ℝ) - a = 0 := by exact_mod_cast h3
      rcases c4 with c4 | c4 <;> linarith
    refine Or.inl ⟨by omega, by omega, ?_⟩
    have hn' : (b : ℝ) - a = -2 := by exact_mod_cast hn
    rw [show Y - X - corner l (X + Y) = (b + Y) - (a + X) - (-2 + corner l (X + Y)) by linarith]
    exact h
  · -- an ascending step, crossed under
    have hab : (a : ℝ) + b = 4 * k + 3 := by exact_mod_cast hk
    by_cases hP : |X + Y| ≤ 1 - 3 / 2 * l
    · have hU : (a + X) + (b + Y) = 4 * k + 3 + (X + Y) := by linarith
      rw [hU, zigzag_up hl hl2 k hP] at h
      have h' := abs_le.1 h
      have hn : b - a = -1 := by
        have h1 : ((b - a : ℤ) : ℝ) < 1 := by
          push_cast
          linarith
        have h2 : (-3 : ℝ) < ((b - a : ℤ) : ℝ) := by
          push_cast
          linarith
        have h1' : b - a < 1 := by exact_mod_cast h1
        have h2' : -3 < b - a := by exact_mod_cast h2
        omega
      have hn' : (b : ℝ) - a = -1 := by exact_mod_cast hn
      exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, abs_le.2 ⟨by linarith, by linarith⟩⟩))
    · exfalso
      rw [not_le] at hP
      rcases abs_cases (X + Y) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e] at hP
        have hU : (a + X) + (b + Y) = 4 * ((k + 1 : ℤ) : ℝ) + (X + Y - 1) := by
          push_cast
          linarith
        rw [hU, zigzag_upper hl hl2 (k + 1) (abs_le.2 ⟨by linarith, by linarith⟩)] at h
        have h' := abs_le.1 h
        obtain ⟨c1, c2, c3, c4⟩ := corner_bounds hl (X + Y - 1)
        have h1 : ((b - a : ℤ) : ℝ) < 1 := by
          push_cast
          linarith
        have h2 : (-1 : ℝ) < ((b - a : ℤ) : ℝ) := by
          push_cast
          rcases c4 with c4 | c4 <;> linarith
        have h1' : b - a < 1 := by exact_mod_cast h1
        have h2' : -1 < b - a := by exact_mod_cast h2
        omega
      · rw [e] at hP
        have hU : (a + X) + (b + Y) = 4 * k + 2 + (1 + X + Y) := by linarith
        rw [hU, zigzag_lower hl hl2 k (abs_le.2 ⟨by linarith, by linarith⟩)] at h
        have h' := abs_le.1 h
        obtain ⟨c1, c2, c3, c4⟩ := corner_bounds hl (1 + X + Y)
        have h1 : ((b - a + 2 : ℤ) : ℝ) < 1 := by
          push_cast
          rcases c4 with c4 | c4 <;> linarith
        have h2 : (-1 : ℝ) < ((b - a + 2 : ℤ) : ℝ) := by
          push_cast
          linarith
        have h1' : b - a + 2 < 1 := by exact_mod_cast h1
        have h2' : -1 < b - a + 2 := by exact_mod_cast h2
        omega

/-- **The strip around the zigzag meets its translates only along its period.**  Two points of
the strip around the zigzag which differ by a vector of the checkerboard lattice and at which the
height function takes the same value differ by a multiple of the period `(2, 2)`. -/
theorem zigzag_strip_separated {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {x y x' y' : ℝ} {m n : ℤ}
    (hmn : 2 ∣ m - n) (hx : x - x' = m) (hy : y - y' = n)
    (h : |y - x - zigzag l (x + y)| ≤ l / 2) (h' : |y' - x' - zigzag l (x' + y')| ≤ l / 2)
    (hh : crossHeight l x y = crossHeight l x' y') :
    ∃ k : ℤ, x = x' + 2 * k ∧ y = y' + 2 * k := by
  have hl2 : l ≤ 1 / 2 := by linarith
  obtain ⟨a, ha0⟩ : ∃ a : ℤ, a = round x := ⟨_, rfl⟩
  obtain ⟨b, hb0⟩ : ∃ b : ℤ, b = round y := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = x - a := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = y - b := ⟨_, rfl⟩
  have hX : |X| ≤ 1 / 2 := by
    rw [hXdef, ha0]
    exact abs_sub_round x
  have hY : |Y| ≤ 1 / 2 := by
    rw [hYdef, hb0]
    exact abs_sub_round y
  have e1 : x = a + X := by rw [hXdef]; ring
  have e2 : y = b + Y := by rw [hYdef]; ring
  have e1' : x' = ((a - m : ℤ) : ℝ) + X := by
    push_cast
    linarith
  have e2' : y' = ((b - n : ℤ) : ℝ) + Y := by
    push_cast
    linarith
  obtain ⟨k, c⟩ := zigzag_strip_cases hl hl' (a := a) (b := b) hX hY (by rw [← e1, ← e2]; exact h)
  obtain ⟨k', c'⟩ := zigzag_strip_cases hl hl' (a := a - m) (b := b - n) hX hY
    (by rw [← e1', ← e2']; exact h')
  have hsame : ∀ j : ℤ, m = 2 * j → n = 2 * j → ∃ k : ℤ, x = x' + 2 * k ∧ y = y' + 2 * k := by
    intro j hm hn
    refine ⟨j, ?_, ?_⟩
    · have : (m : ℝ) = 2 * j := by exact_mod_cast hm
      linarith
    · have : (n : ℝ) = 2 * j := by exact_mod_cast hn
      linarith
  have hhill : ∀ Z : ℝ, |Z| ≤ l / 4 → 0 < l * hill (Z / l) := by
    intro Z hZ
    refine mul_pos hl (hill_pos_iff.2 ?_)
    rw [abs_div, abs_of_pos hl, div_lt_one hl]
    linarith
  have hhill' : ∀ Z : ℝ, 0 ≤ l * hill (Z / l) := fun Z => mul_nonneg hl.le (hill_nonneg _)
  have hc0 := le_corner hl (X + Y)
  rcases c with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
    rcases c' with ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩ | ⟨ha', hb', hc'⟩
  · exact hsame (k - k') (by omega) (by omega)
  · exfalso
    linarith [(abs_le.1 hc).1, (abs_le.1 hc').2]
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    linarith [(abs_le.1 hc).2, (abs_le.1 hc').1]
  · exact hsame (k - k') (by omega) (by omega)
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    omega
  · exact hsame (k - k') (by omega) (by omega)
  · exfalso
    have ex : x = 2 * (k : ℝ) + 1 + X := by
      have : (a : ℝ) = 2 * k + 1 := by exact_mod_cast ha
      linarith
    have ey : y = 2 * (k : ℝ) + Y := by
      have : (b : ℝ) = 2 * k := by exact_mod_cast hb
      linarith
    have ex' : x' = 2 * ((k' + 1 : ℤ) : ℝ) + X := by
      have : ((a - m : ℤ) : ℝ) = 2 * k' + 2 := by exact_mod_cast ha'
      push_cast
      linarith
    have ey' : y' = 2 * (k' : ℝ) + 1 + Y := by
      have : ((b - n : ℤ) : ℝ) = 2 * k' + 1 := by exact_mod_cast hb'
      linarith
    rw [ex, ey, ex', ey', crossHeight_odd_even hl hl2 k k hX hY,
      crossHeight_even_odd hl hl2 (k' + 1) k' hX hY] at hh
    linarith [hhill X hc', hhill' Y]
  · exfalso
    omega
  · exfalso
    omega
  · exfalso
    have ex : x = 2 * ((k + 1 : ℤ) : ℝ) + X := by
      have : (a : ℝ) = 2 * k + 2 := by exact_mod_cast ha
      push_cast
      linarith
    have ey : y = 2 * (k : ℝ) + 1 + Y := by
      have : (b : ℝ) = 2 * k + 1 := by exact_mod_cast hb
      linarith
    have ex' : x' = 2 * (k' : ℝ) + 1 + X := by
      have : ((a - m : ℤ) : ℝ) = 2 * k' + 1 := by exact_mod_cast ha'
      linarith
    have ey' : y' = 2 * (k' : ℝ) + Y := by
      have : ((b - n : ℤ) : ℝ) = 2 * k' := by exact_mod_cast hb'
      linarith
    rw [ex, ey, ex', ey', crossHeight_even_odd hl hl2 (k + 1) k hX hY,
      crossHeight_odd_even hl hl2 k' k' hX hY] at hh
    linarith [hhill X hc, hhill' Y]
  · exact hsame (k - k') (by omega) (by omega)

end Zigzag

/-- The strip of half-width `l / 2`, measured along the diagonal, around the staircase with
steps of length `2`, at the height of the hills and dips of its crossings.  For `ε = 1` the
staircase runs through `(1, 0)`, `(2, 0)`, `(2, 1)`, `(2, 2)`; for `ε = -1` it is reflected in
the second coordinate axis. -/
def mixedSet (ε l : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 1 - ε * p 0 - zigzag l (ε * p 0 + p 1)| ≤ l / 2 ∧
    p 2 = crossHeight l (ε * p 0) (p 1)}

/-- The grid link of a mixed state, which carries crossings at the grid points with odd
coordinate sum and the same smoothing at all the others, in the unit square about a grid
point. -/
theorem mem_gridSet_mixed_iff {l : ℝ} (hl : 0 < l) {e : ℤ} {σ : ℤ × ℤ → Tile}
    (hodd : ∀ a b : ℤ, Odd (a + b) → σ (a, b) = Tile.cross)
    (hev : ∀ a b : ℤ, Even (a + b) →
      (e = 1 ∧ σ (a, b) = Tile.zero) ∨ (e = -1 ∧ σ (a, b) = Tile.infty))
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ gridSet l σ ↔
      (Even (round (p 0) + round (p 1)) ∧ p 2 = 0 ∧
        |(|(p 1 - round (p 1)) - e * (p 0 - round (p 0))|) -
          corner l (e * (p 0 - round (p 0)) + (p 1 - round (p 1)))| ≤ l / 2) ∨
      (Odd (round (p 0) + round (p 1)) ∧
        ((|p 1 - round (p 1)| ≤ l / 4 ∧ p 2 = l * hill ((p 0 - round (p 0)) / l)) ∨
          (|p 0 - round (p 0)| ≤ l / 4 ∧ p 2 = -(l * hill ((p 1 - round (p 1)) / l))))) := by
  rcases Int.even_or_odd (round (p 0) + round (p 1)) with hpar | hpar
  · have hno : ¬ Odd (round (p 0) + round (p 1)) := Int.not_odd_iff_even.2 hpar
    rcases hev _ _ hpar with ⟨he1, hσ⟩ | ⟨he1, hσ⟩
    · rw [mem_gridSet_iff_of_zero hl hσ, he1]
      simp only [Int.cast_one, one_mul]
      constructor
      · intro h
        exact Or.inl ⟨hpar, h⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact absurd h hno
    · rw [mem_gridSet_iff_of_infty hl hσ, he1]
      have h1 : (p 1 - round (p 1)) - ((-1 : ℤ) : ℝ) * (p 0 - round (p 0)) =
          (p 0 - round (p 0)) + (p 1 - round (p 1)) := by
        push_cast
        ring
      have h2 : ((-1 : ℤ) : ℝ) * (p 0 - round (p 0)) + (p 1 - round (p 1)) =
          (p 1 - round (p 1)) - (p 0 - round (p 0)) := by
        push_cast
        ring
      rw [h1, h2]
      constructor
      · intro h
        exact Or.inl ⟨hpar, h⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact absurd h hno
  · have hno : ¬ Even (round (p 0) + round (p 1)) := Int.not_even_iff_odd.2 hpar
    rw [mem_gridSet_iff_of_cross hl (hodd _ _ hpar)]
    unfold hillWave
    constructor
    · intro h
      exact Or.inr ⟨hpar, h⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h hno
      · exact h

/-- The strip around the staircase lies on the grid link of the mixed state. -/
theorem mixedSet_subset_gridSet {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {e : ℤ}
    (he : e = 1 ∨ e = -1) {σ : ℤ × ℤ → Tile}
    (hodd : ∀ a b : ℤ, Odd (a + b) → σ (a, b) = Tile.cross)
    (hev : ∀ a b : ℤ, Even (a + b) →
      (e = 1 ∧ σ (a, b) = Tile.zero) ∨ (e = -1 ∧ σ (a, b) = Tile.infty)) :
    mixedSet e l ⊆ gridSet l σ := by
  rintro p ⟨hs, hh⟩
  rw [mem_gridSet_mixed_iff hl hodd hev]
  have hl2 : l ≤ 1 / 2 := by linarith
  obtain ⟨a, ha0⟩ : ∃ a : ℤ, a = round (p 0) := ⟨_, rfl⟩
  obtain ⟨b, hb0⟩ : ∃ b : ℤ, b = round (p 1) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = p 0 - a := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = p 1 - b := ⟨_, rfl⟩
  have hX : |X| ≤ 1 / 2 := by
    rw [hXdef, ha0]
    exact abs_sub_round _
  have hY : |Y| ≤ 1 / 2 := by
    rw [hYdef, hb0]
    exact abs_sub_round _
  have habs : ∀ Z : ℝ, |(e : ℝ) * Z| = |Z| := by
    intro Z
    rcases he with rfl | rfl <;> simp
  have hhill : ∀ Z : ℝ, hill ((e : ℝ) * Z / l) = hill (Z / l) := by
    intro Z
    rcases he with rfl | rfl
    · simp
    · push_cast
      rw [show (-1 : ℝ) * Z / l = -(Z / l) by ring, hill_neg]
  obtain ⟨a', ha'⟩ : ∃ a' : ℤ, a' = e * a := ⟨_, rfl⟩
  have hpar : a' = a ∨ a' = -a := by
    rcases he with rfl | rfl
    · left
      rw [ha']
      ring
    · right
      rw [ha']
      ring
  have e0 : (e : ℝ) * p 0 = a' + (e : ℝ) * X := by
    rw [ha', hXdef]
    push_cast
    ring
  have e1 : p 1 = b + Y := by
    rw [hYdef]
    ring
  have hX' : |(e : ℝ) * X| ≤ 1 / 2 := (habs X).le.trans hX
  rw [e0, e1] at hs hh
  rw [← ha0, ← hb0, ← hXdef, ← hYdef]
  obtain ⟨k, c⟩ := zigzag_strip_cases hl hl' (a := a') (b := b) hX' hY hs
  have hc0 := le_corner hl ((e : ℝ) * X + Y)
  rcases c with ⟨ca, cb, cc⟩ | ⟨ca, cb, cc⟩ | ⟨ca, cb, cc⟩ | ⟨ca, cb, cc⟩
  · refine Or.inl ⟨by rw [Int.even_iff]; omega, ?_, ?_⟩
    · have h1 : (a' : ℝ) = 2 * ((k + 1 : ℤ) : ℝ) := by
        rw [ca]
        push_cast
        ring
      have h2 : (b : ℝ) = 2 * (k : ℝ) := by exact_mod_cast cb
      rw [hh, h1, h2]
      exact crossHeight_even_even hl hl2 (k + 1) k hX' hY
    · have h3 := abs_le.1 cc
      rw [abs_of_nonneg (show 0 ≤ Y - (e : ℝ) * X by linarith)]
      exact cc
  · refine Or.inl ⟨by rw [Int.even_iff]; omega, ?_, ?_⟩
    · have h1 : (a' : ℝ) = 2 * (k : ℝ) := by exact_mod_cast ca
      have h2 : (b : ℝ) = 2 * (k : ℝ) := by exact_mod_cast cb
      rw [hh, h1, h2]
      exact crossHeight_even_even hl hl2 k k hX' hY
    · have h3 := abs_le.1 cc
      rw [abs_of_nonpos (show Y - (e : ℝ) * X ≤ 0 by linarith), ← abs_neg]
      rw [show -(-(Y - (e : ℝ) * X) - corner l ((e : ℝ) * X + Y)) =
        Y - (e : ℝ) * X + corner l ((e : ℝ) * X + Y) by ring]
      exact cc
  · refine Or.inr ⟨by rw [Int.odd_iff]; omega, Or.inl ⟨cc, ?_⟩⟩
    have h1 : (a' : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast ca
    have h2 : (b : ℝ) = 2 * (k : ℝ) := by exact_mod_cast cb
    rw [hh, h1, h2, crossHeight_odd_even hl hl2 k k hX' hY, hhill]
  · refine Or.inr ⟨by rw [Int.odd_iff]; omega, Or.inr ⟨by rwa [habs] at cc, ?_⟩⟩
    have h1 : (a' : ℝ) = 2 * ((k + 1 : ℤ) : ℝ) := by
      rw [ca]
      push_cast
      ring
    have h2 : (b : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast cb
    rw [hh, h1, h2, crossHeight_even_odd hl hl2 (k + 1) k hX' hY]

/-- Every point of the grid link of the mixed state is a translate, by a vector of the
checkerboard lattice, of a point of the strip around the staircase. -/
theorem gridSet_subset_saturation_mixedSet {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {e : ℤ}
    (he : e = 1 ∨ e = -1) {σ : ℤ × ℤ → Tile}
    (hodd : ∀ a b : ℤ, Odd (a + b) → σ (a, b) = Tile.cross)
    (hev : ∀ a b : ℤ, Even (a + b) →
      (e = 1 ∧ σ (a, b) = Tile.zero) ∨ (e = -1 ∧ σ (a, b) = Tile.infty)) :
    gridSet l σ ⊆ saturation checkerLattice (mixedSet e l) := by
  intro p hp
  rw [mem_gridSet_mixed_iff hl hodd hev] at hp
  have hl2 : l ≤ 1 / 2 := by linarith
  obtain ⟨a, ha0⟩ : ∃ a : ℤ, a = round (p 0) := ⟨_, rfl⟩
  obtain ⟨b, hb0⟩ : ∃ b : ℤ, b = round (p 1) := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = p 0 - a := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = p 1 - b := ⟨_, rfl⟩
  have hX : |X| ≤ 1 / 2 := by
    rw [hXdef, ha0]
    exact abs_sub_round _
  have hY : |Y| ≤ 1 / 2 := by
    rw [hYdef, hb0]
    exact abs_sub_round _
  have habs : ∀ Z : ℝ, |(e : ℝ) * Z| = |Z| := by
    intro Z
    rcases he with rfl | rfl <;> simp
  have hhill : ∀ Z : ℝ, hill ((e : ℝ) * Z / l) = hill (Z / l) := by
    intro Z
    rcases he with rfl | rfl
    · simp
    · push_cast
      rw [show (-1 : ℝ) * Z / l = -(Z / l) by ring, hill_neg]
  have hεε : (e : ℝ) * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  have hX' : |(e : ℝ) * X| ≤ 1 / 2 := (habs X).le.trans hX
  rw [← ha0, ← hb0, ← hXdef, ← hYdef] at hp
  have key : ∀ m n : ℤ, 2 ∣ (e * m - a) - (n - b) →
      |(n + Y) - (m + (e : ℝ) * X) - zigzag l ((m + (e : ℝ) * X) + (n + Y))| ≤ l / 2 →
      p 2 = crossHeight l (m + (e : ℝ) * X) (n + Y) →
      p ∈ saturation checkerLattice (mixedSet e l) := by
    intro m n hdvd hs hh
    refine ⟨!₂[((e * m - a : ℤ) : ℝ), ((n - b : ℤ) : ℝ), 0], vec_mem_checkerLattice_iff.2 hdvd,
      ?_⟩
    have c0 : (p + !₂[((e * m - a : ℤ) : ℝ), ((n - b : ℤ) : ℝ), 0]) 0 =
        p 0 + ((e : ℝ) * m - a) := by simp
    have c1 : (p + !₂[((e * m - a : ℤ) : ℝ), ((n - b : ℤ) : ℝ), 0]) 1 =
        p 1 + ((n : ℝ) - b) := by simp
    have c2 : (p + !₂[((e * m - a : ℤ) : ℝ), ((n - b : ℤ) : ℝ), 0]) 2 = p 2 := by simp
    have e0 : (e : ℝ) * (p 0 + ((e : ℝ) * m - a)) = m + (e : ℝ) * X := by
      rw [hXdef]
      linear_combination (m : ℝ) * hεε
    have e1 : p 1 + ((n : ℝ) - b) = n + Y := by
      rw [hYdef]
      ring
    simp only [mixedSet, mem_ofPred_eq]
    rw [c0, c1, c2, e0, e1]
    exact ⟨hs, hh⟩
  rcases hp with ⟨hpar, hp2, hT⟩ | ⟨hpar, hT⟩
  · rw [Int.even_iff] at hpar
    rcases le_total 0 (Y - (e : ℝ) * X) with hQ | hQ
    · rw [abs_of_nonneg hQ] at hT
      refine key 2 0 ?_ ?_ ?_
      · rcases he with rfl | rfl <;> omega
      · have h := zigzag_strip_lower hl hl2 0 hX' hY
        simp only [Int.cast_zero, mul_zero, zero_add] at h
        simp only [Int.cast_ofNat, Int.cast_zero, zero_add]
        rw [h]
        exact hT
      · have h := crossHeight_even_even hl hl2 1 0 hX' hY
        simp only [Int.cast_zero, Int.cast_one, mul_one, mul_zero, zero_add] at h
        simp only [Int.cast_ofNat, Int.cast_zero, zero_add]
        rw [h, hp2]
    · rw [abs_of_nonpos hQ, ← abs_neg] at hT
      refine key 0 0 ?_ ?_ ?_
      · rcases he with rfl | rfl <;> omega
      · have h := zigzag_strip_upper hl hl2 0 hX' hY
        simp only [Int.cast_zero, mul_zero, zero_add] at h
        simp only [Int.cast_zero, zero_add]
        rw [h]
        rw [show -(-(Y - (e : ℝ) * X) - corner l ((e : ℝ) * X + Y)) =
          Y - (e : ℝ) * X + corner l ((e : ℝ) * X + Y) by ring] at hT
        exact hT
      · have h := crossHeight_even_even hl hl2 0 0 hX' hY
        simp only [Int.cast_zero, mul_zero, zero_add] at h
        simp only [Int.cast_zero, zero_add]
        rw [h, hp2]
  · rw [Int.odd_iff] at hpar
    rcases hT with ⟨hYs, hp2⟩ | ⟨hXs, hp2⟩
    · refine key 1 0 ?_ ?_ ?_
      · rcases he with rfl | rfl <;> omega
      · have hXY : |(e : ℝ) * X + Y| ≤ 1 - 3 / 2 * l := by
          have h1 := abs_le.1 hX'
          have h2 := abs_le.1 hYs
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have h := zigzag_strip_over hl hl2 0 hXY
        simp only [Int.cast_zero, mul_zero, zero_add] at h
        simp only [Int.cast_one, Int.cast_zero, zero_add]
        rw [h]
        have h2 := abs_le.1 hYs
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h := crossHeight_odd_even hl hl2 0 0 hX' hY
        simp only [Int.cast_zero, mul_zero, zero_add] at h
        simp only [Int.cast_one, Int.cast_zero, zero_add]
        rw [h, hp2, hhill]
    · have hXs' : |(e : ℝ) * X| ≤ l / 4 := (habs X).le.trans hXs
      refine key 2 1 ?_ ?_ ?_
      · rcases he with rfl | rfl <;> omega
      · have hXY : |(e : ℝ) * X + Y| ≤ 1 - 3 / 2 * l := by
          have h1 := abs_le.1 hXs'
          have h2 := abs_le.1 hY
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have h := zigzag_strip_under hl hl2 0 hXY
        simp only [Int.cast_zero, mul_zero, zero_add] at h
        simp only [Int.cast_ofNat, Int.cast_one]
        rw [h]
        have h2 := abs_le.1 hXs'
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h := crossHeight_even_odd hl hl2 1 0 hX' hY
        simp only [Int.cast_zero, Int.cast_one, mul_one, mul_zero, zero_add] at h
        simp only [Int.cast_ofNat, Int.cast_one]
        rw [h, hp2]

/-- **The grid link of a mixed state.**  The translates by the checkerboard lattice of the strip
around the staircase with steps of length `2` make up the grid link of the state which carries
crossings at the grid points with odd coordinate sum and `0`-smoothings (for `e = 1`) or
`∞`-smoothings (for `e = -1`) at the others. -/
theorem saturation_mixedSet {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {e : ℤ}
    (he : e = 1 ∨ e = -1) {σ : ℤ × ℤ → Tile}
    (hodd : ∀ a b : ℤ, Odd (a + b) → σ (a, b) = Tile.cross)
    (hev : ∀ a b : ℤ, Even (a + b) →
      (e = 1 ∧ σ (a, b) = Tile.zero) ∨ (e = -1 ∧ σ (a, b) = Tile.infty)) :
    saturation checkerLattice (mixedSet e l) = gridSet l σ := by
  refine Subset.antisymm ?_ (gridSet_subset_saturation_mixedSet hl hl' he hodd hev)
  have hσ : ∀ m n : ℤ, (!₂[(m : ℝ), (n : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) ∈ checkerLattice →
      ∀ a b, σ (a + m, b + n) = σ (a, b) := by
    intro m n hmn a b
    rw [vec_mem_checkerLattice_iff] at hmn
    rcases Int.even_or_odd (a + b) with hpar | hpar
    · have hpar' : Even (a + m + (b + n)) := by
        rw [Int.even_iff] at hpar ⊢
        omega
      rcases hev _ _ hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hev _ _ hpar' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h2, h4]
      · omega
      · omega
      · rw [h2, h4]
    · have hpar' : Odd (a + m + (b + n)) := by
        rw [Int.odd_iff] at hpar ⊢
        omega
      rw [hodd _ _ hpar, hodd _ _ hpar']
  rw [← saturation_gridSet (Γ := checkerLattice)
    (fun γ hγ => exists_eq_vec_of_mem_checkerLattice hγ) l hσ]
  exact saturation_mono _ (mixedSet_subset_gridSet hl hl' he hodd hev)

section Twist

/-- The twist of the cross-sections of the self-crossing band: a smooth function of period `4`
equal to `1` near `1` and to `-1` near `3`, the midpoints of the steps of the staircase. -/
def stepTwist (U : ℝ) : ℝ :=
  zigzag (1 / 4) (U - 1 / 2) - zigzag (1 / 4) (U + 1 / 2)

/-- The twist is smooth. -/
theorem contDiff_stepTwist : ContDiff ℝ ∞ stepTwist :=
  ((contDiff_zigzag (by norm_num) (by norm_num)).comp (contDiff_id.sub contDiff_const)).sub
    ((contDiff_zigzag (by norm_num) (by norm_num)).comp (contDiff_id.add contDiff_const))

/-- The twist has period `4`. -/
theorem stepTwist_add_four (U : ℝ) : stepTwist (U + 4) = stepTwist U := by
  unfold stepTwist
  rw [show U + 4 - 1 / 2 = (U - 1 / 2) + 4 by ring, show U + 4 + 1 / 2 = (U + 1 / 2) + 4 by ring,
    zigzag_add_four, zigzag_add_four]

/-- The twist equals `1` near the midpoints of the descending steps. -/
theorem stepTwist_near_one {U : ℝ} (h : |U - 1| ≤ 1 / 8) : stepTwist U = 1 := by
  have h' := abs_le.1 h
  unfold stepTwist
  rw [zigzag_of_le_two (by norm_num) (by norm_num) (by linarith) (by linarith),
    zigzag_of_le_two (by norm_num) (by norm_num) (by linarith) (by linarith)]
  ring

/-- The twist equals `-1` near the midpoints of the ascending steps. -/
theorem stepTwist_near_three {U : ℝ} (h : |U - 3| ≤ 1 / 8) : stepTwist U = -1 := by
  have h' := abs_le.1 h
  unfold stepTwist
  rw [zigzag_of_two_le (by norm_num) (by norm_num) (by linarith) (by linarith),
    zigzag_of_two_le (by norm_num) (by norm_num) (by linarith) (by linarith)]
  ring

/-- The derivative of the twist is bounded. -/
theorem exists_abs_deriv_stepTwist_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ U, |deriv stepTwist U| ≤ K := by
  have hcont : Continuous (deriv stepTwist) := contDiff_stepTwist.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 4))
  have hper : Function.Periodic (deriv stepTwist) 4 := by
    intro U
    have h : (fun x => stepTwist (x + 4)) = stepTwist := funext stepTwist_add_four
    have h2 := deriv_comp_add_const stepTwist 4 U
    rw [h] at h2
    exact h2.symm
  refine ⟨max C 1, le_max_right _ _, fun U => ?_⟩
  have h0 := hper.int_mul ⌊U / 4⌋ (U - ⌊U / 4⌋ * 4)
  rw [sub_add_cancel] at h0
  rw [h0, ← Real.norm_eq_abs]
  refine (hC _ ⟨?_, ?_⟩).trans (le_max_left _ _)
  · linarith [Int.floor_le (U / 4)]
  · linarith [Int.lt_floor_add_one (U / 4)]

end Twist

section Core

/-- The point of the strip around the staircase with diagonal coordinates `U` and
`zigzag l U + W`, at the height of the hills and dips of the crossings. -/
def mixedCore (ε l : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ε * ((p.1 - (zigzag l p.1 + p.2)) / 2), (p.1 + (zigzag l p.1 + p.2)) / 2,
    crossHeight l ((p.1 - (zigzag l p.1 + p.2)) / 2) ((p.1 + (zigzag l p.1 + p.2)) / 2)]

/-- The point of the strip around the staircase in terms of its grid coordinates. -/
theorem mixedCore_eq (ε l : ℝ) {U W x y : ℝ} (hx : x = (U - (zigzag l U + W)) / 2)
    (hy : y = (U + (zigzag l U + W)) / 2) :
    mixedCore ε l (U, W) = !₂[ε * x, y, crossHeight l x y] := by
  subst hx hy
  rfl

/-- The parametrisation of the strip around the staircase is smooth. -/
theorem contDiff_mixedCore {l : ℝ} (hl : 0 < l) (hl' : l < 1) (ε : ℝ) :
    ContDiff ℝ ∞ (mixedCore ε l) := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => zigzag l p.1 + p.2 :=
    ((contDiff_zigzag hl (by linarith)).comp contDiff_fst).add contDiff_snd
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 - (zigzag l p.1 + p.2)) / 2 :=
    (contDiff_fst.sub hz).div_const 2
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + (zigzag l p.1 + p.2)) / 2 :=
    (contDiff_fst.add hz).div_const 2
  exact contDiff_vec3 (contDiff_const.mul hx) hy (contDiff_crossHeight hl hl' hx hy)

/-- The height function of the crossings is invariant under the translation by `(2, 2)`. -/
theorem crossHeight_add_two (l x y : ℝ) : crossHeight l (x + 2) (y + 2) = crossHeight l x y := by
  unfold crossHeight
  rw [show (x + 2 - 1) / 2 = (x - 1) / 2 + 1 by ring, show (y + 2 - 1) / 2 = (y - 1) / 2 + 1 by ring,
    hillWave_add_one, hillWave_add_one]

/-- Advancing by one period translates the strip around the staircase by `(2 ε, 2, 0)`. -/
theorem mixedCore_add_four (ε l U W : ℝ) :
    mixedCore ε l (U + 4, W) - mixedCore ε l (U, W) = !₂[2 * ε, 2, 0] := by
  have hx : (U - (zigzag l U + W)) / 2 + 2 = (U + 4 - (zigzag l (U + 4) + W)) / 2 := by
    rw [zigzag_add_four]
    ring
  have hy : (U + (zigzag l U + W)) / 2 + 2 = (U + 4 + (zigzag l (U + 4) + W)) / 2 := by
    rw [zigzag_add_four]
    ring
  rw [mixedCore_eq ε l hx hy, crossHeight_add_two, mixedCore_eq ε l rfl rfl]
  ext i
  fin_cases i
  · simp
    ring
  · simp
  · simp

/-- The strip around the staircase is swept out by its parametrisation. -/
theorem bandSet_mixedCore {ε l : ℝ} (hε : ε * ε = 1) (hl : 0 < l) :
    bandSet ![fun p : ℝ × ℝ => mixedCore ε l (4 * p.1, p.2 * (l / 2))] = mixedSet ε l := by
  rw [bandSet_single]
  ext p
  simp only [mem_ofPred_eq, mixedSet]
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    rw [mixedCore_eq ε l rfl rfl]
    have e0 : ∀ a b c : ℝ, (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := fun _ _ _ => rfl
    have e1 : ∀ a b c : ℝ, (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := fun _ _ _ => rfl
    have e2 : ∀ a b c : ℝ, (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := fun _ _ _ => rfl
    rw [e0, e1, e2, ← mul_assoc, hε, one_mul]
    refine ⟨?_, rfl⟩
    rw [show (4 * s + (zigzag l (4 * s) + t * (l / 2))) / 2 -
        (4 * s - (zigzag l (4 * s) + t * (l / 2))) / 2 -
        zigzag l ((4 * s - (zigzag l (4 * s) + t * (l / 2))) / 2 +
          (4 * s + (zigzag l (4 * s) + t * (l / 2))) / 2) = t * (l / 2) by
      rw [show (4 * s - (zigzag l (4 * s) + t * (l / 2))) / 2 +
        (4 * s + (zigzag l (4 * s) + t * (l / 2))) / 2 = 4 * s by ring]
      ring]
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < l / 2)]
    nlinarith [abs_nonneg t]
  · rintro ⟨hs, hh⟩
    obtain ⟨t, ht, htW⟩ := exists_mul_eq_of_abs_le (by linarith : (0 : ℝ) < l / 2) hs
    refine ⟨(ε * p 0 + p 1) / 4, t, ht, ?_⟩
    have h4 : 4 * ((ε * p 0 + p 1) / 4) = ε * p 0 + p 1 := by ring
    show mixedCore ε l (4 * ((ε * p 0 + p 1) / 4), t * (l / 2)) = p
    rw [h4, htW, mixedCore_eq ε l (x := ε * p 0) (y := p 1) (by ring) (by ring), ← mul_assoc, hε,
      one_mul, ← hh, vec3_eq_iff]
    exact ⟨rfl, rfl, rfl⟩

/-- The parametrisation of the strip around the staircase has injective differential. -/
theorem injective_fderiv_mixedCore {ε l : ℝ} (hε : ε * ε = 1) (hl : 0 < l) (hl' : l < 1)
    (x : ℝ × ℝ) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => mixedCore ε l (4 * p.1, p.2 * (l / 2))) x) := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => mixedCore ε l (4 * p.1, p.2 * (l / 2)) :=
    (contDiff_mixedCore hl hl' ε).comp ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_snd.mul contDiff_const))
  refine injective_fderiv_of_triangular (hsm.differentiable (by simp)).differentiableAt
    (ContinuousLinearMap.prod
      (ε • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        EuclideanSpace.proj (1 : Fin 3))
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        ε • EuclideanSpace.proj (0 : Fin 3)))
    (a := 4) (c := l / 2) (g := fun s => zigzag l (4 * s)) (by norm_num) (by linarith) ?_ ?_
  · exact (((contDiff_zigzag hl (by linarith)).comp (contDiff_const.mul contDiff_id)).differentiable
      (by simp)).differentiableAt
  · intro p
    refine Prod.ext ?_ ?_
    · show ε * (ε * ((4 * p.1 - (zigzag l (4 * p.1) + p.2 * (l / 2))) / 2)) +
        (4 * p.1 + (zigzag l (4 * p.1) + p.2 * (l / 2))) / 2 = 4 * p.1
      rw [← mul_assoc, hε]
      ring
    · show (4 * p.1 + (zigzag l (4 * p.1) + p.2 * (l / 2))) / 2 -
        ε * (ε * ((4 * p.1 - (zigzag l (4 * p.1) + p.2 * (l / 2))) / 2)) =
          l / 2 * p.2 + zigzag l (4 * p.1)
      rw [← mul_assoc, hε]
      ring

end Core

section Band

/-- The strip around the staircase, with cross-sections along the diagonal, is a band modulo the
checkerboard lattice. -/
theorem isBandFamilyMod_mixedCore {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {e : ℤ}
    (he : e = 1 ∨ e = -1) :
    IsBandFamilyMod checkerLattice
      ![fun p : ℝ × ℝ => mixedCore e l (4 * p.1, p.2 * (l / 2))] := by
  have hεε : (e : ℝ) * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · fin_cases i
    exact (contDiff_mixedCore hl (by linarith) e).comp
      ((contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.mul contDiff_const))
  · fin_cases i
    show mixedCore e l (4 * (s + 1), t * (l / 2)) - mixedCore e l (4 * s, t * (l / 2)) ∈
      checkerLattice
    rw [show 4 * (s + 1) = 4 * s + 4 by ring, mixedCore_add_four]
    have hv : (!₂[2 * (e : ℝ), 2, 0] : EuclideanSpace ℝ (Fin 3)) =
        !₂[((2 * e : ℤ) : ℝ), ((2 : ℤ) : ℝ), 0] := by
      push_cast
      rfl
    rw [hv, vec_mem_checkerLattice_iff]
    omega
  · fin_cases i
    exact injective_fderiv_mixedCore hεε hl (by linarith) _
  · fin_cases i
    fin_cases j
    refine ⟨rfl, ?_⟩
    have h' : mixedCore e l (4 * s, t * (l / 2)) - mixedCore e l (4 * s', t' * (l / 2)) ∈
        checkerLattice := h
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (4 * s - (zigzag l (4 * s) + t * (l / 2))) / 2 := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (4 * s + (zigzag l (4 * s) + t * (l / 2))) / 2 := ⟨_, rfl⟩
    obtain ⟨x', hx'⟩ : ∃ x' : ℝ, x' = (4 * s' - (zigzag l (4 * s') + t' * (l / 2))) / 2 :=
      ⟨_, rfl⟩
    obtain ⟨y', hy'⟩ : ∃ y' : ℝ, y' = (4 * s' + (zigzag l (4 * s') + t' * (l / 2))) / 2 :=
      ⟨_, rfl⟩
    rw [mixedCore_eq (e : ℝ) l hx hy, mixedCore_eq (e : ℝ) l hx' hy'] at h'
    obtain ⟨h2, m, n, hm, hn, hmn⟩ := h'
    have hm' : (e : ℝ) * x - e * x' = m := by simpa using hm
    have hn' : y - y' = n := by simpa using hn
    have h2' : crossHeight l x y - crossHeight l x' y' = 0 := by simpa using h2
    have hxm : x - x' = ((e * m : ℤ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * hm' - (x - x') * hεε
    have hdvd : 2 ∣ e * m - n := by
      rcases he with rfl | rfl <;> omega
    have hsU : x + y = 4 * s := by
      rw [hx, hy]
      ring
    have hsV : y - x = zigzag l (4 * s) + t * (l / 2) := by
      rw [hx, hy]
      ring
    have hsU' : x' + y' = 4 * s' := by
      rw [hx', hy']
      ring
    have hsV' : y' - x' = zigzag l (4 * s') + t' * (l / 2) := by
      rw [hx', hy']
      ring
    have hl4 : (0 : ℝ) < l / 2 := by linarith
    have hstrip : |y - x - zigzag l (x + y)| ≤ l / 2 := by
      rw [hsU, hsV, add_sub_cancel_left, abs_mul, abs_of_pos hl4]
      nlinarith [abs_nonneg t]
    have hstrip' : |y' - x' - zigzag l (x' + y')| ≤ l / 2 := by
      rw [hsU', hsV', add_sub_cancel_left, abs_mul, abs_of_pos hl4]
      nlinarith [abs_nonneg t']
    obtain ⟨k, hk1, hk2⟩ := zigzag_strip_separated hl hl' hdvd hxm hn' hstrip hstrip'
      (by linarith)
    have hss : 4 * s = 4 * s' + 4 * k := by
      rw [← hsU, ← hsU']
      linarith
    constructor
    · have hV : zigzag l (4 * s) + t * (l / 2) = zigzag l (4 * s') + t' * (l / 2) := by
        rw [← hsV, ← hsV']
        linarith
      rw [hss, zigzag_add_four_mul_int] at hV
      have h3 : t * (l / 2) = t' * (l / 2) := by linarith
      exact mul_right_cancel₀ hl4.ne' h3
    · refine ⟨-k, ?_⟩
      push_cast
      linarith

/-- The self-crossing band of the mixed state: the strip around the staircase with steps of
length `2`, with cross-sections which are perpendicular to the grid lines near the crossings and
run along the diagonal near the corners. -/
def mixedBand (ε l : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  mixedCore ε l (4 * (p.1 + p.2 * (l / 16 * stepTwist (4 * p.1))), p.2 * (l / 2))

/-- The amount by which the cross-sections of the self-crossing band are sheared has period
`1`. -/
theorem mixedShear_add_one (l s : ℝ) :
    l / 16 * stepTwist (4 * (s + 1)) = l / 16 * stepTwist (4 * s) := by
  rw [show 4 * (s + 1) = 4 * s + 4 by ring, stepTwist_add_four]

/-- The amount by which the cross-sections of the self-crossing band are sheared has a small
derivative at small scales. -/
theorem abs_deriv_mixedShear_le {l : ℝ} (hl : 0 < l) {K : ℝ}
    (hK : ∀ U, |deriv stepTwist U| ≤ K) (s : ℝ) :
    |deriv (fun s : ℝ => l / 16 * stepTwist (4 * s)) s| ≤ l * K / 4 := by
  have hθ : HasDerivAt stepTwist (deriv stepTwist (4 * s)) (4 * s) :=
    ((contDiff_stepTwist.differentiable (by simp)) _).hasDerivAt
  have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 s := by
    simpa using (hasDerivAt_id s).const_mul 4
  have hd : HasDerivAt (fun s : ℝ => l / 16 * stepTwist (4 * s))
      (l / 16 * (deriv stepTwist (4 * s) * 4)) s := (hθ.comp s h4).const_mul (l / 16)
  rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < l / 16),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h5 := hK (4 * s)
  nlinarith [abs_nonneg (deriv stepTwist (4 * s))]

/-- The self-crossing band is a band modulo the checkerboard lattice, at the scales which are
small against the derivative of the twist. -/
theorem isBandFamilyMod_mixedBand {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 8) {e : ℤ}
    (he : e = 1 ∨ e = -1) {K : ℝ} (hK : ∀ U, |deriv stepTwist U| ≤ K) (hlK : l * K < 4) :
    IsBandFamilyMod checkerLattice ![mixedBand e l] := by
  have hδ : ContDiff ℝ ∞ fun s : ℝ => l / 16 * stepTwist (4 * s) :=
    contDiff_const.mul (contDiff_stepTwist.comp (contDiff_const.mul contDiff_id))
  have key := (isBandFamilyMod_mixedCore hl hl' he).comp_shear hδ (mixedShear_add_one l)
    (K := l * K / 4) (by linarith) (abs_deriv_mixedShear_le hl hK)
  have hfun : mixedBand e l = fun p : ℝ × ℝ =>
      (fun p : ℝ × ℝ => mixedCore e l (4 * p.1, p.2 * (l / 2)))
        (p.1 + p.2 * (fun s : ℝ => l / 16 * stepTwist (4 * s)) p.1, p.2) := rfl
  rw [hfun]
  exact key

/-- The self-crossing band sweeps out the strip around the staircase. -/
theorem bandSet_mixedBand {ε l : ℝ} (hε : ε * ε = 1) (hl : 0 < l) {K : ℝ}
    (hK : ∀ U, |deriv stepTwist U| ≤ K) (hlK : l * K < 4) :
    bandSet ![mixedBand ε l] = mixedSet ε l := by
  have hδ : Differentiable ℝ fun s : ℝ => l / 16 * stepTwist (4 * s) :=
    (contDiff_const.mul (contDiff_stepTwist.comp (contDiff_const.mul contDiff_id))).differentiable
      (by simp)
  have key := bandSet_comp_shear (fun p : ℝ × ℝ => mixedCore ε l (4 * p.1, p.2 * (l / 2))) hδ
    (K := l * K / 4) (by linarith) (abs_deriv_mixedShear_le hl hK)
  have hfun : mixedBand ε l = fun p : ℝ × ℝ =>
      (fun p : ℝ × ℝ => mixedCore ε l (4 * p.1, p.2 * (l / 2)))
        (p.1 + p.2 * (fun s : ℝ => l / 16 * stepTwist (4 * s)) p.1, p.2) := rfl
  rw [hfun, key, bandSet_mixedCore hε hl]

end Band

section Strands

/-- Near the midpoint of a descending step the self-crossing band is the upper strand of the
crossing at the grid point `(ε, 0)`, run through lengthwise. -/
theorem mixedBand_over {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 24) {e : ℤ} (he : e = 1 ∨ e = -1)
    {τ s : ℝ} (hτ : τ ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    mixedBand e l (1 / 4 + e * l / 4 * τ, 1 * s) =
      !₂[(e : ℝ) + l * τ, l * (s / 4), l * hill τ] := by
  have hεε : (e : ℝ) * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  have hl2 : l ≤ 1 / 2 := by linarith
  have hlτ : |l * τ| ≤ 1 / 8 := by
    rw [abs_le]
    constructor <;> nlinarith [hτ.1, hτ.2]
  have heτ : |(e : ℝ) * l * τ| ≤ 1 / 8 := by
    rcases he with rfl | rfl
    · simpa using hlτ
    · push_cast
      rw [show (-1 : ℝ) * l * τ = -(l * τ) by ring, abs_neg]
      exact hlτ
  have heτ' := abs_le.1 heτ
  have hls2 : -(l / 4) ≤ s * l / 4 ∧ s * l / 4 ≤ l / 4 := by
    constructor <;> nlinarith [hs.1, hs.2]
  have hls : |s * l / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hθ : stepTwist (4 * (1 / 4 + e * l / 4 * τ)) = 1 := by
    refine stepTwist_near_one ?_
    rw [show 4 * (1 / 4 + (e : ℝ) * l / 4 * τ) - 1 = e * l * τ by ring]
    exact heτ
  have hU : 4 * (1 / 4 + (e : ℝ) * l / 4 * τ +
      1 * s * (l / 16 * stepTwist (4 * (1 / 4 + e * l / 4 * τ)))) =
      1 + e * l * τ + s * l / 4 := by
    rw [hθ]
    ring
  have hz : zigzag l (1 + e * l * τ + s * l / 4) = -(1 + e * l * τ + s * l / 4) :=
    zigzag_of_le_two hl hl2 (by linarith) (by linarith)
  have hx : 1 + (e : ℝ) * l * τ = (1 + e * l * τ + s * l / 4 -
      (zigzag l (1 + e * l * τ + s * l / 4) + 1 * s * (l / 2))) / 2 := by
    rw [hz]
    ring
  have hy : s * l / 4 = (1 + e * l * τ + s * l / 4 +
      (zigzag l (1 + e * l * τ + s * l / 4) + 1 * s * (l / 2))) / 2 := by
    rw [hz]
    ring
  have hc := crossHeight_odd_even hl hl2 0 0 (X := e * l * τ) (Y := s * l / 4)
    (heτ.trans (by norm_num)) hls
  simp only [Int.cast_zero, mul_zero, zero_add] at hc
  have hh : hill ((e : ℝ) * l * τ / l) = hill τ := by
    rcases he with rfl | rfl
    · congr 1
      push_cast
      field_simp
    · push_cast
      rw [show (-1 : ℝ) * l * τ / l = -τ by field_simp, hill_neg]
  show mixedCore e l (4 * (1 / 4 + (e : ℝ) * l / 4 * τ +
      1 * s * (l / 16 * stepTwist (4 * (1 / 4 + e * l / 4 * τ)))), 1 * s * (l / 2)) = _
  rw [hU, mixedCore_eq (e : ℝ) l hx hy, hc, hh,
    show (e : ℝ) * (1 + e * l * τ) = e + l * τ by linear_combination (l * τ) * hεε,
    show s * l / 4 = l * (s / 4) by ring]

/-- Near the midpoint of an ascending step the self-crossing band is the lower strand of the
crossing at the grid point `(2 ε, 1)`, run through lengthwise. -/
theorem mixedBand_under {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 24) {e : ℤ} (he : e = 1 ∨ e = -1)
    {τ s : ℝ} (hτ : τ ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    mixedBand e l (3 / 4 + l / 4 * τ, -(e : ℝ) * s) =
      !₂[2 * (e : ℝ) + l * (s / 4), 1 + l * τ, -(l * hill τ)] := by
  have hεε : (e : ℝ) * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  have hl2 : l ≤ 1 / 2 := by linarith
  have hlτ : |l * τ| ≤ 1 / 8 := by
    rw [abs_le]
    constructor <;> nlinarith [hτ.1, hτ.2]
  have hlτ' := abs_le.1 hlτ
  have hes : -(l / 4) ≤ (e : ℝ) * s * l / 4 ∧ (e : ℝ) * s * l / 4 ≤ l / 4 := by
    rcases he with rfl | rfl
    · push_cast
      constructor <;> nlinarith [hs.1, hs.2]
    · push_cast
      constructor <;> nlinarith [hs.1, hs.2]
  have hX : |(e : ℝ) * s * l / 4| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hθ : stepTwist (4 * (3 / 4 + l / 4 * τ)) = -1 := by
    refine stepTwist_near_three ?_
    rw [show 4 * (3 / 4 + l / 4 * τ) - 3 = l * τ by ring]
    exact hlτ
  have hU : 4 * (3 / 4 + l / 4 * τ +
      -(e : ℝ) * s * (l / 16 * stepTwist (4 * (3 / 4 + l / 4 * τ)))) =
      3 + l * τ + e * s * l / 4 := by
    rw [hθ]
    ring
  have hz : zigzag l (3 + l * τ + e * s * l / 4) = 3 + l * τ + e * s * l / 4 - 4 :=
    zigzag_of_two_le hl hl2 (by linarith) (by linarith)
  have hx : 2 + (e : ℝ) * s * l / 4 = (3 + l * τ + e * s * l / 4 -
      (zigzag l (3 + l * τ + e * s * l / 4) + -(e : ℝ) * s * (l / 2))) / 2 := by
    rw [hz]
    ring
  have hy : 1 + l * τ = (3 + l * τ + e * s * l / 4 +
      (zigzag l (3 + l * τ + e * s * l / 4) + -(e : ℝ) * s * (l / 2))) / 2 := by
    rw [hz]
    ring
  have hc := crossHeight_even_odd hl hl2 1 0 (X := e * s * l / 4) (Y := l * τ) hX
    (hlτ.trans (by norm_num))
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, zero_add] at hc
  have hh : hill (l * τ / l) = hill τ := by
    congr 1
    field_simp
  show mixedCore e l (4 * (3 / 4 + l / 4 * τ +
      -(e : ℝ) * s * (l / 16 * stepTwist (4 * (3 / 4 + l / 4 * τ)))), -(e : ℝ) * s * (l / 2)) = _
  rw [hU, mixedCore_eq (e : ℝ) l hx hy, hc, hh,
    show (e : ℝ) * (2 + e * s * l / 4) = 2 * e + l * (s / 4) by
      linear_combination (s * l / 4) * hεε]

end Strands

/-- **The band of a mixed state.**  At every small enough scale `l`, the grid link of a state
which carries crossings at the grid points with odd coordinate sum and the same smoothing at all
the grid points with even coordinate sum is swept out, modulo the checkerboard lattice, by a
single band, of which the two strips of the crossing at the grid point `(1, 0)` are lengthwise
pieces up to translation by elements of the lattice. -/
theorem exists_mixedBand :
    ∃ l₀ : ℝ, 0 < l₀ ∧ l₀ ≤ 1 / 24 ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ σ : ℤ × ℤ → Tile,
      (∀ a b : ℤ, Odd (a + b) → σ (a, b) = Tile.cross) →
      ((∀ a b : ℤ, Even (a + b) → σ (a, b) = Tile.zero) ∨
        (∀ a b : ℤ, Even (a + b) → σ (a, b) = Tile.infty)) →
      ∃ b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsBandFamilyMod checkerLattice ![b] ∧
        saturation checkerLattice (bandSet ![b]) = gridSet l σ ∧
        (∃ (i : Fin 1) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
          ∀ s ∈ Icc (-1 : ℝ) 1, ![b] i (t₀ + v * t, e * s) -
            (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • overStrip (t, s)) ∈ checkerLattice) ∧
        (∃ (i : Fin 1) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
          ∀ s ∈ Icc (-1 : ℝ) 1, ![b] i (t₀ + v * t, e * s) -
            (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • underStrip (t, s)) ∈ checkerLattice) := by
  obtain ⟨K, hK1, hK⟩ := exists_abs_deriv_stepTwist_le
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (24 * K), by positivity, ?_, fun l hl hl' σ hodd hev => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlK' : l * K ≤ 1 / 24 := by
    calc l * K ≤ 1 / (24 * K) * K := mul_le_mul_of_nonneg_right hl' hK0.le
      _ = 1 / 24 := by field_simp
  have hl24 : l ≤ 1 / 24 := by nlinarith
  obtain ⟨e, he, hev'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ a b : ℤ, Even (a + b) →
      (e = 1 ∧ σ (a, b) = Tile.zero) ∨ (e = -1 ∧ σ (a, b) = Tile.infty) := by
    rcases hev with h | h
    · exact ⟨1, Or.inl rfl, fun a b hab => Or.inl ⟨rfl, h a b hab⟩⟩
    · exact ⟨-1, Or.inr rfl, fun a b hab => Or.inr ⟨rfl, h a b hab⟩⟩
  have hεε : (e : ℝ) * e = 1 := by
    rcases he with rfl | rfl <;> norm_num
  have he0 : (e : ℝ) ≠ 0 := by
    rcases he with rfl | rfl <;> norm_num
  refine ⟨mixedBand e l, isBandFamilyMod_mixedBand hl (by linarith) he hK (by linarith), ?_, ?_,
    ?_⟩
  · rw [bandSet_mixedBand hεε hl hK (by linarith)]
    exact saturation_mixedSet hl (by linarith) he hodd hev'
  · refine ⟨0, 1 / 4, e * l / 4, 1, div_ne_zero (mul_ne_zero he0 hl.ne') (by norm_num), by simp,
      fun t ht s hs => ?_⟩
    show mixedBand e l (1 / 4 + e * l / 4 * t, 1 * s) -
      (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • overStrip (t, s)) ∈ checkerLattice
    rw [mixedBand_over hl hl24 he ht hs]
    have hv : (!₂[(e : ℝ) + l * t, l * (s / 4), l * hill t] : EuclideanSpace ℝ (Fin 3)) -
        (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • overStrip (t, s)) =
        !₂[((e - 1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [overStrip]
    rw [hv, vec_mem_checkerLattice_iff]
    rcases he with rfl | rfl <;> norm_num
  · refine ⟨0, 3 / 4, l / 4, -(e : ℝ), div_ne_zero hl.ne' (by norm_num), ?_,
      fun t ht s hs => ?_⟩
    · rcases he with rfl | rfl <;> simp
    show mixedBand e l (3 / 4 + l / 4 * t, -(e : ℝ) * s) -
      (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • underStrip (t, s)) ∈ checkerLattice
    rw [mixedBand_under hl hl24 he ht hs]
    have hv : (!₂[2 * (e : ℝ) + l * (s / 4), 1 + l * t, -(l * hill t)] :
        EuclideanSpace ℝ (Fin 3)) -
        (!₂[((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), 0] + l • underStrip (t, s)) =
        !₂[((2 * e - 1 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [underStrip]
    rw [hv, vec_mem_checkerLattice_iff]
    rcases he with rfl | rfl <;> norm_num

end Skein
