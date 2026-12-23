import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.Analysis.PlanePartials
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The cells of a band along the square grid

A band that follows the edges of the square grid of the plane is made of unit cells, one in the
unit square about each grid point on its way.  A cell is a map of the parameter plane, with
variables `τ` along the band and `s` across it, into the plane; the band has half-width `l / 4`
for a scale `l`.  In the coordinates of the unit square about the origin the band enters through
the middle of the left side, heading east, as the straight band `(τ, l s / 4)`.  There are three
cells:

* the straight cell, which leaves through the right side;
* the left-turn cell, which leaves through the upper side, heading north.  It sweeps out the band
  `|(y - x) - corner l (x + y)| ≤ l / 2` of the standard `0`-smoothing at scale `l`; its
  cross-sections lie along the second diagonal coordinate at the corner and are sheared so as to
  be perpendicular to the band where it is straight;
* the right-turn cell, the mirror image of the left-turn cell.

## Main definitions and statements

* `Skein.Curl.Turn`, `Skein.Curl.cellMap l k`, `Skein.Curl.cellSet l k`: the three cells and the
  bands they sweep out.
* `Skein.Curl.cellMap_entry`, `Skein.Curl.cellMap_exit`: a cell is straight near its two doors.
* `Skein.Curl.cellMap_injective`, `Skein.Curl.mem_cellSet_iff`: a cell is injective on the band
  `|s| ≤ 1`, with image `cellSet l k`.
* `Skein.Curl.det_fderiv_cellMap_pos`: its Jacobian determinant is positive on the band.
* `Skein.Curl.cellHeading l k`, `Skein.Curl.fderiv_cellMap_core`: the heading angle of the core.

The turning cells are studied through the first diagonal coordinate `Skein.Curl.diag l` of the
left-turn cell, which is strictly increasing along the band (`Skein.Curl.strictMono_diag`), and
through the reflection `Skein.Curl.mirror` of the plane in the first axis, which exchanges the
two turning cells (`Skein.Curl.cellMap_right`).
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.Curl

/-- The first coordinate of the unit vector of the plane which makes `n` quarter turns with the
first axis. -/
def dirX (n : ℤ) : ℝ :=
  if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

/-- The second coordinate of the unit vector of the plane which makes `n` quarter turns with the
first axis. -/
def dirY (n : ℤ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The rotation of the plane by `n` quarter turns. -/
def quarter (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (dirX n * p.1 - dirY n * p.2, dirY n * p.1 + dirX n * p.2)

/-- The three ways in which a band along the grid passes through a unit cell. -/
inductive Turn
  | straight
  | left
  | right
  deriving DecidableEq

/-- The number of quarter turns to the left made in a cell. -/
def Turn.num : Turn → ℤ
  | Turn.straight => 0
  | Turn.left => 1
  | Turn.right => -1

/-- The coefficient of the shear of the cross-sections in a turning cell, in the variable
`τ / l`: it is `1` for `τ / l ≤ -4` and `-1` for `4 ≤ τ / l`. -/
def shear (t : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition ((t + 4) / 8)

/-- The left-turn cell at scale `l`: the point of the diagonal coordinates `P = x + y`,
`Q = y - x` given by `P = τ + shear (τ / l) * (l s / 4)` and `Q = corner l P + l s / 2`. -/
def leftCell (l : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 + shear (q.1 / l) * (l * q.2 / 4) -
      corner l (q.1 + shear (q.1 / l) * (l * q.2 / 4))) / 2 - l * q.2 / 4,
    (q.1 + shear (q.1 / l) * (l * q.2 / 4) +
      corner l (q.1 + shear (q.1 / l) * (l * q.2 / 4))) / 2 + l * q.2 / 4)

/-- The cells at scale `l`: the straight cell `(τ, l s / 4)`, the left-turn cell, and the
right-turn cell, which is the mirror image of the left-turn cell in the first axis, with its
cross-sections reversed. -/
def cellMap (l : ℝ) : Turn → ℝ × ℝ → ℝ × ℝ
  | Turn.straight, q => (q.1, l * q.2 / 4)
  | Turn.left, q => leftCell l q
  | Turn.right, q => ((leftCell l (q.1, -q.2)).1, -(leftCell l (q.1, -q.2)).2)

/-- The bands swept out by the cells at scale `l`: the straight band of half-width `l / 4`
around the first axis, the band around the rounded corner from the negative first axis to the
positive second axis, and its mirror image in the first axis. -/
def cellSet (l : ℝ) : Turn → Set (ℝ × ℝ)
  | Turn.straight => {p | |p.2| ≤ l / 4}
  | Turn.left => {p | |(p.2 - p.1) - corner l (p.1 + p.2)| ≤ l / 2}
  | Turn.right => {p | |(p.1 + p.2) + corner l (p.2 - p.1)| ≤ l / 2}

/-- The heading angle of the core of a cell: `0` in the straight cell, and in the left-turn cell
the angle `π / 4 + arctan (corner l)' τ`, which grows from `0` to `π / 2`. -/
def cellHeading (l : ℝ) : Turn → ℝ → ℝ
  | Turn.straight, _ => 0
  | Turn.left, τ => Real.pi / 4 + Real.arctan (deriv (corner l) τ)
  | Turn.right, τ => -(Real.pi / 4 + Real.arctan (deriv (corner l) τ))

/-! ### Quarter turns -/

/-- The unit vector of `n` quarter turns is one of the four unit vectors of the axes. -/
theorem dir_cases (n : ℤ) : (dirX n = 1 ∧ dirY n = 0) ∨ (dirX n = 0 ∧ dirY n = 1) ∨
    (dirX n = -1 ∧ dirY n = 0) ∨ (dirX n = 0 ∧ dirY n = -1) := by
  have h0 := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
  unfold dirX dirY
  interval_cases n % 4 <;> simp

/-- The angle of `n` quarter turns, up to full turns. -/
theorem quarter_angle (n : ℤ) : (n : ℝ) * (Real.pi / 2) =
    ((n % 4 : ℤ) : ℝ) * (Real.pi / 2) + ((n / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
  have hn : (n : ℝ) = ((n % 4 : ℤ) : ℝ) + 4 * ((n / 4 : ℤ) : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv n 4).symm
  calc (n : ℝ) * (Real.pi / 2)
      = (((n % 4 : ℤ) : ℝ) + 4 * ((n / 4 : ℤ) : ℝ)) * (Real.pi / 2) := by rw [← hn]
    _ = _ := by ring

/-- The unit vector of `n` quarter turns in terms of the cosine and the sine. -/
theorem dirX_eq_cos (n : ℤ) : dirX n = Real.cos (n * (Real.pi / 2)) := by
  have h0 := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
  rw [quarter_angle, Real.cos_add_int_mul_two_pi]
  unfold dirX
  interval_cases n % 4
  · simp
  · simp
  · rw [show ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.cos_pi]
    simp
  · rw [show ((3 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_two]
    simp

/-- The unit vector of `n` quarter turns in terms of the cosine and the sine. -/
theorem dirY_eq_sin (n : ℤ) : dirY n = Real.sin (n * (Real.pi / 2)) := by
  have h0 := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
  rw [quarter_angle, Real.sin_add_int_mul_two_pi]
  unfold dirY
  interval_cases n % 4
  · simp
  · simp
  · rw [show ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.sin_pi]
    simp
  · rw [show ((3 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    simp

/-- Rotating by `m + n` quarter turns is rotating by `n` and then by `m` quarter turns. -/
theorem quarter_add (m n : ℤ) (p : ℝ × ℝ) : quarter (m + n) p = quarter m (quarter n p) := by
  have hx : dirX (m + n) = dirX m * dirX n - dirY m * dirY n := by
    rw [dirX_eq_cos, dirX_eq_cos, dirX_eq_cos, dirY_eq_sin, dirY_eq_sin, ← Real.cos_add]
    push_cast
    congr 1
    ring
  have hy : dirY (m + n) = dirY m * dirX n + dirX m * dirY n := by
    rw [dirX_eq_cos, dirX_eq_cos, dirY_eq_sin, dirY_eq_sin, dirY_eq_sin, ← Real.sin_add]
    push_cast
    congr 1
    ring
  unfold quarter
  rw [hx, hy]
  exact Prod.ext (by ring) (by ring)

/-! ### The shear -/

/-- The shear coefficient is smooth. -/
theorem contDiff_shear : ContDiff ℝ ∞ shear :=
  contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 8)))

/-- The shear coefficient is `1` before the corner. -/
theorem shear_of_le {t : ℝ} (h : t ≤ -4) : shear t = 1 := by
  rw [shear, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The shear coefficient is `-1` after the corner. -/
theorem shear_of_ge {t : ℝ} (h : 4 ≤ t) : shear t = -1 := by
  rw [shear, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The shear coefficient lies between `-1` and `1`. -/
theorem abs_shear_le (t : ℝ) : |shear t| ≤ 1 := by
  rw [abs_le, shear]
  constructor <;>
    linarith [Real.smoothTransition.nonneg ((t + 4) / 8),
      Real.smoothTransition.le_one ((t + 4) / 8)]

/-- The derivative of the shear coefficient. -/
theorem hasDerivAt_shear (t : ℝ) :
    HasDerivAt shear (-(deriv Real.smoothTransition ((t + 4) / 8) / 4)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t + 4) / 8) (1 / 8) t :=
    ((hasDerivAt_id t).add_const 4).div_const 8
  have h2 : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t + 4) / 8))
      (deriv Real.smoothTransition ((t + 4) / 8) * (1 / 8)) t :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun t : ℝ => (t + 4) / 8) t
      (Real.hasDerivAt_smoothTransition _) h1
  have h3 : HasDerivAt shear (-(2 * (deriv Real.smoothTransition ((t + 4) / 8) * (1 / 8)))) t :=
    (h2.const_mul 2).const_sub 1
  refine h3.congr_deriv ?_
  ring

/-- The shear coefficient does not increase. -/
theorem deriv_shear_nonpos (t : ℝ) : deriv shear t ≤ 0 := by
  rw [(hasDerivAt_shear t).deriv]
  linarith [Real.deriv_smoothTransition_nonneg ((t + 4) / 8)]

/-- The shear coefficient decreases at speed at most `15/4`. -/
theorem neg_le_deriv_shear (t : ℝ) : -(15 / 4) ≤ deriv shear t := by
  rw [(hasDerivAt_shear t).deriv]
  linarith [Real.deriv_smoothTransition_le ((t + 4) / 8)]

/-! ### The first diagonal coordinate of a turning cell -/

/-- The first diagonal coordinate `x + y` of the point of the left-turn cell at scale `l` with
the parameters `(τ, s)`: the number `τ + shear (τ / l) * (l s / 4)`. -/
def diag (l : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 + shear (q.1 / l) * (l * q.2 / 4)

/-- The left-turn cell in terms of its first diagonal coordinate. -/
theorem leftCell_eq (l : ℝ) (q : ℝ × ℝ) :
    leftCell l q = ((diag l q - corner l (diag l q)) / 2 - l * q.2 / 4,
      (diag l q + corner l (diag l q)) / 2 + l * q.2 / 4) :=
  rfl

/-- The first diagonal coordinate is smooth. -/
theorem contDiff_diag (l : ℝ) : ContDiff ℝ ∞ (diag l) :=
  contDiff_fst.add ((contDiff_shear.comp (contDiff_fst.div_const l)).mul
    ((contDiff_const.mul contDiff_snd).div_const 4))

/-- The first diagonal coordinate differs from the parameter along the band by at most
`l / 4`. -/
theorem abs_diag_sub_le {l : ℝ} (hl : 0 < l) (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |diag l (τ, s) - τ| ≤ l / 4 := by
  have h1 : diag l (τ, s) - τ = shear (τ / l) * (l * s / 4) := by
    simp [diag]
  rw [h1, abs_mul]
  have h2 : |l * s / 4| ≤ l / 4 := by
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  calc |shear (τ / l)| * |l * s / 4| ≤ 1 * (l / 4) :=
        mul_le_mul (abs_shear_le _) h2 (abs_nonneg _) zero_le_one
    _ = l / 4 := one_mul _

/-- The derivative of the first diagonal coordinate along the band. -/
theorem hasDerivAt_diag_fst {l : ℝ} (hl : l ≠ 0) (τ s : ℝ) :
    HasDerivAt (fun t => diag l (t, s)) (1 + deriv shear (τ / l) * s / 4) τ := by
  have h1 : HasDerivAt (fun t : ℝ => t / l) (1 / l) τ := (hasDerivAt_id τ).div_const l
  have h0 : HasDerivAt shear (deriv shear (τ / l)) (τ / l) :=
    (contDiff_shear.differentiable (by simp) (τ / l)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => shear (t / l)) (deriv shear (τ / l) * (1 / l)) τ :=
    HasDerivAt.comp (h₂ := shear) (h := fun t : ℝ => t / l) τ h0 h1
  have h3 : HasDerivAt (fun t : ℝ => t + shear (t / l) * (l * s / 4))
      (1 + deriv shear (τ / l) * (1 / l) * (l * s / 4)) τ :=
    (hasDerivAt_id' τ).add (h2.mul_const (l * s / 4))
  refine h3.congr_deriv ?_
  field_simp

/-- The derivative of the first diagonal coordinate across the band. -/
theorem hasDerivAt_diag_snd (l τ s : ℝ) :
    HasDerivAt (fun t => diag l (τ, t)) (shear (τ / l) * (l / 4)) s := by
  have h1 : HasDerivAt (fun t : ℝ => l * t / 4) (l / 4) s := by
    have := ((hasDerivAt_id s).const_mul l).div_const 4
    simpa using this
  exact (h1.const_mul (shear (τ / l))).const_add τ

/-- On the band the first diagonal coordinate increases along the band. -/
theorem deriv_diag_pos {s : ℝ} (hs : |s| ≤ 1) {d : ℝ} (hd : -(15 / 4) ≤ d) (hd' : d ≤ 0) :
    0 < 1 + d * s / 4 := by
  rw [abs_le] at hs
  nlinarith [hs.1, hs.2]

/-- On the band the first diagonal coordinate is strictly increasing along the band. -/
theorem strictMono_diag {l : ℝ} (hl : 0 < l) {s : ℝ} (hs : |s| ≤ 1) :
    StrictMono fun t => diag l (t, s) := by
  refine strictMono_of_deriv_pos fun τ => ?_
  rw [(hasDerivAt_diag_fst hl.ne' τ s).deriv]
  exact deriv_diag_pos hs (neg_le_deriv_shear _) (deriv_shear_nonpos _)

/-- The first diagonal coordinate before the corner. -/
theorem diag_of_le {l : ℝ} (hl : 0 < l) {q : ℝ × ℝ} (h : q.1 ≤ -(4 * l)) :
    diag l q = q.1 + l * q.2 / 4 := by
  rw [diag, shear_of_le, one_mul]
  rw [div_le_iff₀ hl]
  linarith

/-- The first diagonal coordinate after the corner. -/
theorem diag_of_ge {l : ℝ} (hl : 0 < l) {q : ℝ × ℝ} (h : 4 * l ≤ q.1) :
    diag l q = q.1 - l * q.2 / 4 := by
  rw [diag, shear_of_ge]
  · ring
  · rw [le_div_iff₀ hl]
    linarith

/-! ### The left-turn cell -/

/-- The sum of the coordinates of a point of the left-turn cell is its first diagonal
coordinate. -/
theorem leftCell_fst_add_snd (l : ℝ) (q : ℝ × ℝ) :
    (leftCell l q).1 + (leftCell l q).2 = diag l q := by
  rw [leftCell_eq]
  ring

/-- The difference of the coordinates of a point of the left-turn cell. -/
theorem leftCell_snd_sub_fst (l : ℝ) (q : ℝ × ℝ) :
    (leftCell l q).2 - (leftCell l q).1 = corner l (diag l q) + l * q.2 / 2 := by
  rw [leftCell_eq]
  ring

/-- The left-turn cell is smooth. -/
theorem contDiff_leftCell (l : ℝ) : ContDiff ℝ ∞ (leftCell l) := by
  have hd := contDiff_diag l
  have hc : ContDiff ℝ ∞ fun q => corner l (diag l q) := (contDiff_corner l).comp hd
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => l * q.2 / 4 :=
    (contDiff_const.mul contDiff_snd).div_const 4
  exact (((hd.sub hc).div_const 2).sub hs).prodMk (((hd.add hc).div_const 2).add hs)

/-- Before the corner the left-turn cell is the straight band along the first axis. -/
theorem leftCell_entry {l : ℝ} (hl : 0 < l) {q : ℝ × ℝ} (h1 : q.1 ≤ -(4 * l))
    (h2 : |q.2| ≤ 3) : leftCell l q = (q.1, l * q.2 / 4) := by
  have hd := diag_of_le hl h1
  rw [abs_le] at h2
  have hneg : diag l q ≤ -(3 / 2 * l) := by
    rw [hd]
    nlinarith [h2.1, h2.2]
  have hc : corner l (diag l q) = -diag l q := by
    rw [corner_eq_abs hl (by rw [abs_of_nonpos (by linarith)]; linarith),
      abs_of_nonpos (by linarith)]
  rw [leftCell_eq, hc, hd]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- After the corner the left-turn cell is the straight band along the second axis. -/
theorem leftCell_exit {l : ℝ} (hl : 0 < l) {q : ℝ × ℝ} (h1 : 4 * l ≤ q.1)
    (h2 : |q.2| ≤ 3) : leftCell l q = (-(l * q.2 / 4), q.1) := by
  have hd := diag_of_ge hl h1
  rw [abs_le] at h2
  have hpos : 3 / 2 * l ≤ diag l q := by
    rw [hd]
    nlinarith [h2.1, h2.2]
  have hc : corner l (diag l q) = diag l q := by
    rw [corner_eq_abs hl (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
  rw [leftCell_eq, hc, hd]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- The left-turn cell is injective on the band `|s| ≤ 1`. -/
theorem leftCell_injective {l : ℝ} (hl : 0 < l) {τ s τ' s' : ℝ} (hs : |s| ≤ 1)
    (h : leftCell l (τ, s) = leftCell l (τ', s')) : τ = τ' ∧ s = s' := by
  have hP : diag l (τ, s) = diag l (τ', s') := by
    rw [← leftCell_fst_add_snd, ← leftCell_fst_add_snd, h]
  have hQ := leftCell_snd_sub_fst l (τ, s)
  rw [h, leftCell_snd_sub_fst, hP] at hQ
  have hss : s = s' := by
    have h1 : l * s' / 2 = l * s / 2 := add_left_cancel hQ
    have h2 : l * (s - s') = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h0 | h0
    · exact absurd h0 hl.ne'
    · linarith
  subst hss
  exact ⟨(strictMono_diag hl hs).injective hP, rfl⟩

/-- The left-turn cell maps the band `|s| ≤ 1` into the band around the rounded corner. -/
theorem leftCell_mem {l : ℝ} (hl : 0 < l) (τ : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    |((leftCell l (τ, s)).2 - (leftCell l (τ, s)).1) -
      corner l ((leftCell l (τ, s)).1 + (leftCell l (τ, s)).2)| ≤ l / 2 := by
  rw [leftCell_fst_add_snd, leftCell_snd_sub_fst, add_sub_cancel_left, abs_div, abs_mul,
    abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have : l * |s| ≤ l * 1 := mul_le_mul_of_nonneg_left hs hl.le
  linarith

/-- Every point of the band around the rounded corner is a point of the left-turn cell. -/
theorem exists_leftCell_eq {l : ℝ} (hl : 0 < l) {p : ℝ × ℝ}
    (hp : |(p.2 - p.1) - corner l (p.1 + p.2)| ≤ l / 2) :
    ∃ τ s : ℝ, |s| ≤ 1 ∧ leftCell l (τ, s) = p := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p.1 + p.2 := ⟨_, rfl⟩
  rw [← hP] at hp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * ((p.2 - p.1) - corner l P) / l := ⟨_, rfl⟩
  have hs1 : |s| ≤ 1 := by
    rw [hs, abs_div, abs_mul, abs_two, abs_of_pos hl, div_le_one hl]
    linarith
  have hls : l * s / 4 = ((p.2 - p.1) - corner l P) / 2 := by
    rw [hs]
    field_simp
    ring
  have hcont : ContinuousOn (fun t => diag l (t, s)) (Icc (P - l / 4) (P + l / 4)) :=
    ((contDiff_diag l).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have h1 := abs_le.1 (abs_diag_sub_le hl (P - l / 4) hs1)
  have h2 := abs_le.1 (abs_diag_sub_le hl (P + l / 4) hs1)
  have hmem : P ∈ Icc (diag l (P - l / 4, s)) (diag l (P + l / 4, s)) :=
    ⟨by linarith [h1.2], by linarith [h2.1]⟩
  obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc (by linarith) hcont hmem
  have hτ' : diag l (τ, s) = P := hτ
  refine ⟨τ, s, hs1, ?_⟩
  rw [leftCell_eq, hτ']
  refine Prod.ext ?_ ?_
  · show (P - corner l P) / 2 - l * s / 4 = p.1
    rw [hls, hP]
    ring
  · show (P + corner l P) / 2 + l * s / 4 = p.2
    rw [hls, hP]
    ring

/-- Between its doors the left-turn cell stays inside the open unit square about the origin. -/
theorem leftCell_mem_square {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 16) {τ s : ℝ}
    (hτ : |τ| < 1 / 2) (hs : |s| ≤ 1) :
    |(leftCell l (τ, s)).1| < 1 / 2 ∧ |(leftCell l (τ, s)).2| < 1 / 2 := by
  have hs' : |s| ≤ 3 := hs.trans (by norm_num)
  have hls : |l * s / 4| ≤ l / 4 := by
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  rcases le_or_gt τ (-(4 * l)) with h1 | h1
  · rw [leftCell_entry hl (q := (τ, s)) h1 hs']
    exact ⟨hτ, lt_of_le_of_lt hls (by linarith)⟩
  rcases le_or_gt (4 * l) τ with h2 | h2
  · rw [leftCell_exit hl (q := (τ, s)) h2 hs']
    exact ⟨by rw [abs_neg]; exact lt_of_le_of_lt hls (by linarith), hτ⟩
  have hd := abs_le.1 (abs_diag_sub_le hl τ hs)
  have hc1 := abs_le.1 (abs_le_corner hl (diag l (τ, s)))
  have hc2 := corner_le hl (diag l (τ, s))
  have habs : |diag l (τ, s)| ≤ 17 / 4 * l := abs_le.2 ⟨by linarith, by linarith⟩
  have hls' := abs_le.1 hls
  rw [leftCell_eq]
  constructor
  · rw [abs_lt]
    constructor <;> dsimp only <;> linarith
  · rw [abs_lt]
    constructor <;> dsimp only <;> linarith

/-- The derivative of the left-turn cell along the band. -/
theorem hasDerivAt_leftCell_fst {l : ℝ} (hl : l ≠ 0) (τ s : ℝ) :
    HasDerivAt (fun t => leftCell l (t, s))
      ((1 - deriv (corner l) (diag l (τ, s))) / 2 * (1 + deriv shear (τ / l) * s / 4),
        (1 + deriv (corner l) (diag l (τ, s))) / 2 * (1 + deriv shear (τ / l) * s / 4)) τ := by
  have hd := hasDerivAt_diag_fst hl τ s
  have hc0 : HasDerivAt (corner l) (deriv (corner l) (diag l (τ, s))) (diag l (τ, s)) :=
    ((contDiff_corner l).differentiable (by simp) _).hasDerivAt
  have hc : HasDerivAt (fun t => corner l (diag l (t, s)))
      (deriv (corner l) (diag l (τ, s)) * (1 + deriv shear (τ / l) * s / 4)) τ :=
    HasDerivAt.comp (h₂ := corner l) (h := fun t => diag l (t, s)) τ hc0 hd
  have hx : HasDerivAt (fun t => (diag l (t, s) - corner l (diag l (t, s))) / 2 - l * s / 4)
      ((1 + deriv shear (τ / l) * s / 4 -
        deriv (corner l) (diag l (τ, s)) * (1 + deriv shear (τ / l) * s / 4)) / 2) τ :=
    ((hd.sub hc).div_const 2).sub_const _
  have hy : HasDerivAt (fun t => (diag l (t, s) + corner l (diag l (t, s))) / 2 + l * s / 4)
      ((1 + deriv shear (τ / l) * s / 4 +
        deriv (corner l) (diag l (τ, s)) * (1 + deriv shear (τ / l) * s / 4)) / 2) τ :=
    ((hd.add hc).div_const 2).add_const _
  refine (hx.prodMk hy).congr_deriv ?_
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- The derivative of the left-turn cell across the band. -/
theorem hasDerivAt_leftCell_snd (l τ s : ℝ) :
    HasDerivAt (fun t => leftCell l (τ, t))
      ((1 - deriv (corner l) (diag l (τ, s))) / 2 * (shear (τ / l) * (l / 4)) - l / 4,
        (1 + deriv (corner l) (diag l (τ, s))) / 2 * (shear (τ / l) * (l / 4)) + l / 4) s := by
  have hd := hasDerivAt_diag_snd l τ s
  have hc0 : HasDerivAt (corner l) (deriv (corner l) (diag l (τ, s))) (diag l (τ, s)) :=
    ((contDiff_corner l).differentiable (by simp) _).hasDerivAt
  have hc : HasDerivAt (fun t => corner l (diag l (τ, t)))
      (deriv (corner l) (diag l (τ, s)) * (shear (τ / l) * (l / 4))) s :=
    HasDerivAt.comp (h₂ := corner l) (h := fun t => diag l (τ, t)) s hc0 hd
  have h4 : HasDerivAt (fun t : ℝ => l * t / 4) (l / 4) s := by
    have := ((hasDerivAt_id s).const_mul l).div_const 4
    simpa using this
  have hx : HasDerivAt (fun t => (diag l (τ, t) - corner l (diag l (τ, t))) / 2 - l * t / 4)
      ((shear (τ / l) * (l / 4) -
        deriv (corner l) (diag l (τ, s)) * (shear (τ / l) * (l / 4))) / 2 - l / 4) s :=
    ((hd.sub hc).div_const 2).sub h4
  have hy : HasDerivAt (fun t => (diag l (τ, t) + corner l (diag l (τ, t))) / 2 + l * t / 4)
      ((shear (τ / l) * (l / 4) +
        deriv (corner l) (diag l (τ, s)) * (shear (τ / l) * (l / 4))) / 2 + l / 4) s :=
    ((hd.add hc).div_const 2).add h4
  refine (hx.prodMk hy).congr_deriv ?_
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-! ### The three cells -/

/-- The reflection of the plane in the first axis. -/
def mirror : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The reflection of the plane in the first axis, in coordinates. -/
theorem mirror_apply (p : ℝ × ℝ) : mirror p = (p.1, -p.2) :=
  rfl

/-- The right-turn cell is the left-turn cell between two reflections in the first axis. -/
theorem cellMap_right (l : ℝ) (q : ℝ × ℝ) :
    cellMap l Turn.right q = mirror (leftCell l (mirror q)) :=
  rfl

/-- The unit vector of no quarter turn. -/
theorem dir_zero : dirX 0 = 1 ∧ dirY 0 = 0 := by
  norm_num [dirX, dirY]

/-- The unit vector of one quarter turn to the left. -/
theorem dir_one : dirX 1 = 0 ∧ dirY 1 = 1 := by
  norm_num [dirX, dirY]

/-- The unit vector of one quarter turn to the right. -/
theorem dir_neg_one : dirX (-1) = 0 ∧ dirY (-1) = -1 := by
  norm_num [dirX, dirY]

/-- The cells are smooth. -/
theorem contDiff_cellMap (l : ℝ) (k : Turn) : ContDiff ℝ ∞ (cellMap l k) := by
  cases k
  · exact contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).div_const 4)
  · exact contDiff_leftCell l
  · exact mirror.contDiff.comp ((contDiff_leftCell l).comp mirror.contDiff)

/-- Near its entry door a cell is the straight band along the first axis. -/
theorem cellMap_entry {l : ℝ} (hl : 0 < l) (k : Turn) {q : ℝ × ℝ} (h1 : q.1 ≤ -(4 * l))
    (h2 : |q.2| ≤ 3) : cellMap l k q = (q.1, l * q.2 / 4) := by
  cases k
  · rfl
  · exact leftCell_entry hl h1 h2
  · have h := leftCell_entry hl (q := mirror q) h1 (by rwa [mirror_apply, abs_neg])
    rw [cellMap_right, h, mirror_apply, mirror_apply]
    exact Prod.ext rfl (by dsimp only; ring)

/-- Near its exit door a cell is the straight band along the first axis, turned by the number of
quarter turns of the cell. -/
theorem cellMap_exit {l : ℝ} (hl : 0 < l) (k : Turn) {q : ℝ × ℝ} (h1 : 4 * l ≤ q.1)
    (h2 : |q.2| ≤ 3) : cellMap l k q = quarter k.num (q.1, l * q.2 / 4) := by
  cases k
  · show (q.1, l * q.2 / 4) = quarter 0 (q.1, l * q.2 / 4)
    rw [quarter, dir_zero.1, dir_zero.2]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · show leftCell l q = quarter 1 (q.1, l * q.2 / 4)
    rw [leftCell_exit hl h1 h2, quarter, dir_one.1, dir_one.2]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · have h := leftCell_exit hl (q := mirror q) h1 (by rwa [mirror_apply, abs_neg])
    show cellMap l Turn.right q = quarter (-1) (q.1, l * q.2 / 4)
    rw [cellMap_right, h, mirror_apply, mirror_apply, quarter, dir_neg_one.1, dir_neg_one.2]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- A cell is injective on the band `|s| ≤ 1`. -/
theorem cellMap_injective {l : ℝ} (hl : 0 < l) (k : Turn) {τ s τ' s' : ℝ} (hs : |s| ≤ 1)
    (hs' : |s'| ≤ 1) (h : cellMap l k (τ, s) = cellMap l k (τ', s')) : τ = τ' ∧ s = s' := by
  cases k
  · have h1 : τ = τ' := congrArg Prod.fst h
    have h2 : l * s / 4 = l * s' / 4 := congrArg Prod.snd h
    refine ⟨h1, ?_⟩
    have h3 : l * (s - s') = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h0 | h0
    · exact absurd h0 hl.ne'
    · linarith
  · exact leftCell_injective hl hs h
  · rw [cellMap_right, cellMap_right, mirror_apply, mirror_apply, mirror_apply,
      mirror_apply] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨e1, e2⟩ := leftCell_injective hl (s := -s') (by rwa [abs_neg])
      (Prod.ext h1.symm (neg_injective h2.symm))
    exact ⟨e1.symm, neg_injective e2.symm⟩

/-- The image of the band `|s| ≤ 1` under a cell is the band `cellSet l k`. -/
theorem mem_cellSet_iff {l : ℝ} (hl : 0 < l) (k : Turn) (p : ℝ × ℝ) :
    p ∈ cellSet l k ↔ ∃ τ s : ℝ, |s| ≤ 1 ∧ cellMap l k (τ, s) = p := by
  cases k
  · show |p.2| ≤ l / 4 ↔ ∃ τ s : ℝ, |s| ≤ 1 ∧ (τ, l * s / 4) = p
    constructor
    · intro hp
      refine ⟨p.1, 4 * p.2 / l, ?_, Prod.ext rfl ?_⟩
      · rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          div_le_one hl]
        linarith
      · dsimp only
        field_simp
    · rintro ⟨τ, s, hs, rfl⟩
      dsimp only
      rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
  · exact ⟨exists_leftCell_eq hl, by rintro ⟨τ, s, hs, rfl⟩; exact leftCell_mem hl τ hs⟩
  · show |(p.1 + p.2) + corner l (p.2 - p.1)| ≤ l / 2 ↔ _
    constructor
    · intro hp
      have hp' : |((mirror p).2 - (mirror p).1) - corner l ((mirror p).1 + (mirror p).2)| ≤
          l / 2 := by
        rw [mirror_apply]
        dsimp only
        rw [← abs_neg, ← corner_neg l (p.2 - p.1)] at hp
        convert hp using 2
        ring_nf
      obtain ⟨τ, s, hs, hτs⟩ := exists_leftCell_eq hl hp'
      refine ⟨τ, -s, by rwa [abs_neg], ?_⟩
      rw [cellMap_right, mirror_apply, mirror_apply]
      dsimp only
      rw [neg_neg, hτs, mirror_apply]
      exact Prod.ext rfl (neg_neg _)
    · rintro ⟨τ, s, hs, rfl⟩
      have h := leftCell_mem hl τ (s := -s) (by rwa [abs_neg])
      rw [cellMap_right, mirror_apply, mirror_apply]
      rw [← abs_neg, ← corner_neg l] at h
      convert h using 2
      ring_nf

/-- Between its doors a cell stays inside the open unit square about the origin. -/
theorem cellMap_mem_square {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 16) (k : Turn) {τ s : ℝ}
    (hτ : |τ| < 1 / 2) (hs : |s| ≤ 1) :
    |(cellMap l k (τ, s)).1| < 1 / 2 ∧ |(cellMap l k (τ, s)).2| < 1 / 2 := by
  cases k
  · refine ⟨hτ, ?_⟩
    show |l * s / 4| < 1 / 2
    rw [abs_div, abs_mul, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  · exact leftCell_mem_square hl hl' hτ hs
  · have h := leftCell_mem_square hl hl' hτ (s := -s) (by rwa [abs_neg])
    rw [cellMap_right, mirror_apply, mirror_apply]
    exact ⟨h.1, by rw [abs_neg]; exact h.2⟩

/-- The derivative of the right-turn cell along the band. -/
theorem hasDerivAt_rightCell_fst {l : ℝ} (hl : l ≠ 0) (τ s : ℝ) :
    HasDerivAt (fun t => cellMap l Turn.right (t, s))
      (mirror ((1 - deriv (corner l) (diag l (τ, -s))) / 2 * (1 + deriv shear (τ / l) * -s / 4),
        (1 + deriv (corner l) (diag l (τ, -s))) / 2 * (1 + deriv shear (τ / l) * -s / 4))) τ :=
  mirror.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_leftCell_fst hl τ (-s))

/-- The derivative of the right-turn cell across the band. -/
theorem hasDerivAt_rightCell_snd (l τ s : ℝ) :
    HasDerivAt (fun t => cellMap l Turn.right (τ, t))
      (mirror (-((1 - deriv (corner l) (diag l (τ, -s))) / 2 * (shear (τ / l) * (l / 4)) - l / 4),
        -((1 + deriv (corner l) (diag l (τ, -s))) / 2 * (shear (τ / l) * (l / 4)) + l / 4))) s := by
  have h := HasDerivAt.scomp (g₁ := fun t => leftCell l (τ, t)) (h := fun t : ℝ => -t) s
    (hasDerivAt_leftCell_snd l τ (-s)) (hasDerivAt_neg s)
  have h' := mirror.hasFDerivAt.comp_hasDerivAt s h
  refine h'.congr_deriv ?_
  congr 1
  exact Prod.ext (by simp) (by simp)

/-- The Jacobian determinant of a cell is positive on the band `|s| ≤ 1`. -/
theorem det_fderiv_cellMap_pos {l : ℝ} (hl : 0 < l) (k : Turn) {τ s : ℝ} (hs : |s| ≤ 1) :
    0 < (fderiv ℝ (cellMap l k) (τ, s) (1, 0)).1 * (fderiv ℝ (cellMap l k) (τ, s) (0, 1)).2 -
      (fderiv ℝ (cellMap l k) (τ, s) (1, 0)).2 * (fderiv ℝ (cellMap l k) (τ, s) (0, 1)).1 := by
  have hdiff : ∀ k, DifferentiableAt ℝ (cellMap l k) (τ, s) := fun k =>
    (contDiff_cellMap l k).differentiable (by simp) (τ, s)
  have hl4 : 0 < l / 4 := by positivity
  cases k
  · have hA : HasDerivAt (fun t : ℝ => cellMap l Turn.straight (t, s)) (1, 0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (l * s / 4))
    have hB : HasDerivAt (fun t : ℝ => cellMap l Turn.straight (τ, t)) (0, l / 4) s := by
      refine (hasDerivAt_const s τ).prodMk ?_
      have := ((hasDerivAt_id s).const_mul l).div_const 4
      simpa using this
    rw [fderiv_apply_one_zero (hdiff _) hA, fderiv_apply_zero_one (hdiff _) hB]
    dsimp only
    linarith
  · rw [fderiv_apply_one_zero (hdiff Turn.left) (hasDerivAt_leftCell_fst hl.ne' τ s),
      fderiv_apply_zero_one (hdiff Turn.left) (hasDerivAt_leftCell_snd l τ s)]
    have hD := deriv_diag_pos hs (neg_le_deriv_shear (τ / l)) (deriv_shear_nonpos (τ / l))
    refine lt_of_lt_of_eq (mul_pos hD hl4) ?_
    dsimp only
    ring
  · rw [fderiv_apply_one_zero (hdiff _) (hasDerivAt_rightCell_fst hl.ne' τ s),
      fderiv_apply_zero_one (hdiff _) (hasDerivAt_rightCell_snd l τ s)]
    have hD := deriv_diag_pos (s := -s) (by rwa [abs_neg]) (neg_le_deriv_shear (τ / l))
      (deriv_shear_nonpos (τ / l))
    refine lt_of_lt_of_eq (mul_pos hD hl4) ?_
    simp only [mirror_apply]
    ring

/-! ### The heading angle -/

/-- The slope of the rounded corner is `-1` on its descending leg. -/
theorem deriv_corner_of_lt {l : ℝ} (hl : 0 < l) {U : ℝ} (h : U < -(3 / 2 * l)) :
    deriv (corner l) U = -1 := by
  have hev : corner l =ᶠ[nhds U] fun V => -V := by
    filter_upwards [gt_mem_nhds h] with V hV
    rw [corner_eq_abs hl (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
  rw [hev.deriv_eq]
  simp

/-- The slope of the rounded corner is `1` on its ascending leg. -/
theorem deriv_corner_of_gt {l : ℝ} (hl : 0 < l) {U : ℝ} (h : 3 / 2 * l < U) :
    deriv (corner l) U = 1 := by
  have hev : corner l =ᶠ[nhds U] fun V => V := by
    filter_upwards [lt_mem_nhds h] with V hV
    rw [corner_eq_abs hl (by rw [abs_of_pos (by linarith)]; linarith),
      abs_of_pos (by linarith)]
  rw [hev.deriv_eq]
  simp

/-- The heading angle of a cell is smooth. -/
theorem contDiff_cellHeading (l : ℝ) (k : Turn) : ContDiff ℝ ∞ (cellHeading l k) := by
  have hd : ContDiff ℝ ∞ (deriv (corner l)) := (contDiff_infty_iff_deriv.1 (contDiff_corner l)).2
  have h : ContDiff ℝ ∞ fun τ => Real.pi / 4 + Real.arctan (deriv (corner l) τ) :=
    contDiff_const.add (Real.contDiff_arctan.comp hd)
  cases k
  · exact contDiff_const
  · exact h
  · exact h.neg

/-- Near the entry door the heading angle of a cell is `0`. -/
theorem cellHeading_entry {l : ℝ} (hl : 0 < l) (k : Turn) {τ : ℝ} (h : τ ≤ -(4 * l)) :
    cellHeading l k τ = 0 := by
  have hd : deriv (corner l) τ = -1 := deriv_corner_of_lt hl (by linarith)
  have h0 : Real.pi / 4 + Real.arctan (deriv (corner l) τ) = 0 := by
    rw [hd, Real.arctan_neg, Real.arctan_one]
    ring
  cases k
  · rfl
  · exact h0
  · show -(Real.pi / 4 + Real.arctan (deriv (corner l) τ)) = 0
    rw [h0, neg_zero]

/-- Near the exit door the heading angle of a cell is its number of quarter turns. -/
theorem cellHeading_exit {l : ℝ} (hl : 0 < l) (k : Turn) {τ : ℝ} (h : 4 * l ≤ τ) :
    cellHeading l k τ = k.num * (Real.pi / 2) := by
  have hd : deriv (corner l) τ = 1 := deriv_corner_of_gt hl (by linarith)
  have h0 : Real.pi / 4 + Real.arctan (deriv (corner l) τ) = Real.pi / 2 := by
    rw [hd, Real.arctan_one]
    ring
  cases k
  · simp [cellHeading, Turn.num]
  · show Real.pi / 4 + Real.arctan (deriv (corner l) τ) = ((1 : ℤ) : ℝ) * (Real.pi / 2)
    rw [h0]
    simp
  · show -(Real.pi / 4 + Real.arctan (deriv (corner l) τ)) = ((-1 : ℤ) : ℝ) * (Real.pi / 2)
    rw [h0]
    simp

/-- The unit vector of the heading angle `π / 4 + arctan m`, times `√((1 + m²) / 2)`. -/
theorem heading_cos_sin (m : ℝ) :
    Real.sqrt (1 + m ^ 2) / Real.sqrt 2 * Real.cos (Real.pi / 4 + Real.arctan m) = (1 - m) / 2 ∧
      Real.sqrt (1 + m ^ 2) / Real.sqrt 2 * Real.sin (Real.pi / 4 + Real.arctan m) =
        (1 + m) / 2 := by
  have h1 : Real.sqrt (1 + m ^ 2) ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.cos_add, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_arctan,
    Real.sin_arctan]
  constructor <;> field_simp

/-- The velocity of the core of a cell is a positive multiple of the unit vector of its heading
angle. -/
theorem fderiv_cellMap_core {l : ℝ} (hl : 0 < l) (k : Turn) (τ : ℝ) :
    ∃ v : ℝ, 0 < v ∧ fderiv ℝ (cellMap l k) (τ, 0) (1, 0) =
      (v * Real.cos (cellHeading l k τ), v * Real.sin (cellHeading l k τ)) := by
  have hdiff : ∀ k, DifferentiableAt ℝ (cellMap l k) (τ, 0) := fun k =>
    (contDiff_cellMap l k).differentiable (by simp) (τ, 0)
  have hdiag : diag l (τ, 0) = τ := by simp [diag]
  have hv : 0 < Real.sqrt (1 + deriv (corner l) τ ^ 2) / Real.sqrt 2 := by positivity
  obtain ⟨hcos, hsin⟩ := heading_cos_sin (deriv (corner l) τ)
  cases k
  · have hA : HasDerivAt (fun t : ℝ => cellMap l Turn.straight (t, 0)) (1, 0) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (l * 0 / 4))
    refine ⟨1, one_pos, ?_⟩
    rw [fderiv_apply_one_zero (hdiff _) hA]
    simp [cellHeading]
  · refine ⟨_, hv, ?_⟩
    rw [fderiv_apply_one_zero (hdiff Turn.left) (hasDerivAt_leftCell_fst hl.ne' τ 0), hdiag]
    show _ = (_ * Real.cos (Real.pi / 4 + Real.arctan (deriv (corner l) τ)),
      _ * Real.sin (Real.pi / 4 + Real.arctan (deriv (corner l) τ)))
    rw [hcos, hsin]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  · refine ⟨_, hv, ?_⟩
    rw [fderiv_apply_one_zero (hdiff _) (hasDerivAt_rightCell_fst hl.ne' τ 0), neg_zero, hdiag]
    show _ = (_ * Real.cos (-(Real.pi / 4 + Real.arctan (deriv (corner l) τ))),
      _ * Real.sin (-(Real.pi / 4 + Real.arctan (deriv (corner l) τ))))
    rw [Real.cos_neg, Real.sin_neg, mul_neg, hcos, hsin, mirror_apply]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

end Skein.Curl
