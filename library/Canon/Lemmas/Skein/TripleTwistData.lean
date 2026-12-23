/-
The strip data of the steps of the full twist of three strands.
-/
import Canon.Lemmas.Skein.StripTube

/-!
# Strip data for the full twist of three strands

The full twist of three parallel strips is computed from the full twist of two strips: the
twist of a pair of the strips, followed by the third strip going once round the pair, which is
the third strip going round one strip of the pair and then round the other.  This file fixes
the positions and the angle functions of the strips in the pictures of this computation.

The three strips `out`, `far` and `inn` cross the discs of a solid cylinder at the corners
`-3 s`, `3 s` and `4 s i` of a triangle with sides `6 s`, `5 s`, `5 s`; the heights run over
`(-δ, δ)` and the full twist of the cylinder is supported in `[-a, a]`.  The pair `out`, `inn`
is twisted over the zone `A = (-a, 0)` about its midpoint, the pair `far`, `inn` over the zone
`B = (0, a)` about its midpoint; in each zone the bands of the pair are first turned into the
plane through the pair.

## Main definitions

* `outPos`, `farPos`, `innPos`, `midA`, `midB`, `tilt`: the corners of the triangle, the
  midpoints of its two equal sides and the angle of the side from `out` to `inn`.
* `turn c θ p`: the point `p` turned about the centre `c` by the angle `θ`.
* `angA`, `angB`, `angBot`, `bumpA`, `bumpB`: the angle functions of the twists of the zones
  `A` and `B` and of a turn below the twist, and the cut-off functions of the two zones.
* `splitOut`, `splitFar`, `splitInn`: the centre lines of the picture in which the two pairs
  are twisted in turn.
-/

open Set
open Complex (I exp)
open scoped ContDiff

noncomputable section

namespace Skein.TripleTwist

/-- The position of the strip `out`. -/
def outPos (s : ℝ) : ℂ := -(3 * s)

/-- The position of the strip `far`. -/
def farPos (s : ℝ) : ℂ := 3 * s

/-- The position of the strip `inn`. -/
def innPos (s : ℝ) : ℂ := 4 * s * I

/-- The midpoint of the strips `out` and `inn`. -/
def midA (s : ℝ) : ℂ := (-(3 * s) + 4 * s * I) / 2

/-- The midpoint of the strips `far` and `inn`. -/
def midB (s : ℝ) : ℂ := (3 * s + 4 * s * I) / 2

/-- The angle of the side of the triangle from `out` to `inn`. -/
def tilt : ℝ := Complex.arg (3 + 4 * I)

/-- The complex number `3 + 4 i` has norm `5`. -/
theorem norm_three_add_four_I : ‖(3 + 4 * I : ℂ)‖ = 5 := by
  have h : (3 + 4 * I : ℂ) = ⟨3, 4⟩ := by
    apply Complex.ext <;> simp
  rw [h, Complex.norm_def, Complex.normSq_mk,
    show (3 : ℝ) * 3 + 4 * 4 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The unit vector of the side from `out` to `inn`. -/
theorem exp_tilt : exp (tilt * I) = (3 + 4 * I) / 5 := by
  have h := Complex.norm_mul_exp_arg_mul_I (3 + 4 * I)
  rw [norm_three_add_four_I] at h
  rw [tilt, eq_div_iff (by norm_num), mul_comm]
  exact_mod_cast h

/-- The unit vector of the side from `inn` to `far`. -/
theorem exp_neg_tilt : exp (-(tilt : ℂ) * I) = (3 - 4 * I) / 5 := by
  have h1 : exp (-(tilt : ℂ) * I) * exp (tilt * I) = 1 := by
    rw [← Complex.exp_add, show -(tilt : ℂ) * I + tilt * I = 0 by ring, Complex.exp_zero]
  rw [exp_tilt] at h1
  have h2 : ((3 - 4 * I) / 5 : ℂ) * ((3 + 4 * I) / 5) = 1 := by
    have : (I : ℂ) * I = -1 := Complex.I_mul_I
    linear_combination (-16 / 25 : ℂ) * this
  have h3 : ((3 + 4 * I) / 5 : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact zero_ne_one h2
  exact mul_right_cancel₀ h3 (h1.trans h2.symm)

/-- The point `p` of the plane turned about the centre `c` by the angle `θ`. -/
def turn (c : ℂ) (θ : ℝ) (p : ℂ) : ℂ := c + exp (θ * I) * (p - c)

/-- The complex number `exp (θ i)` has norm `1`. -/
theorem norm_exp_mul_I (θ : ℝ) : ‖exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- Turning about `c` keeps the distance from `c`. -/
@[simp]
theorem norm_turn_sub (c : ℂ) (θ : ℝ) (p : ℂ) : ‖turn c θ p - c‖ = ‖p - c‖ := by
  rw [turn, add_sub_cancel_left, norm_mul, norm_exp_mul_I, one_mul]

/-- Turning about `c` by the angle `θ` multiplies differences by `exp (θ i)`. -/
theorem turn_sub_turn (c : ℂ) (θ : ℝ) (p p' : ℂ) :
    turn c θ p - turn c θ p' = exp (θ * I) * (p - p') := by
  rw [turn, turn]
  ring

/-- Turning about `c` keeps distances. -/
theorem norm_turn_sub_turn (c : ℂ) (θ : ℝ) (p p' : ℂ) :
    ‖turn c θ p - turn c θ p'‖ = ‖p - p'‖ := by
  rw [turn_sub_turn, norm_mul, norm_exp_mul_I, one_mul]

/-- Turning by the angle `0` is the identity. -/
@[simp]
theorem turn_zero (c p : ℂ) : turn c 0 p = p := by
  simp [turn]

/-- Turning by the angle `2 π` is the identity. -/
@[simp]
theorem turn_two_pi (c p : ℂ) : turn c (2 * Real.pi) p = p := by
  rw [turn]
  push_cast
  rw [Complex.exp_two_pi_mul_I]
  ring

/-- The angle function of the twist of the zone `A`: a full turn over `[-5a/8, -3a/8]`. -/
def angA (a y : ℝ) : ℝ := Surface.twistAngle (a / 8) (y + a / 2)

/-- The angle function of the twist of the zone `B`: a full turn over `[3a/8, 5a/8]`. -/
def angB (a y : ℝ) : ℝ := Surface.twistAngle (a / 8) (y - a / 2)

/-- The angle function of a full turn below the twist of the cylinder, over the middle quarter
of `[-δ, -a]`. -/
def angBot (a δ y : ℝ) : ℝ := Surface.twistAngle ((δ - a) / 8) (y + (a + δ) / 2)

/-- The cut-off function of the zone `A`: it is `1` on `[-7a/8, -a/8]` and `0` off `(-a, 0)`. -/
def bumpA (a y : ℝ) : ℝ :=
  Real.smoothTransition (8 * (y + a) / a) * Real.smoothTransition (-(8 * y) / a)

/-- The cut-off function of the zone `B`: it is `1` on `[a/8, 7a/8]` and `0` off `(0, a)`. -/
def bumpB (a y : ℝ) : ℝ := bumpA a (-y)

/-- The angle function of the zone `A` is smooth. -/
theorem contDiff_angA (a : ℝ) : ContDiff ℝ ∞ (angA a) :=
  (Surface.contDiff_twistAngle _).comp (contDiff_id.add contDiff_const)

/-- The angle function of the zone `B` is smooth. -/
theorem contDiff_angB (a : ℝ) : ContDiff ℝ ∞ (angB a) :=
  (Surface.contDiff_twistAngle _).comp (contDiff_id.sub contDiff_const)

/-- The angle function of the turn below the twist is smooth. -/
theorem contDiff_angBot (a δ : ℝ) : ContDiff ℝ ∞ (angBot a δ) :=
  (Surface.contDiff_twistAngle _).comp (contDiff_id.add contDiff_const)

/-- The cut-off function of the zone `A` is smooth. -/
theorem contDiff_bumpA (a : ℝ) : ContDiff ℝ ∞ (bumpA a) := by
  unfold bumpA
  exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_id.add contDiff_const))).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).neg.div_const _))

/-- The cut-off function of the zone `B` is smooth. -/
theorem contDiff_bumpB (a : ℝ) : ContDiff ℝ ∞ (bumpB a) :=
  (contDiff_bumpA a).comp contDiff_neg

/-- The angle function of the zone `A` is `0` below `-5a/8`. -/
theorem angA_of_le {a y : ℝ} (ha : 0 < a) (h : y ≤ -(5 * a / 8)) : angA a y = 0 :=
  Surface.twistAngle_of_le (by positivity) (by linarith)

/-- The angle function of the zone `A` is `2 π` above `-3a/8`. -/
theorem angA_of_ge {a y : ℝ} (ha : 0 < a) (h : -(3 * a / 8) ≤ y) : angA a y = 2 * Real.pi :=
  Surface.twistAngle_of_ge (by positivity) (by linarith)

/-- The angle function of the zone `B` is `0` below `3a/8`. -/
theorem angB_of_le {a y : ℝ} (ha : 0 < a) (h : y ≤ 3 * a / 8) : angB a y = 0 :=
  Surface.twistAngle_of_le (by positivity) (by linarith)

/-- The angle function of the zone `B` is `2 π` above `5a/8`. -/
theorem angB_of_ge {a y : ℝ} (ha : 0 < a) (h : 5 * a / 8 ≤ y) : angB a y = 2 * Real.pi :=
  Surface.twistAngle_of_ge (by positivity) (by linarith)

/-- The angle function of the turn below the twist is `0` below `-(3a + 5δ)/8`. -/
theorem angBot_of_le {a δ y : ℝ} (h0 : a < δ) (h : y ≤ -((3 * a + 5 * δ) / 8)) :
    angBot a δ y = 0 :=
  Surface.twistAngle_of_le (by linarith) (by linarith)

/-- The angle function of the turn below the twist is `2 π` above `-(5a + 3δ)/8`. -/
theorem angBot_of_ge {a δ y : ℝ} (h0 : a < δ) (h : -((5 * a + 3 * δ) / 8) ≤ y) :
    angBot a δ y = 2 * Real.pi :=
  Surface.twistAngle_of_ge (by linarith) (by linarith)

/-- The cut-off function of the zone `A` is `0` below `-a`. -/
theorem bumpA_of_le {a y : ℝ} (ha : 0 < a) (h : y ≤ -a) : bumpA a y = 0 := by
  rw [bumpA, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le

/-- The cut-off function of the zone `A` is `0` above `0`. -/
theorem bumpA_of_ge {a y : ℝ} (ha : 0 < a) (h : 0 ≤ y) : bumpA a y = 0 := by
  rw [bumpA, Real.smoothTransition.zero_of_nonpos (x := -(8 * y) / a), mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le

/-- The cut-off function of the zone `A` is `1` on `[-7a/8, -a/8]`. -/
theorem bumpA_of_mem {a y : ℝ} (ha : 0 < a) (h1 : -(7 * a / 8) ≤ y) (h2 : y ≤ -(a / 8)) :
    bumpA a y = 1 := by
  rw [bumpA, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ ha]
    linarith
  · rw [le_div_iff₀ ha]
    linarith

/-- The cut-off function of the zone `B` is `0` below `0`. -/
theorem bumpB_of_le {a y : ℝ} (ha : 0 < a) (h : y ≤ 0) : bumpB a y = 0 :=
  bumpA_of_ge ha (by linarith)

/-- The cut-off function of the zone `B` is `0` above `a`. -/
theorem bumpB_of_ge {a y : ℝ} (ha : 0 < a) (h : a ≤ y) : bumpB a y = 0 :=
  bumpA_of_le ha (by linarith)

/-- The cut-off function of the zone `B` is `1` on `[a/8, 7a/8]`. -/
theorem bumpB_of_mem {a y : ℝ} (ha : 0 < a) (h1 : a / 8 ≤ y) (h2 : y ≤ 7 * a / 8) :
    bumpB a y = 1 :=
  bumpA_of_mem ha (by linarith) (by linarith)

/-! ### The picture with the two pairs twisted in turn -/

/-- The centre line of `out` when the pair `out`, `inn` is twisted over the zone `A` about its
midpoint. -/
def splitOut (s a y : ℝ) : ℂ := turn (midA s) (angA a y) (outPos s)

/-- The centre line of `far` when the pair `far`, `inn` is twisted over the zone `B` about its
midpoint. -/
def splitFar (s a y : ℝ) : ℂ := turn (midB s) (angB a y) (farPos s)

/-- The centre line of `inn` when it is twisted with `out` over the zone `A` and with `far`
over the zone `B`. -/
def splitInn (s a y : ℝ) : ℂ :=
  turn (midA s) (angA a y) (innPos s) + turn (midB s) (angB a y) (innPos s) - innPos s

/-! ### Distances in the triangle -/

/-- The positions of the three strips `out`, `far`, `inn`, in this order. -/
def pos (s : ℝ) : Fin 3 → ℂ := ![outPos s, farPos s, innPos s]

/-- The first of the three positions is that of `out`. -/
@[simp] theorem pos_zero (s : ℝ) : pos s 0 = outPos s := rfl

/-- The second of the three positions is that of `far`. -/
@[simp] theorem pos_one (s : ℝ) : pos s 1 = farPos s := rfl

/-- The third of the three positions is that of `inn`. -/
@[simp] theorem pos_two (s : ℝ) : pos s 2 = innPos s := rfl

/-- The norm of `x + y i` is `r` when `x ^ 2 + y ^ 2 = r ^ 2` and `r` is nonnegative. -/
theorem norm_ofReal_add_mul_I_eq {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖(x : ℂ) + y * I‖ = r := by
  rw [Complex.norm_add_mul_I, h, Real.sqrt_sq hr]

/-- The norm of `x + y i` is at least `r` when `r ^ 2 ≤ x ^ 2 + y ^ 2`. -/
theorem le_norm_ofReal_add_mul_I {x y r : ℝ} (h : r ^ 2 ≤ x ^ 2 + y ^ 2) :
    r ≤ ‖(x : ℂ) + y * I‖ := by
  rw [Complex.norm_add_mul_I]
  exact Real.le_sqrt_of_sq_le h

/-- The strip `out` lies at the distance `3 s` from the axis. -/
theorem norm_outPos {s : ℝ} (hs : 0 ≤ s) : ‖outPos s‖ = 3 * s := by
  have e : outPos s = ((-(3 * s) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
    simp only [outPos]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `far` lies at the distance `3 s` from the axis. -/
theorem norm_farPos {s : ℝ} (hs : 0 ≤ s) : ‖farPos s‖ = 3 * s := by
  have e : farPos s = ((3 * s : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
    simp only [farPos]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `inn` lies at the distance `4 s` from the axis. -/
theorem norm_innPos {s : ℝ} (hs : 0 ≤ s) : ‖innPos s‖ = 4 * s := by
  have e : innPos s = ((0 : ℝ) : ℂ) + ((4 * s : ℝ) : ℂ) * I := by
    simp only [innPos]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strips `out` and `far` are `6 s` apart. -/
theorem norm_outPos_sub_farPos {s : ℝ} (hs : 0 ≤ s) : ‖outPos s - farPos s‖ = 6 * s := by
  have e : outPos s - farPos s = ((-(6 * s) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by
    simp only [outPos, farPos]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strips `out` and `inn` are `5 s` apart. -/
theorem norm_outPos_sub_innPos {s : ℝ} (hs : 0 ≤ s) : ‖outPos s - innPos s‖ = 5 * s := by
  have e : outPos s - innPos s = ((-(3 * s) : ℝ) : ℂ) + ((-(4 * s) : ℝ) : ℂ) * I := by
    simp only [outPos, innPos]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strips `far` and `inn` are `5 s` apart. -/
theorem norm_farPos_sub_innPos {s : ℝ} (hs : 0 ≤ s) : ‖farPos s - innPos s‖ = 5 * s := by
  have e : farPos s - innPos s = ((3 * s : ℝ) : ℂ) + ((-(4 * s) : ℝ) : ℂ) * I := by
    simp only [farPos, innPos]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The midpoint of `out` and `inn` lies at the distance `5 s / 2` from the axis. -/
theorem norm_midA {s : ℝ} (hs : 0 ≤ s) : ‖midA s‖ = 5 * s / 2 := by
  have e : midA s = ((-(3 * s / 2) : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * I := by
    simp only [midA]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The midpoint of `far` and `inn` lies at the distance `5 s / 2` from the axis. -/
theorem norm_midB {s : ℝ} (hs : 0 ≤ s) : ‖midB s‖ = 5 * s / 2 := by
  have e : midB s = ((3 * s / 2 : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * I := by
    simp only [midB]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `out` lies at the distance `5 s / 2` from the midpoint of `out` and `inn`. -/
theorem norm_outPos_sub_midA {s : ℝ} (hs : 0 ≤ s) : ‖outPos s - midA s‖ = 5 * s / 2 := by
  have e : outPos s - midA s = ((-(3 * s / 2) : ℝ) : ℂ) + ((-(2 * s) : ℝ) : ℂ) * I := by
    simp only [outPos, midA]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `inn` lies at the distance `5 s / 2` from the midpoint of `out` and `inn`. -/
theorem norm_innPos_sub_midA {s : ℝ} (hs : 0 ≤ s) : ‖innPos s - midA s‖ = 5 * s / 2 := by
  have e : innPos s - midA s = ((3 * s / 2 : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * I := by
    simp only [innPos, midA]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `far` lies at least `9 s / 2` away from the midpoint of `out` and `inn`. -/
theorem le_norm_farPos_sub_midA (s : ℝ) : 9 * s / 2 ≤ ‖farPos s - midA s‖ := by
  have e : farPos s - midA s = ((9 * s / 2 : ℝ) : ℂ) + ((-(2 * s) : ℝ) : ℂ) * I := by
    simp only [farPos, midA]
    push_cast
    ring
  rw [e]
  exact le_norm_ofReal_add_mul_I (by nlinarith)

/-- The strip `far` lies at the distance `5 s / 2` from the midpoint of `far` and `inn`. -/
theorem norm_farPos_sub_midB {s : ℝ} (hs : 0 ≤ s) : ‖farPos s - midB s‖ = 5 * s / 2 := by
  have e : farPos s - midB s = ((3 * s / 2 : ℝ) : ℂ) + ((-(2 * s) : ℝ) : ℂ) * I := by
    simp only [farPos, midB]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `inn` lies at the distance `5 s / 2` from the midpoint of `far` and `inn`. -/
theorem norm_innPos_sub_midB {s : ℝ} (hs : 0 ≤ s) : ‖innPos s - midB s‖ = 5 * s / 2 := by
  have e : innPos s - midB s = ((-(3 * s / 2) : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * I := by
    simp only [innPos, midB]
    push_cast
    ring
  rw [e]
  exact norm_ofReal_add_mul_I_eq (by positivity) (by ring)

/-- The strip `out` lies at least `9 s / 2` away from the midpoint of `far` and `inn`. -/
theorem le_norm_outPos_sub_midB (s : ℝ) : 9 * s / 2 ≤ ‖outPos s - midB s‖ := by
  have e : outPos s - midB s = ((-(9 * s / 2) : ℝ) : ℂ) + ((-(2 * s) : ℝ) : ℂ) * I := by
    simp only [outPos, midB]
    push_cast
    ring
  rw [e]
  exact le_norm_ofReal_add_mul_I (by nlinarith)

/-- A point turned about `c` stays as far from `q` as the distances from `c` allow. -/
theorem sub_le_norm_turn_sub (c : ℂ) (θ : ℝ) (p q : ℂ) :
    ‖q - c‖ - ‖p - c‖ ≤ ‖turn c θ p - q‖ := by
  have h1 := norm_sub_norm_le (q - c) (turn c θ p - c)
  rw [norm_turn_sub, sub_sub_sub_cancel_right, norm_sub_rev q (turn c θ p)] at h1
  exact h1

/-- A point turned about `c` lies within `‖c‖ + ‖p - c‖` of the origin. -/
theorem norm_turn_le_add (c : ℂ) (θ : ℝ) (p : ℂ) : ‖turn c θ p‖ ≤ ‖c‖ + ‖p - c‖ := by
  have h1 := norm_add_le c (turn c θ p - c)
  rw [add_sub_cancel, norm_turn_sub] at h1
  exact h1

/-- Turning by an angle `θ` with `exp (θ i) = 1` is the identity. -/
theorem turn_of_exp_eq_one {θ : ℝ} (h : exp (θ * I) = 1) (c p : ℂ) : turn c θ p = p := by
  rw [turn, h]
  ring

/-! ### Strip data of three strands -/

/-- Strip data of three strands, centre lines `q` and band angles `φ`, which can be reached from
the static triple: they are smooth, they agree with the static triple outside the heights
`[-δ, δ]`, the centre lines stay in the disc of radius `15 s` and at least `s` apart. -/
structure IsTripleData (s δ : ℝ) (q : Fin 3 → ℝ → ℂ) (φ : Fin 3 → ℝ → ℝ) : Prop where
  /-- The centre lines are smooth. -/
  contDiff_pos : ∀ k, ContDiff ℝ ∞ (q k)
  /-- The band angles are smooth. -/
  contDiff_angle : ∀ k, ContDiff ℝ ∞ (φ k)
  /-- Outside the heights `[-δ, δ]` the strips are those of the static triple. -/
  ends : ∀ k y, y ∉ Icc (-δ) δ → q k y = pos s k ∧ exp (φ k y * I) = 1
  /-- The centre lines stay in the disc of radius `15 s`. -/
  norm_le : ∀ k y, ‖q k y‖ ≤ 15 * s
  /-- The centre lines stay at least `s` apart. -/
  sep : ∀ k l, k ≠ l → ∀ y, s ≤ ‖q k y - q l y‖

/-- Three centre lines are pairwise `s` apart as soon as the three pairs are. -/
theorem forall_le_norm_sub_of {s : ℝ} {q : Fin 3 → ℝ → ℂ} (h01 : ∀ y, s ≤ ‖q 0 y - q 1 y‖)
    (h02 : ∀ y, s ≤ ‖q 0 y - q 2 y‖) (h12 : ∀ y, s ≤ ‖q 1 y - q 2 y‖) :
    ∀ k l, k ≠ l → ∀ y, s ≤ ‖q k y - q l y‖ := by
  intro k l hkl y
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · exact h01 y
  · exact h02 y
  · rw [norm_sub_rev]
    exact h01 y
  · exact absurd rfl hkl
  · exact h12 y
  · rw [norm_sub_rev]
    exact h02 y
  · rw [norm_sub_rev]
    exact h12 y
  · exact absurd rfl hkl

/-- The unit complex number of a sum of two angles is the product of those of the angles. -/
theorem exp_add_mul_I (x y : ℝ) : exp ((x + y : ℝ) * I) = exp (x * I) * exp (y * I) := by
  push_cast
  rw [add_mul, Complex.exp_add]

/-- The unit complex number of a smooth angle function is smooth. -/
theorem contDiff_exp_mul_I {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun y => exp (θ y * I) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)

/-- A fixed point turned about a fixed centre by a smooth angle function moves smoothly. -/
theorem contDiff_turn_const (c p : ℂ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun y => turn c (θ y) p :=
  contDiff_const.add ((contDiff_exp_mul_I hθ).mul contDiff_const)

/-- The three positions lie within `4 s` of the axis. -/
theorem norm_pos_le {s : ℝ} (hs : 0 ≤ s) (k : Fin 3) : ‖pos s k‖ ≤ 4 * s := by
  fin_cases k
  · rw [show pos s ⟨0, by norm_num⟩ = outPos s from rfl, norm_outPos hs]
    linarith
  · rw [show pos s ⟨1, by norm_num⟩ = farPos s from rfl, norm_farPos hs]
    linarith
  · rw [show pos s ⟨2, by norm_num⟩ = innPos s from rfl, norm_innPos hs]

/-- The centre lines of the three strips, the `k`-th turned about the axis by `e k` times the
angle of the full twist of the cylinder. -/
def axisPos (s a : ℝ) (e : Fin 3 → ℝ) (k : Fin 3) (y : ℝ) : ℂ :=
  exp ((e k * Surface.twistAngle a y : ℝ) * I) * pos s k

/-- The band angles of the three strips: the `k`-th band turns by `e k` times the angle of the
full twist of the cylinder and makes `n k` full turns below the twist. -/
def axisAngle (a δ : ℝ) (e : Fin 3 → ℝ) (n : Fin 3 → ℤ) (k : Fin 3) (y : ℝ) : ℝ :=
  e k * Surface.twistAngle a y + n k * angBot a δ y

/-- The strips turned about the axis, `out` and `far` together, are strip data of three
strands. -/
theorem isTripleData_axis {s a δ : ℝ} (hs : 0 < s) (ha : 0 < a) (haδ : a < δ) {e : Fin 3 → ℝ}
    (he : ∀ k, e k = 0 ∨ e k = 1) (h01 : e 0 = e 1) (n : Fin 3 → ℤ) :
    IsTripleData s δ (axisPos s a e) (axisAngle a δ e n) := by
  have hnorm : ∀ k y, ‖axisPos s a e k y‖ = ‖pos s k‖ := fun k y => by
    rw [axisPos, norm_mul, norm_exp_mul_I, one_mul]
  have hexp : ∀ k (m : ℤ), exp ((e k * (2 * Real.pi) + m * (2 * Real.pi) : ℝ) * I) = 1 := by
    intro k m
    rcases he k with h | h
    · rw [h]
      have := Complex.exp_int_mul_two_pi_mul_I m
      rw [← this]
      congr 1
      push_cast
      ring
    · rw [h]
      have := Complex.exp_int_mul_two_pi_mul_I (1 + m)
      rw [← this]
      congr 1
      push_cast
      ring
  refine ⟨fun k => ?_, fun k => ?_, fun k y hy => ?_, fun k y => ?_,
    forall_le_norm_sub_of (fun y => ?_) (fun y => ?_) fun y => ?_⟩
  · exact (contDiff_exp_mul_I (contDiff_const.mul (Surface.contDiff_twistAngle a))).mul
      contDiff_const
  · exact (contDiff_const.mul (Surface.contDiff_twistAngle a)).add
      (contDiff_const.mul (contDiff_angBot a δ))
  · rcases lt_or_ge y (-δ) with h | h
    · rw [axisPos, axisAngle, Surface.twistAngle_of_le ha (by linarith),
        angBot_of_le haδ (by linarith)]
      simp
    · have h' : δ < y := not_le.1 fun h2 => hy ⟨h, h2⟩
      rw [axisPos, axisAngle, Surface.twistAngle_of_ge ha (by linarith),
        angBot_of_ge haδ (by linarith)]
      refine ⟨?_, hexp k (n k)⟩
      have := hexp k 0
      simp only [Int.cast_zero, zero_mul, add_zero] at this
      rw [this, one_mul]
  · rw [hnorm]
    linarith [norm_pos_le hs.le k]
  · rw [axisPos, axisPos, h01, ← mul_sub, norm_mul, norm_exp_mul_I, one_mul, pos_zero, pos_one,
      norm_outPos_sub_farPos hs.le]
    linarith
  · have h1 := norm_sub_norm_le (axisPos s a e 2 y) (axisPos s a e 0 y)
    rw [hnorm, hnorm, pos_two, pos_zero, norm_innPos hs.le, norm_outPos hs.le, norm_sub_rev] at h1
    linarith
  · have h1 := norm_sub_norm_le (axisPos s a e 2 y) (axisPos s a e 1 y)
    rw [hnorm, hnorm, pos_two, pos_one, norm_innPos hs.le, norm_farPos hs.le, norm_sub_rev] at h1
    linarith

/-- The centre lines of the three strips when the pair `out`, `inn` is turned about its
midpoint by the angle `θA` and the pair `far`, `inn` about its midpoint by the angle `θB`. -/
def pairPos (s : ℝ) (θA θB : ℝ → ℝ) : Fin 3 → ℝ → ℂ :=
  ![fun y => turn (midA s) (θA y) (outPos s), fun y => turn (midB s) (θB y) (farPos s),
    fun y => turn (midA s) (θA y) (innPos s) + turn (midB s) (θB y) (innPos s) - innPos s]

/-- The band angles of the three strips when the bands of the pair `out`, `inn` are tilted by
`εA` times the angle `tilt` over the zone `A` and turned by `θA`, and the bands of the pair
`far`, `inn` are tilted by `-εB` times the angle `tilt` over the zone `B` and turned by `θB`. -/
def pairAngle (a εA εB : ℝ) (θA θB : ℝ → ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun y => εA * (tilt * bumpA a y) + θA y, fun y => -(εB * (tilt * bumpB a y)) + θB y,
    fun y => εA * (tilt * bumpA a y) + θA y + (-(εB * (tilt * bumpB a y)) + θB y)]

/-- The pairs turned about their midpoints, the pair `out`, `inn` over the zone `A` and the pair
`far`, `inn` over the zone `B`, are strip data of three strands. -/
theorem isTripleData_pair {s a δ : ℝ} (hs : 0 < s) (ha : 0 < a) (haδ : a < δ) (εA εB : ℝ)
    {θA θB : ℝ → ℝ} (hθA : ContDiff ℝ ∞ θA) (hθB : ContDiff ℝ ∞ θB)
    (hA : ∀ y, y ∉ Ioo (-a) 0 → exp (θA y * I) = 1)
    (hB : ∀ y, y ∉ Ioo 0 a → exp (θB y * I) = 1) :
    IsTripleData s δ (pairPos s θA θB) (pairAngle a εA εB θA θB) := by
  have hle : ∀ y, y ≤ 0 → pairPos s θA θB 1 y = farPos s ∧
      pairPos s θA θB 2 y = turn (midA s) (θA y) (innPos s) := by
    intro y hy
    have h1 := hB y fun h => absurd h.1 (not_lt.2 hy)
    simp only [pairPos, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, turn_of_exp_eq_one h1]
    exact ⟨trivial, by ring⟩
  have hge : ∀ y, 0 ≤ y → pairPos s θA θB 0 y = outPos s ∧
      pairPos s θA θB 2 y = turn (midB s) (θB y) (innPos s) := by
    intro y hy
    have h1 := hA y fun h => absurd h.2 (not_lt.2 hy)
    simp only [pairPos, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, turn_of_exp_eq_one h1]
    exact ⟨trivial, by ring⟩
  have h0 : ∀ y, pairPos s θA θB 0 y = turn (midA s) (θA y) (outPos s) := fun y => rfl
  have h1 : ∀ y, pairPos s θA θB 1 y = turn (midB s) (θB y) (farPos s) := fun y => rfl
  have hAn := norm_midA hs.le
  have hBn := norm_midB hs.le
  have hAo := norm_outPos_sub_midA hs.le
  have hAi := norm_innPos_sub_midA hs.le
  have hAf := le_norm_farPos_sub_midA s
  have hBf := norm_farPos_sub_midB hs.le
  have hBi := norm_innPos_sub_midB hs.le
  have hBo := le_norm_outPos_sub_midB s
  refine ⟨fun k => ?_, fun k => ?_, fun k y hy => ?_, fun k y => ?_,
    forall_le_norm_sub_of (fun y => ?_) (fun y => ?_) fun y => ?_⟩
  · fin_cases k
    · exact contDiff_turn_const _ _ hθA
    · exact contDiff_turn_const _ _ hθB
    · exact ((contDiff_turn_const _ _ hθA).add (contDiff_turn_const _ _ hθB)).sub contDiff_const
  · have hbA : ContDiff ℝ ∞ fun y => εA * (tilt * bumpA a y) :=
      contDiff_const.mul (contDiff_const.mul (contDiff_bumpA a))
    have hbB : ContDiff ℝ ∞ fun y => -(εB * (tilt * bumpB a y)) :=
      (contDiff_const.mul (contDiff_const.mul (contDiff_bumpB a))).neg
    fin_cases k
    · exact hbA.add hθA
    · exact hbB.add hθB
    · exact (hbA.add hθA).add (hbB.add hθB)
  · have hyA : y ∉ Ioo (-a) 0 := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
    have hyB : y ∉ Ioo 0 a := fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩
    have hbA : bumpA a y = 0 := by
      rcases le_or_gt y (-a) with h | h
      · exact bumpA_of_le ha h
      · exact bumpA_of_ge ha (not_lt.1 fun h2 => hyA ⟨h, h2⟩)
    have hbB : bumpB a y = 0 := by
      rcases le_or_gt y 0 with h | h
      · exact bumpB_of_le ha h
      · exact bumpB_of_ge ha (not_lt.1 fun h2 => hyB ⟨h, h2⟩)
    have e1 := hA y hyA
    have e2 := hB y hyB
    fin_cases k
    · simp only [pairPos, pairAngle, Fin.zero_eta, Matrix.cons_val_zero, turn_of_exp_eq_one e1,
        hbA, mul_zero, zero_add, pos_zero, e1, and_self]
    · simp only [pairPos, pairAngle, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        turn_of_exp_eq_one e2, hbB, mul_zero, neg_zero, zero_add, pos_one, e2, and_self]
    · simp only [pairPos, pairAngle, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, turn_of_exp_eq_one e1, turn_of_exp_eq_one e2, hbA, hbB, mul_zero,
        neg_zero, zero_add, pos_two, exp_add_mul_I, e1, e2, mul_one, add_sub_cancel_right,
        and_self]
  · rcases le_total y 0 with hy | hy
    · obtain ⟨e1, e2⟩ := hle y hy
      have k0 := norm_turn_le_add (midA s) (θA y) (outPos s)
      have k2 := norm_turn_le_add (midA s) (θA y) (innPos s)
      fin_cases k
      · rw [show pairPos s θA θB ⟨0, by norm_num⟩ y = _ from h0 y]
        linarith
      · rw [show pairPos s θA θB ⟨1, by norm_num⟩ y = _ from e1, norm_farPos hs.le]
        linarith
      · rw [show pairPos s θA θB ⟨2, by norm_num⟩ y = _ from e2]
        linarith
    · obtain ⟨e1, e2⟩ := hge y hy
      have k1 := norm_turn_le_add (midB s) (θB y) (farPos s)
      have k2 := norm_turn_le_add (midB s) (θB y) (innPos s)
      fin_cases k
      · rw [show pairPos s θA θB ⟨0, by norm_num⟩ y = _ from e1, norm_outPos hs.le]
        linarith
      · rw [show pairPos s θA θB ⟨1, by norm_num⟩ y = _ from h1 y]
        linarith
      · rw [show pairPos s θA θB ⟨2, by norm_num⟩ y = _ from e2]
        linarith
  · rcases le_total y 0 with hy | hy
    · rw [h0, (hle y hy).1]
      have := sub_le_norm_turn_sub (midA s) (θA y) (outPos s) (farPos s)
      linarith
    · rw [h1, (hge y hy).1, norm_sub_rev]
      have := sub_le_norm_turn_sub (midB s) (θB y) (farPos s) (outPos s)
      linarith
  · rcases le_total y 0 with hy | hy
    · rw [h0, (hle y hy).2, norm_turn_sub_turn, norm_outPos_sub_innPos hs.le]
      linarith
    · rw [(hge y hy).1, (hge y hy).2, norm_sub_rev]
      have := sub_le_norm_turn_sub (midB s) (θB y) (innPos s) (outPos s)
      linarith
  · rcases le_total y 0 with hy | hy
    · rw [(hle y hy).1, (hle y hy).2, norm_sub_rev]
      have := sub_le_norm_turn_sub (midA s) (θA y) (innPos s) (farPos s)
      linarith
    · rw [h1, (hge y hy).2, norm_turn_sub_turn, norm_farPos_sub_innPos hs.le]
      linarith

end Skein.TripleTwist
