/-
The third strip of the full twist of three strands: round the pair, or round each strip in turn.
-/
import Canon.Lemmas.Skein.StripBraidSplit
import Canon.Lemmas.Skein.TripleTwistData

/-!
# The loop split for the full twist of three strands

In the full twist of three strands the centre line of the strip `inn` runs once round the
positions of the strips `out` and `far`.  This file deforms it, keeping the distance `s` from
`out` and `far`, into the centre line which turns about `out` over the zone `A` and then about
`far` over the zone `B`: the case of `Skein.StripBraid.isHomotopicIn_loopSplit` for the triangle
with the corners `-3 s`, `3 s` and `4 s i`.

After that the centres of the two turns are moved from the corners `out` and `far` to the
midpoints `midA` and `midB` of the sides of the triangle, so that each pair is twisted about its
midpoint; now the strips `out` and `far` move as well.

## Main definitions

* `Skein.TripleTwist.shiftOut`, `Skein.TripleTwist.shiftFar`, `Skein.TripleTwist.shiftInn`: the
  three centre lines while the centres of the turns are moved.

## Main results

* `Skein.TripleTwist.exists_loopSplit`: the homotopy of the centre line of `inn`.
* `Skein.TripleTwist.le_norm_shift`, `Skein.TripleTwist.norm_shift_le`: while the centres are
  moved the three centre lines keep the distance `s` from each other and stay in the disc of
  radius `8 s`.
-/

open Set
open Complex (I exp)
open scoped ContDiff

noncomputable section

namespace Skein.TripleTwist

/-- **The loop split for the triangle `-3 s`, `3 s`, `4 s i`.**  The centre line of `inn` in the
full twist of the cylinder, which runs once round the circle about `0`, is joined to the centre
line which turns once about `out` over the zone `A` and then once about `far` over the zone `B`
by a smooth homotopy which does not move the heights outside `(-a, a)`, keeps the distance `s`
from `out` and from `far`, and stays in the disc of radius `14 s`. -/
theorem exists_loopSplit {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∃ Γ : ℝ × ℝ → ℂ, ContDiff ℝ ∞ Γ ∧
      (∀ y, Γ (0, y) = exp (Surface.twistAngle a y * I) * innPos s) ∧
      (∀ y, Γ (1, y) = turn (outPos s) (angA a y) (innPos s) +
        turn (farPos s) (angB a y) (innPos s) - innPos s) ∧
      (∀ u y, y ∉ Ioo (-a) a → Γ (u, y) = innPos s) ∧
      ∀ u y, s ≤ ‖Γ (u, y) - outPos s‖ ∧ s ≤ ‖Γ (u, y) - farPos s‖ ∧ ‖Γ (u, y)‖ ≤ 14 * s := by
  have h5 : √((3 * s) ^ 2 + (4 * s) ^ 2) = 5 * s := by
    rw [show (3 * s) ^ 2 + (4 * s) ^ 2 = (5 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  obtain ⟨Γ, h1, h2, h3, h4, h6⟩ := StripBraid.isHomotopicIn_loopSplit (e := 3 * s) (h := 4 * s)
    (by positivity) (by linarith) (x₀ := -a) (xm := 0) (x₁ := a) (by linarith) ha
    (θ := Surface.twistAngle a) (θ₁ := angA a) (θ₂ := angB a) (Surface.contDiff_twistAngle a)
    (fun x hx => Surface.twistAngle_of_le ha hx) (fun x hx => Surface.twistAngle_of_ge ha hx)
    (contDiff_angA a) (fun x hx => angA_of_le ha (by linarith))
    (fun x hx => angA_of_ge ha (by linarith)) (contDiff_angB a)
    (fun x hx => angB_of_le ha (by linarith)) fun x hx => angB_of_ge ha (by linarith)
  beta_reduce at h2 h3 h4
  refine ⟨Γ, h1, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [h2, innPos]
    push_cast
    ring
  · intro y
    rw [h3, turn, turn, outPos, farPos, innPos]
    push_cast
    ring
  · intro u y hy
    rw [h4 u y hy, innPos]
    rcases le_or_gt y (-a) with hy' | hy'
    · rw [Surface.twistAngle_of_le ha hy']
      push_cast
      simp
    · have hy'' : a ≤ y := not_lt.1 fun h => hy ⟨hy', h⟩
      rw [Surface.twistAngle_of_ge ha hy'']
      push_cast
      rw [Complex.exp_two_pi_mul_I]
      ring
  · intro u y
    obtain ⟨k1, k2, k3⟩ := h6 u y
    rw [h5] at k1 k2 k3
    have hmin : min (4 * s - 3 * s) (2 * (3 * s) - 5 * s) = s := by
      rw [show 4 * s - 3 * s = s by ring, show 2 * (3 * s) - 5 * s = s by ring, min_self]
    rw [hmin] at k1 k2
    have e1 : Γ (u, y) - outPos s = Γ (u, y) + ((3 * s : ℝ) : ℂ) := by
      rw [outPos]
      push_cast
      ring
    have e2 : Γ (u, y) - farPos s = Γ (u, y) - ((3 * s : ℝ) : ℂ) := by
      rw [farPos]
      push_cast
      ring
    rw [e1, e2]
    exact ⟨k1, k2, by linarith⟩

/-! ### Moving the centres of the turns to the midpoints -/

/-- The centre of the turn of the pair `out`, `inn`, on its way from `out` to the midpoint. -/
def shiftCentreA (s u : ℝ) : ℂ := outPos s + u * (midA s - outPos s)

/-- The centre of the turn of the pair `far`, `inn`, on its way from `far` to the midpoint. -/
def shiftCentreB (s u : ℝ) : ℂ := farPos s + u * (midB s - farPos s)

/-- The centre line of `out` while the centre of the turn of the zone `A` is moved. -/
def shiftOut (s a u y : ℝ) : ℂ := turn (shiftCentreA s u) (angA a y) (outPos s)

/-- The centre line of `far` while the centre of the turn of the zone `B` is moved. -/
def shiftFar (s a u y : ℝ) : ℂ := turn (shiftCentreB s u) (angB a y) (farPos s)

/-- The centre line of `inn` while the centres of the turns of the two zones are moved. -/
def shiftInn (s a u y : ℝ) : ℂ :=
  turn (shiftCentreA s u) (angA a y) (innPos s) + turn (shiftCentreB s u) (angB a y) (innPos s) -
    innPos s

/-- A point turned about a centre by an angle is smooth in the parameters when the centre, the angle
and the point are. -/
private lemma contDiff_turn {c p : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hθ : ContDiff ℝ ∞ θ) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ fun z => turn (c z) (θ z) (p z) :=
  hc.add (((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp.mul (hp.sub hc))

/-- The centre of the turn of the pair `out`, `inn` depends smoothly on the time. -/
private lemma contDiff_shiftCentreA (s : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => shiftCentreA s z.1 :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

/-- The centre of the turn of the pair `far`, `inn` depends smoothly on the time. -/
private lemma contDiff_shiftCentreB (s : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => shiftCentreB s z.1 :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

/-- The centre line of `out` is smooth in the time and the height while the centre of the turn is
moved. -/
theorem contDiff_shiftOut (s a : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => shiftOut s a z.1 z.2 :=
  contDiff_turn (contDiff_shiftCentreA s) ((contDiff_angA a).comp contDiff_snd) contDiff_const

/-- The centre line of `far` is smooth in the time and the height while the centre of the turn is
moved. -/
theorem contDiff_shiftFar (s a : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => shiftFar s a z.1 z.2 :=
  contDiff_turn (contDiff_shiftCentreB s) ((contDiff_angB a).comp contDiff_snd) contDiff_const

/-- The centre line of `inn` is smooth in the time and the height while the centres of the turns are
moved. -/
theorem contDiff_shiftInn (s a : ℝ) : ContDiff ℝ ∞ fun z : ℝ × ℝ => shiftInn s a z.1 z.2 :=
  ((contDiff_turn (contDiff_shiftCentreA s) ((contDiff_angA a).comp contDiff_snd)
    contDiff_const).add (contDiff_turn (contDiff_shiftCentreB s)
      ((contDiff_angB a).comp contDiff_snd) contDiff_const)).sub contDiff_const

/-- At the time `0` the strip `out` is turned about itself: its centre line is static. -/
@[simp]
theorem shiftOut_zero (s a y : ℝ) : shiftOut s a 0 y = outPos s := by
  simp [shiftOut, shiftCentreA, turn]

/-- At the time `0` the strip `far` is turned about itself: its centre line is static. -/
@[simp]
theorem shiftFar_zero (s a y : ℝ) : shiftFar s a 0 y = farPos s := by
  simp [shiftFar, shiftCentreB, turn]

/-- At the beginning `inn` turns about `out` and then about `far`: the end of the homotopy of
`exists_loopSplit`. -/
theorem shiftInn_zero (s a y : ℝ) : shiftInn s a 0 y =
    turn (outPos s) (angA a y) (innPos s) + turn (farPos s) (angB a y) (innPos s) - innPos s := by
  simp [shiftInn, shiftCentreA, shiftCentreB]

/-- At the time `1` the centre line of `out` is that of the picture in which the pair `out`, `inn`
is twisted about its midpoint. -/
theorem shiftOut_one (s a y : ℝ) : shiftOut s a 1 y = splitOut s a y := by
  simp [shiftOut, shiftCentreA, splitOut]

/-- At the time `1` the centre line of `far` is that of the picture in which the pair `far`, `inn`
is twisted about its midpoint. -/
theorem shiftFar_one (s a y : ℝ) : shiftFar s a 1 y = splitFar s a y := by
  simp [shiftFar, shiftCentreB, splitFar]

/-- At the time `1` the centre line of `inn` is that of the picture in which the two pairs are
twisted about their midpoints. -/
theorem shiftInn_one (s a y : ℝ) : shiftInn s a 1 y = splitInn s a y := by
  simp [shiftInn, shiftCentreA, shiftCentreB, splitInn]

/-- Below the zone `B` the strip `far` does not move and `inn` turns with `out` alone. -/
theorem shift_of_le {s a u y : ℝ} (ha : 0 < a) (hy : y ≤ 3 * a / 8) :
    shiftFar s a u y = farPos s ∧
      shiftInn s a u y = turn (shiftCentreA s u) (angA a y) (innPos s) := by
  simp [shiftFar, shiftInn, angB_of_le ha hy]

/-- Above the zone `A` the strip `out` does not move and `inn` turns with `far` alone. -/
theorem shift_of_ge {s a u y : ℝ} (ha : 0 < a) (hy : -(3 * a / 8) ≤ y) :
    shiftOut s a u y = outPos s ∧
      shiftInn s a u y = turn (shiftCentreB s u) (angB a y) (innPos s) := by
  simp [shiftOut, shiftInn, angA_of_ge ha hy]

/-- Away from the two zones nothing moves. -/
theorem shift_of_le_abs {s a u y : ℝ} (ha : 0 < a) (hy : 5 * a / 8 ≤ |y|) :
    shiftOut s a u y = outPos s ∧ shiftFar s a u y = farPos s ∧ shiftInn s a u y = innPos s := by
  rcases le_abs.1 hy with hy | hy
  · simp [shiftOut, shiftFar, shiftInn, angA_of_ge ha (by linarith : -(3 * a / 8) ≤ y),
      angB_of_ge ha hy]
  · simp [shiftOut, shiftFar, shiftInn, angA_of_le ha (by linarith : y ≤ -(5 * a / 8)),
      angB_of_le ha (by linarith : y ≤ 3 * a / 8)]

/-- The modulus of `x + y i` is at most `r` when `x² + y² ≤ r²` and `r ≥ 0`. -/
private lemma norm_add_mul_I_le {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 ≤ r ^ 2) :
    ‖(x : ℂ) + y * I‖ ≤ r := by
  rw [Complex.norm_add_mul_I]
  exact Real.sqrt_le_iff.2 ⟨hr, h⟩

/-- The distances from the centre of the turn of the zone `A`. -/
private lemma shiftCentreA_bounds {s u : ℝ} (hs : 0 < s) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖outPos s - shiftCentreA s u‖ ≤ 5 * s * u / 2 ∧
      ‖innPos s - shiftCentreA s u‖ ≤ 5 * s * (1 - u / 2) ∧
      s + 5 * s * u / 2 ≤ ‖farPos s - shiftCentreA s u‖ ∧
      s + 5 * s * (1 - u / 2) ≤ ‖farPos s - shiftCentreA s u‖ ∧ ‖shiftCentreA s u‖ ≤ 3 * s := by
  have e1 : outPos s - shiftCentreA s u =
      ((-(3 * s * u / 2) : ℝ) : ℂ) + ((-(2 * s * u) : ℝ) : ℂ) * I := by
    simp only [outPos, shiftCentreA, midA]
    push_cast
    ring
  have e2 : innPos s - shiftCentreA s u =
      ((3 * s * (1 - u / 2) : ℝ) : ℂ) + ((4 * s * (1 - u / 2) : ℝ) : ℂ) * I := by
    simp only [innPos, outPos, shiftCentreA, midA]
    push_cast
    ring
  have e3 : farPos s - shiftCentreA s u =
      ((s * (6 - 3 * u / 2) : ℝ) : ℂ) + ((-(2 * s * u) : ℝ) : ℂ) * I := by
    simp only [farPos, outPos, shiftCentreA, midA]
    push_cast
    ring
  have e4 : shiftCentreA s u =
      ((-(s * (3 - 3 * u / 2)) : ℝ) : ℂ) + ((2 * s * u : ℝ) : ℂ) * I := by
    simp only [outPos, shiftCentreA, midA]
    push_cast
    ring
  have hsu : 0 ≤ s * u := mul_nonneg hs.le hu0
  have hs2 : 0 < s ^ 2 := by positivity
  rw [e1, e2, e3, e4]
  refine ⟨norm_add_mul_I_le (by positivity) (by nlinarith), norm_add_mul_I_le ?_ (by nlinarith),
    le_norm_ofReal_add_mul_I ?_, le_norm_ofReal_add_mul_I ?_, norm_add_mul_I_le (by positivity) ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hs2.le (sub_nonneg.2 hu1)]
  · nlinarith [mul_nonneg hs2.le hu0]
  · nlinarith [mul_nonneg (mul_nonneg hs2.le hu0) (sub_nonneg.2 hu1)]

/-- The distances from the centre of the turn of the zone `B`. -/
private lemma shiftCentreB_bounds {s u : ℝ} (hs : 0 < s) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖farPos s - shiftCentreB s u‖ ≤ 5 * s * u / 2 ∧
      ‖innPos s - shiftCentreB s u‖ ≤ 5 * s * (1 - u / 2) ∧
      s + 5 * s * u / 2 ≤ ‖outPos s - shiftCentreB s u‖ ∧
      s + 5 * s * (1 - u / 2) ≤ ‖outPos s - shiftCentreB s u‖ ∧ ‖shiftCentreB s u‖ ≤ 3 * s := by
  have e1 : farPos s - shiftCentreB s u =
      ((3 * s * u / 2 : ℝ) : ℂ) + ((-(2 * s * u) : ℝ) : ℂ) * I := by
    simp only [farPos, shiftCentreB, midB]
    push_cast
    ring
  have e2 : innPos s - shiftCentreB s u =
      ((-(3 * s * (1 - u / 2)) : ℝ) : ℂ) + ((4 * s * (1 - u / 2) : ℝ) : ℂ) * I := by
    simp only [innPos, farPos, shiftCentreB, midB]
    push_cast
    ring
  have e3 : outPos s - shiftCentreB s u =
      ((-(s * (6 - 3 * u / 2)) : ℝ) : ℂ) + ((-(2 * s * u) : ℝ) : ℂ) * I := by
    simp only [farPos, outPos, shiftCentreB, midB]
    push_cast
    ring
  have e4 : shiftCentreB s u =
      ((s * (3 - 3 * u / 2) : ℝ) : ℂ) + ((2 * s * u : ℝ) : ℂ) * I := by
    simp only [farPos, shiftCentreB, midB]
    push_cast
    ring
  have hsu : 0 ≤ s * u := mul_nonneg hs.le hu0
  have hs2 : 0 < s ^ 2 := by positivity
  rw [e1, e2, e3, e4]
  refine ⟨norm_add_mul_I_le (by positivity) (by nlinarith), norm_add_mul_I_le ?_ (by nlinarith),
    le_norm_ofReal_add_mul_I ?_, le_norm_ofReal_add_mul_I ?_, norm_add_mul_I_le (by positivity) ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hs2.le (sub_nonneg.2 hu1)]
  · nlinarith [mul_nonneg hs2.le hu0]
  · nlinarith [mul_nonneg (mul_nonneg hs2.le hu0) (sub_nonneg.2 hu1)]

/-- **Moving the centres of the turns.**  While the centres of the two turns are moved from the
corners to the midpoints, the three centre lines keep the distance `s` from each other. -/
theorem le_norm_shift {s a u : ℝ} (hs : 0 < s) (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (y : ℝ) :
    s ≤ ‖shiftOut s a u y - shiftFar s a u y‖ ∧ s ≤ ‖shiftOut s a u y - shiftInn s a u y‖ ∧
      s ≤ ‖shiftFar s a u y - shiftInn s a u y‖ := by
  obtain ⟨a1, a2, a3, a4, -⟩ := shiftCentreA_bounds hs hu0 hu1
  obtain ⟨b1, b2, b3, b4, -⟩ := shiftCentreB_bounds hs hu0 hu1
  have hoi : s ≤ ‖outPos s - innPos s‖ := by
    have e : outPos s - innPos s = ((-(3 * s) : ℝ) : ℂ) + ((-(4 * s) : ℝ) : ℂ) * I := by
      simp only [outPos, innPos]
      push_cast
      ring
    rw [e]
    exact le_norm_ofReal_add_mul_I (by nlinarith)
  have hfi : s ≤ ‖farPos s - innPos s‖ := by
    have e : farPos s - innPos s = ((3 * s : ℝ) : ℂ) + ((-(4 * s) : ℝ) : ℂ) * I := by
      simp only [farPos, innPos]
      push_cast
      ring
    rw [e]
    exact le_norm_ofReal_add_mul_I (by nlinarith)
  rcases le_total y 0 with hy | hy
  · obtain ⟨e1, e2⟩ := shift_of_le (s := s) (u := u) ha (by linarith : y ≤ 3 * a / 8)
    rw [e1, e2, shiftOut, norm_turn_sub_turn, norm_sub_rev (farPos s)]
    have h1 := sub_le_norm_turn_sub (shiftCentreA s u) (angA a y) (outPos s) (farPos s)
    have h2 := sub_le_norm_turn_sub (shiftCentreA s u) (angA a y) (innPos s) (farPos s)
    exact ⟨by linarith, hoi, by linarith⟩
  · obtain ⟨e1, e2⟩ := shift_of_ge (s := s) (u := u) ha (by linarith : -(3 * a / 8) ≤ y)
    rw [e1, e2, shiftFar, norm_turn_sub_turn, norm_sub_rev (outPos s) (turn _ _ (farPos s)),
      norm_sub_rev (outPos s) (turn _ _ (innPos s))]
    have h1 := sub_le_norm_turn_sub (shiftCentreB s u) (angB a y) (farPos s) (outPos s)
    have h2 := sub_le_norm_turn_sub (shiftCentreB s u) (angB a y) (innPos s) (outPos s)
    exact ⟨by linarith, by linarith, hfi⟩

/-- While the centres of the two turns are moved, the three centre lines stay in the disc of
radius `8 s`. -/
theorem norm_shift_le {s a u : ℝ} (hs : 0 < s) (ha : 0 < a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (y : ℝ) :
    ‖shiftOut s a u y‖ ≤ 8 * s ∧ ‖shiftFar s a u y‖ ≤ 8 * s ∧ ‖shiftInn s a u y‖ ≤ 8 * s := by
  obtain ⟨a1, a2, -, -, a5⟩ := shiftCentreA_bounds hs hu0 hu1
  obtain ⟨b1, b2, -, -, b5⟩ := shiftCentreB_bounds hs hu0 hu1
  have hsu : s * u ≤ s := mul_le_of_le_one_right hs.le hu1
  have hsu0 : 0 ≤ s * u := mul_nonneg hs.le hu0
  refine ⟨?_, ?_, ?_⟩
  · have h1 := norm_turn_le_add (shiftCentreA s u) (angA a y) (outPos s)
    rw [shiftOut]
    linarith
  · have h1 := norm_turn_le_add (shiftCentreB s u) (angB a y) (farPos s)
    rw [shiftFar]
    linarith
  · rcases le_total y 0 with hy | hy
    · rw [(shift_of_le (s := s) (u := u) ha (by linarith : y ≤ 3 * a / 8)).2]
      have h1 := norm_turn_le_add (shiftCentreA s u) (angA a y) (innPos s)
      linarith
    · rw [(shift_of_ge (s := s) (u := u) ha (by linarith : -(3 * a / 8) ≤ y)).2]
      have h1 := norm_turn_le_add (shiftCentreB s u) (angB a y) (innPos s)
      linarith

end Skein.TripleTwist
