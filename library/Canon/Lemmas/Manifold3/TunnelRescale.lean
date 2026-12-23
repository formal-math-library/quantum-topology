/-
A homeomorphism of `ℝ³` that changes the radius of vertical tunnels through the unit ball.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rescaling vertical tunnels through the unit ball

For centres `c k` on the first axis of the plane, far enough from each other, the plane has a
homeomorphism that is the identity outside the discs of radius `R` about the centres and, inside
such a disc, moves every point along the ray from the centre, multiplying the distance `d` to the
centre by `a / (1 + (a - 1) * d / R)`.  Lifted to `ℝ³` with the height rescaled so that the unit
ball goes onto itself, it carries the ball without the vertical tunnels of radius `4 R / 9` about
the centres onto the ball without the tunnels of radius `2 R / 3`, for `a = 5 / 2`.

## Main definitions

* `TunnelRescale.planar a R c`: the map of the plane.
* `TunnelRescale.lift ε P`: the map of `ℝ³` over a map `P` of the plane.
* `TunnelRescale.homeomorph g`: the homeomorphism of `ℝ³` for the `g` centres
  `(2 k + 1) / g - 1`, `k < g`, and `R = 3 / (4 g)`.

## Main results

* `TunnelRescale.homeomorph_mem_iff`: a point lies in the unit ball off the tunnels of radius
  `1 / (3 g)` exactly when its image lies in the unit ball off the tunnels of radius `1 / (2 g)`.
-/

noncomputable section

namespace TunnelRescale

/-! ### The multiplier -/

/-- The factor by which the distance `d` to a centre is multiplied: `a / (1 + (a - 1) d / R)`
for `d ≤ R`, and `1` for `d ≥ R`. -/
def mult (a R d : ℝ) : ℝ := a / (1 + (a - 1) * (min d R / R))

/-- For `0 < R` and `0 ≤ d` the quotient `min d R / R` lies between `0` and `1`. -/
theorem min_div_mem {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) :
    0 ≤ min d R / R ∧ min d R / R ≤ 1 :=
  ⟨div_nonneg (le_min hd hR.le) hR.le, (div_le_one hR).2 (min_le_right d R)⟩

/-- The denominator `1 + (a - 1) * (min d R / R)` of the multiplier is positive for positive `a` and
`R` and `0 ≤ d`. -/
theorem denom_pos {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) :
    0 < 1 + (a - 1) * (min d R / R) := by
  obtain ⟨h0, h1⟩ := min_div_mem hR hd
  have h : 1 + (a - 1) * (min d R / R) = (1 - min d R / R) + a * (min d R / R) := by ring
  rw [h]
  rcases h1.lt_or_eq with h2 | h2
  · have := mul_nonneg ha.le h0
    linarith
  · rw [h2]
    linarith

/-- The multiplier is positive for positive `a` and `R` and `0 ≤ d`. -/
theorem mult_pos {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) : 0 < mult a R d :=
  div_pos ha (denom_pos ha hR hd)

/-- At a distance `d ≥ R` the multiplier is `1`. -/
theorem mult_of_le {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (h : R ≤ d) : mult a R d = 1 := by
  rw [mult, min_eq_right h, div_self hR.ne', mul_one]
  have h1 : 1 + (a - 1) = a := by ring
  rw [h1, div_self ha.ne']

/-- At a distance `d ≤ R` the multiplier is `a R / (R + (a - 1) d)`. -/
theorem mult_of_ge {a R d : ℝ} (hR : 0 < R) (h : d ≤ R) :
    mult a R d = a * R / (R + (a - 1) * d) := by
  rw [mult, min_eq_left h]
  field_simp

/-- The denominator `R + (a - 1) d` is positive for positive `a` and `R` and `0 ≤ d ≤ R`. -/
theorem denom_pos' {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) (h : d ≤ R) :
    0 < R + (a - 1) * d := by
  have h1 : R + (a - 1) * d = (R - d) + a * d := by ring
  rw [h1]
  rcases h.lt_or_eq with h2 | h2
  · have := mul_nonneg ha.le hd
    linarith
  · rw [h2]
    have := mul_pos ha hR
    linarith

/-- The new distance is less than `R` exactly when the old one is. -/
theorem mult_mul_lt_iff {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) :
    mult a R d * d < R ↔ d < R := by
  rcases le_or_gt R d with h | h
  · rw [mult_of_le ha hR h, one_mul]
  · rw [mult_of_ge hR h.le, div_mul_eq_mul_div, div_lt_iff₀ (denom_pos' ha hR hd h.le)]
    constructor
    · intro _
      exact h
    · intro _
      nlinarith

/-- The multiplier for `a⁻¹` undoes the multiplier for `a`. -/
theorem mult_inv_mul {a R d : ℝ} (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) :
    mult a⁻¹ R (mult a R d * d) * mult a R d = 1 := by
  rcases le_or_gt R d with h | h
  · rw [mult_of_le ha hR h, one_mul, mult_of_le (inv_pos.2 ha) hR h, one_mul]
  · have hD := denom_pos' ha hR hd h.le
    have hlt : mult a R d * d < R := (mult_mul_lt_iff ha hR hd).2 h
    rw [mult_of_ge hR hlt.le, mult_of_ge hR h.le]
    have hD' : R + (a⁻¹ - 1) * (a * R / (R + (a - 1) * d) * d) = R * R / (R + (a - 1) * d) := by
      field_simp
      ring
    rw [hD']
    field_simp

/-- For `a = 5 / 2` the distance `4 R / 9` goes to the distance `2 R / 3`. -/
theorem le_mult_mul_iff {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) :
    2 * R / 3 ≤ mult (5 / 2) R d * d ↔ 4 * R / 9 ≤ d := by
  rcases le_or_gt R d with h | h
  · rw [mult_of_le (by norm_num) hR h, one_mul]
    constructor <;> intro _ <;> linarith
  · have hD := denom_pos' (a := 5 / 2) (by norm_num) hR hd h.le
    rw [mult_of_ge hR h.le, div_mul_eq_mul_div, le_div_iff₀ hD]
    constructor <;> intro _ <;> nlinarith

/-! ### The map of the plane -/

/-- The distance from the point `p` of the plane to the point `(c, 0)`. -/
def dist (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt ((p.1 - c) ^ 2 + p.2 ^ 2)

/-- The distance to the point `(c, 0)` is not negative. -/
theorem dist_nonneg (c : ℝ) (p : ℝ × ℝ) : 0 ≤ dist c p :=
  Real.sqrt_nonneg _

/-- The square of the distance from `p` to the point `(c, 0)` is `(p.1 - c)² + p.2²`. -/
theorem dist_sq (c : ℝ) (p : ℝ × ℝ) : dist c p ^ 2 = (p.1 - c) ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The first coordinates of `p` and of the point `(c, 0)` differ by at most the distance between
the two points. -/
theorem abs_sub_le_dist (c : ℝ) (p : ℝ × ℝ) : |p.1 - c| ≤ dist c p := by
  rw [dist]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])

/-- The distance to the point `(c, 0)` is continuous. -/
theorem continuous_dist (c : ℝ) : Continuous (dist c) := by
  unfold dist
  fun_prop

/-- The multiplier at the distance to the point `(c, 0)` is a continuous function on the plane. -/
theorem continuous_mult_dist {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (c : ℝ) :
    Continuous fun p => mult a R (dist c p) := by
  unfold mult
  have h := continuous_dist c
  exact Continuous.div continuous_const (by fun_prop)
    fun p => (denom_pos ha hR (dist_nonneg c p)).ne'

/-- The map of the plane: every point within `R` of a centre `(c k, 0)` is moved along the ray
from that centre, its distance `d` to the centre being multiplied by `mult a R d`. -/
def planar (a R : ℝ) {g : ℕ} (c : Fin g → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + ∑ k, (mult a R (dist (c k) p) - 1) * (p.1 - c k),
    p.2 + ∑ k, (mult a R (dist (c k) p) - 1) * p.2)

/-- The map of the plane is continuous. -/
theorem continuous_planar {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {g : ℕ} (c : Fin g → ℝ) :
    Continuous (planar a R c) :=
  (continuous_fst.add (continuous_finsetSum _ fun k _ =>
    ((continuous_mult_dist ha hR (c k)).sub continuous_const).mul
      (continuous_fst.sub continuous_const))).prodMk
    (continuous_snd.add (continuous_finsetSum _ fun k _ =>
      ((continuous_mult_dist ha hR (c k)).sub continuous_const).mul continuous_snd))

variable {a R : ℝ} {g : ℕ} {c : Fin g → ℝ}

/-- The discs of radius `R` about two different centres are disjoint. -/
theorem le_dist_of_dist_lt (hsep : ∀ j k, j ≠ k → 2 * R ≤ |c j - c k|) {j k : Fin g}
    (hjk : j ≠ k) {p : ℝ × ℝ} (h : dist (c j) p < R) : R ≤ dist (c k) p := by
  have h1 := abs_sub_le_dist (c j) p
  have h2 := abs_sub_le_dist (c k) p
  have h3 : |c j - c k| ≤ |p.1 - c k| + |p.1 - c j| := by
    have h4 : c j - c k = (p.1 - c k) - (p.1 - c j) := by ring
    rw [h4]
    exact abs_sub _ _
  linarith [hsep j k hjk]

/-- Within `R` of the centre `(c j, 0)` the map is the rescaling about that centre. -/
theorem planar_of_dist_lt (ha : 0 < a) (hR : 0 < R)
    (hsep : ∀ j k, j ≠ k → 2 * R ≤ |c j - c k|) {j : Fin g} {p : ℝ × ℝ}
    (h : dist (c j) p < R) :
    planar a R c p =
      (c j + mult a R (dist (c j) p) * (p.1 - c j), mult a R (dist (c j) p) * p.2) := by
  have hz : ∀ k, k ≠ j → mult a R (dist (c k) p) - 1 = 0 := fun k hk => by
    rw [mult_of_le ha hR (le_dist_of_dist_lt hsep (Ne.symm hk) h), sub_self]
  unfold planar
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [hz k hk, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h),
    Finset.sum_eq_single j (fun k _ hk => by rw [hz k hk, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h)]
  refine Prod.ext ?_ ?_
  · show p.1 + (mult a R (dist (c j) p) - 1) * (p.1 - c j) = _
    ring
  · show p.2 + (mult a R (dist (c j) p) - 1) * p.2 = _
    ring

/-- Away from all the centres the map is the identity. -/
theorem planar_of_le_dist (ha : 0 < a) (hR : 0 < R) {p : ℝ × ℝ}
    (h : ∀ k, R ≤ dist (c k) p) : planar a R c p = p := by
  unfold planar
  refine Prod.ext ?_ ?_
  · show p.1 + ∑ k, (mult a R (dist (c k) p) - 1) * (p.1 - c k) = p.1
    rw [Finset.sum_eq_zero fun k _ => by rw [mult_of_le ha hR (h k), sub_self, zero_mul],
      add_zero]
  · show p.2 + ∑ k, (mult a R (dist (c k) p) - 1) * p.2 = p.2
    rw [Finset.sum_eq_zero fun k _ => by rw [mult_of_le ha hR (h k), sub_self, zero_mul],
      add_zero]

/-- The distance to the centre is multiplied by the multiplier. -/
theorem dist_planar_of_dist_lt (ha : 0 < a) (hR : 0 < R)
    (hsep : ∀ j k, j ≠ k → 2 * R ≤ |c j - c k|) {j : Fin g} {p : ℝ × ℝ}
    (h : dist (c j) p < R) :
    dist (c j) (planar a R c p) = mult a R (dist (c j) p) * dist (c j) p := by
  rw [planar_of_dist_lt ha hR hsep h]
  have hm := (mult_pos ha hR (dist_nonneg (c j) p)).le
  generalize mult a R (dist (c j) p) = m at hm ⊢
  have h1 : (c j + m * (p.1 - c j) - c j) ^ 2 + (m * p.2) ^ 2 =
      m ^ 2 * ((p.1 - c j) ^ 2 + p.2 ^ 2) := by ring
  show Real.sqrt ((c j + m * (p.1 - c j) - c j) ^ 2 + (m * p.2) ^ 2) =
    m * Real.sqrt ((p.1 - c j) ^ 2 + p.2 ^ 2)
  rw [h1, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]

/-- The map for `a⁻¹` undoes the map for `a`. -/
theorem planar_planar (ha : 0 < a) (hR : 0 < R)
    (hsep : ∀ j k, j ≠ k → 2 * R ≤ |c j - c k|) (p : ℝ × ℝ) :
    planar a⁻¹ R c (planar a R c p) = p := by
  by_cases h : ∃ j, dist (c j) p < R
  · obtain ⟨j, hj⟩ := h
    have hd := dist_planar_of_dist_lt ha hR hsep hj
    have hlt : dist (c j) (planar a R c p) < R := by
      rw [hd]
      exact (mult_mul_lt_iff ha hR (dist_nonneg _ _)).2 hj
    rw [planar_of_dist_lt (inv_pos.2 ha) hR hsep hlt, hd, planar_of_dist_lt ha hR hsep hj]
    have key := mult_inv_mul ha hR (dist_nonneg (c j) p)
    refine Prod.ext ?_ ?_
    · show c j + mult a⁻¹ R (mult a R (dist (c j) p) * dist (c j) p) *
        (c j + mult a R (dist (c j) p) * (p.1 - c j) - c j) = p.1
      linear_combination (p.1 - c j) * key
    · show mult a⁻¹ R (mult a R (dist (c j) p) * dist (c j) p) *
        (mult a R (dist (c j) p) * p.2) = p.2
      linear_combination p.2 * key
  · push Not at h
    rw [planar_of_le_dist ha hR h, planar_of_le_dist (inv_pos.2 ha) hR h]

/-! ### The map of `ℝ³` -/

/-- The room above the point `p` of the plane inside the unit ball: `1 - |p|²`, cut off below at
`ε`. -/
def room (ε : ℝ) (p : ℝ × ℝ) : ℝ := max (1 - p.1 ^ 2 - p.2 ^ 2) ε

/-- The room is positive when `ε` is. -/
theorem room_pos {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) : 0 < room ε p :=
  lt_max_of_lt_right hε

/-- The room is a continuous function on the plane. -/
theorem continuous_room (ε : ℝ) : Continuous (room ε) := by
  unfold room
  fun_prop

/-- Where `|p|² ≤ 1 - ε` the room above `p` is `1 - |p|²`. -/
theorem room_eq {ε : ℝ} {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 1 - ε) :
    room ε p = 1 - p.1 ^ 2 - p.2 ^ 2 :=
  max_eq_left (by linarith)

/-- The map of `ℝ³` over the map `P` of the plane: the first two coordinates are moved by `P`,
and the height is rescaled by the square root of the quotient of the rooms above the new and the
old point of the plane. -/
def lift (ε : ℝ) (P : ℝ × ℝ → ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(P (x 0, x 1)).1, (P (x 0, x 1)).2,
    x 2 * Real.sqrt (room ε (P (x 0, x 1)) / room ε (x 0, x 1))]

/-- The first coordinate of the image of `x` under the map of `ℝ³` is the first coordinate of the
image under `P` of the point below `x`. -/
theorem lift_zero (ε : ℝ) (P : ℝ × ℝ → ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lift ε P x 0 = (P (x 0, x 1)).1 :=
  rfl

/-- The second coordinate of the image of `x` under the map of `ℝ³` is the second coordinate of the
image under `P` of the point below `x`. -/
theorem lift_one (ε : ℝ) (P : ℝ × ℝ → ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lift ε P x 1 = (P (x 0, x 1)).2 :=
  rfl

/-- The height of the image of `x` under the map of `ℝ³` is the height of `x` times the square root
of the quotient of the rooms above the new and the old point of the plane. -/
theorem lift_two (ε : ℝ) (P : ℝ × ℝ → ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    lift ε P x 2 = x 2 * Real.sqrt (room ε (P (x 0, x 1)) / room ε (x 0, x 1)) :=
  rfl

/-- The map of `ℝ³` over a continuous map of the plane is continuous when `ε` is positive. -/
theorem continuous_lift {ε : ℝ} (hε : 0 < ε) {P : ℝ × ℝ → ℝ × ℝ} (hP : Continuous P) :
    Continuous (lift ε P) := by
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1) := by fun_prop
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      x 2 * Real.sqrt (room ε (P (x 0, x 1)) / room ε (x 0, x 1)) :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2).mul
      (Real.continuous_sqrt.comp (((continuous_room ε).comp (hP.comp hp)).div
        ((continuous_room ε).comp hp) fun x => (room_pos hε _).ne'))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst.comp (hP.comp hp)
  · exact continuous_snd.comp (hP.comp hp)
  · exact h2

/-- The lift of the inverse undoes the lift. -/
theorem lift_lift {ε : ℝ} (hε : 0 < ε) {P Q : ℝ × ℝ → ℝ × ℝ} (h : ∀ p, Q (P p) = p)
    (x : EuclideanSpace ℝ (Fin 3)) :
    lift ε Q (lift ε P x) = x := by
  have h0 : lift ε Q (lift ε P x) 0 = x 0 := by
    rw [lift_zero, lift_zero, lift_one, Prod.mk.eta, h]
  have h1 : lift ε Q (lift ε P x) 1 = x 1 := by
    rw [lift_one, lift_zero, lift_one, Prod.mk.eta, h]
  have h2 : lift ε Q (lift ε P x) 2 = x 2 := by
    rw [lift_two, lift_zero, lift_one, lift_two, Prod.mk.eta, h, mul_assoc,
      ← Real.sqrt_mul (div_pos (room_pos hε _) (room_pos hε _)).le,
      div_mul_div_cancel₀ (room_pos hε _).ne', div_self (room_pos hε _).ne', Real.sqrt_one,
      mul_one]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The lift is the identity over the fixed points of the map of the plane. -/
theorem lift_eq_self {ε : ℝ} (hε : 0 < ε) {P : ℝ × ℝ → ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : P (x 0, x 1) = (x 0, x 1)) : lift ε P x = x := by
  ext i
  fin_cases i
  · show lift ε P x 0 = x 0
    rw [lift_zero, h]
  · show lift ε P x 1 = x 1
    rw [lift_one, h]
  · show lift ε P x 2 = x 2
    rw [lift_two, h, div_self (room_pos hε _).ne', Real.sqrt_one, mul_one]

/-- A point of `ℝ³` lies in the closed unit ball exactly when the squares of its three coordinates
add up to at most `1`. -/
theorem norm_le_one_iff (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at h
  rw [← h]
  constructor
  · intro h1
    nlinarith [norm_nonneg x]
  · intro h1
    nlinarith [norm_nonneg x]

/-- The lift carries the unit ball onto itself, when the old and the new point of the plane both
have room at least `ε` above them. -/
theorem norm_lift_le_one_iff {ε : ℝ} (hε : 0 < ε) {P : ℝ × ℝ → ℝ × ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x 0 ^ 2 + x 1 ^ 2 ≤ 1 - ε)
    (h' : (P (x 0, x 1)).1 ^ 2 + (P (x 0, x 1)).2 ^ 2 ≤ 1 - ε) :
    ‖lift ε P x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [norm_le_one_iff, norm_le_one_iff, lift_zero, lift_one, lift_two, room_eq h',
    room_eq (p := (x 0, x 1)) h, mul_pow]
  set u := 1 - x 0 ^ 2 - x 1 ^ 2 with hu
  set v := 1 - (P (x 0, x 1)).1 ^ 2 - (P (x 0, x 1)).2 ^ 2 with hv
  have hu0 : 0 < u := by rw [hu]; linarith
  have hv0 : 0 < v := by rw [hv]; linarith
  rw [Real.sq_sqrt (div_pos hv0 hu0).le]
  have h1 : (P (x 0, x 1)).1 ^ 2 + (P (x 0, x 1)).2 ^ 2 + x 2 ^ 2 * (v / u) ≤ 1 ↔
      x 2 ^ 2 * (v / u) ≤ v := by
    rw [hv]
    constructor <;> intro _ <;> linarith
  have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 ↔ x 2 ^ 2 ≤ u := by
    rw [hu]
    constructor <;> intro _ <;> linarith
  rw [h1, h2, mul_div_assoc', div_le_iff₀ hu0, mul_comm v u]
  exact mul_le_mul_iff_of_pos_right hv0

/-! ### The tunnels about the centres `(2 k + 1) / g - 1` -/

/-- The `k`-th of the `g` centres: `(2 k + 1) / g - 1`. -/
def centre (g : ℕ) (k : Fin g) : ℝ := (2 * k + 1) / g - 1

/-- The radius of the discs in which the plane is moved: `3 / (4 g)`. -/
def radius (g : ℕ) : ℝ := 3 / (4 * max (g : ℝ) 1)

/-- The room that is kept above the discs: `1 / (4 g + 4)`. -/
def margin (g : ℕ) : ℝ := 1 / (4 * g + 4)

/-- The radius of the discs is positive. -/
theorem radius_pos (g : ℕ) : 0 < radius g := by
  unfold radius
  positivity

/-- The margin is positive. -/
theorem margin_pos (g : ℕ) : 0 < margin g := by
  unfold margin
  positivity

/-- Where there is an index `k : Fin g`, the number `g` is positive. -/
theorem cast_pos_of_fin {g : ℕ} (k : Fin g) : (0 : ℝ) < g :=
  Nat.cast_pos.2 (Fin.pos k)

/-- Where there is an index `k : Fin g`, the radius of the discs is `3 / (4 g)`. -/
theorem radius_eq {g : ℕ} (k : Fin g) : radius g = 3 / (4 * g) := by
  have h : (1 : ℝ) ≤ g := by exact_mod_cast Fin.pos k
  rw [radius, max_eq_left h]

/-- Two different centres are at least two radii apart. -/
theorem two_radius_le_abs_centre_sub (g : ℕ) (j k : Fin g) (hjk : j ≠ k) :
    2 * radius g ≤ |centre g j - centre g k| := by
  have hg := cast_pos_of_fin j
  have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
    have h2 : (j : ℤ) - (k : ℤ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hjk)
    have h3 : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs h2
    exact_mod_cast h3
  have hc : centre g j - centre g k = 2 * ((j : ℝ) - (k : ℝ)) / g := by
    unfold centre
    field_simp
    ring
  rw [hc, abs_div, abs_mul, abs_two, abs_of_pos hg, radius_eq j, le_div_iff₀ hg]
  have h4 : 2 * (3 / (4 * (g : ℝ))) * g = 3 / 2 := by
    field_simp
    norm_num
  rw [h4]
  linarith

/-- The absolute value of a centre is at most `1 - 1 / g`. -/
theorem abs_centre_le {g : ℕ} (k : Fin g) : |centre g k| ≤ 1 - 1 / g := by
  have hg := cast_pos_of_fin k
  have hk : (k : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 1 / (g : ℝ) ≤ (2 * k + 1) / g := by
    rw [div_le_div_iff_of_pos_right hg]
    linarith
  have h2 : (2 * (k : ℝ) + 1) / g + 1 / g ≤ 2 := by
    rw [← add_div, div_le_iff₀ hg]
    linarith
  rw [abs_le]
  unfold centre
  constructor <;> linarith

/-- The disc of radius `3 / (4 g)` about a centre lies well inside the unit disc. -/
theorem sq_add_sq_le_of_dist_lt {g : ℕ} (k : Fin g) {p : ℝ × ℝ}
    (h : dist (centre g k) p < radius g) : p.1 ^ 2 + p.2 ^ 2 ≤ 1 - margin g := by
  have hg := cast_pos_of_fin k
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast Fin.pos k
  have hc := abs_centre_le k
  have hd0 := dist_nonneg (centre g k) p
  have hsq := dist_sq (centre g k) p
  have hu := abs_sub_le_dist (centre g k) p
  rw [radius_eq k] at h
  set t : ℝ := 1 / g with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hg]
    exact hg1
  have hR : (3 : ℝ) / (4 * g) = 3 / 4 * t := by
    rw [ht]
    field_simp
  rw [hR] at h
  have hcu : centre g k * (p.1 - centre g k) ≤ |centre g k| * dist (centre g k) p :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
  have h1 : p.1 ^ 2 + p.2 ^ 2 ≤ (|centre g k| + dist (centre g k) p) ^ 2 := by
    nlinarith [sq_abs (centre g k)]
  have h2 : |centre g k| + dist (centre g k) p ≤ 1 - t / 4 := by linarith
  have h3 : (|centre g k| + dist (centre g k) p) ^ 2 ≤ (1 - t / 4) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hd0) h2 2
  have h4 : margin g ≤ t / 4 := by
    rw [margin, ht, div_div, div_le_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    linarith
  nlinarith

/-- The map of the plane for the `g` centres, with factor `5 / 2`. -/
def planarMap (g : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  planar (5 / 2) (radius g) (centre g)

/-- The inverse of the map of the plane for the `g` centres. -/
def planarInv (g : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  planar (5 / 2)⁻¹ (radius g) (centre g)

/-- The inverse map of the plane undoes the map of the plane. -/
theorem planarInv_planarMap (g : ℕ) (p : ℝ × ℝ) : planarInv g (planarMap g p) = p :=
  planar_planar (by norm_num) (radius_pos g) (two_radius_le_abs_centre_sub g) p

/-- The map of the plane undoes the inverse map of the plane. -/
theorem planarMap_planarInv (g : ℕ) (p : ℝ × ℝ) : planarMap g (planarInv g p) = p := by
  have h := planar_planar (a := (5 / 2 : ℝ)⁻¹) (by norm_num) (radius_pos g)
    (two_radius_le_abs_centre_sub g) p
  rwa [inv_inv] at h

/-- The homeomorphism of `ℝ³` that widens the `g` vertical tunnels of radius `1 / (3 g)` about
the axes through the centres `(2 k + 1) / g - 1` to the radius `1 / (2 g)` and carries the unit
ball onto itself.  It is the identity outside the cylinders of radius `3 / (4 g)` about the
axes. -/
def homeomorph (g : ℕ) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun := lift (margin g) (planarMap g)
  invFun := lift (margin g) (planarInv g)
  left_inv := lift_lift (margin_pos g) (planarInv_planarMap g)
  right_inv := lift_lift (margin_pos g) (planarMap_planarInv g)
  continuous_toFun := continuous_lift (margin_pos g)
    (continuous_planar (by norm_num) (radius_pos g) _)
  continuous_invFun := continuous_lift (margin_pos g)
    (continuous_planar (by norm_num) (radius_pos g) _)

/-- The homeomorphism of `ℝ³` is the map of `ℝ³` over the map of the plane for the `g` centres. -/
theorem homeomorph_apply (g : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    homeomorph g x = lift (margin g) (planarMap g) x :=
  rfl

/-- For `0 ≤ r`, the inequality `r² ≤ (p.1 - c)² + p.2²` says that the point `p` is at a distance of
at least `r` from the point `(c, 0)`. -/
theorem sq_le_iff_le_dist {r : ℝ} (hr : 0 ≤ r) (c : ℝ) (p : ℝ × ℝ) :
    r ^ 2 ≤ (p.1 - c) ^ 2 + p.2 ^ 2 ↔ r ≤ dist c p := by
  rw [← dist_sq]
  exact sq_le_sq₀ hr (dist_nonneg c p)

/-- A point lies in the unit ball off the tunnels of radius `1 / (3 g)` exactly when its image
lies in the unit ball off the tunnels of radius `1 / (2 g)`. -/
theorem homeomorph_mem_iff (g : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (‖x‖ ≤ 1 ∧
        ∀ k : Fin g, (1 / (3 * g : ℝ)) ^ 2 ≤ (x 0 - ((2 * k + 1) / g - 1)) ^ 2 + x 1 ^ 2) ↔
      ‖homeomorph g x‖ ≤ 1 ∧ ∀ k : Fin g, (1 / (2 * g : ℝ)) ^ 2 ≤
        (homeomorph g x 0 - ((2 * k + 1) / g - 1)) ^ 2 + homeomorph g x 1 ^ 2 := by
  have ha : (0 : ℝ) < 5 / 2 := by norm_num
  have hR := radius_pos g
  have hsep := two_radius_le_abs_centre_sub g
  have hsmall : ∀ k : Fin g, (1 / (3 * g : ℝ)) ≤ radius g ∧ (1 / (2 * g : ℝ)) ≤ radius g ∧
      (0 : ℝ) ≤ 1 / (3 * g) ∧ (0 : ℝ) ≤ 1 / (2 * g) ∧
      2 * radius g / 3 = 1 / (2 * g) ∧ 4 * radius g / 9 = 1 / (3 * g) := by
    intro k
    have hg := cast_pos_of_fin k
    rw [radius_eq k]
    refine ⟨?_, ?_, by positivity, by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · field_simp
      norm_num
    · field_simp
      norm_num
  rw [homeomorph_apply]
  by_cases h : ∃ j, dist (centre g j) (x 0, x 1) < radius g
  · obtain ⟨j, hj⟩ := h
    have hd : dist (centre g j) (planarMap g (x 0, x 1)) =
        mult (5 / 2) (radius g) (dist (centre g j) (x 0, x 1)) * dist (centre g j) (x 0, x 1) :=
      dist_planar_of_dist_lt ha hR hsep hj
    have hlt : dist (centre g j) (planarMap g (x 0, x 1)) < radius g := by
      rw [hd]
      exact (mult_mul_lt_iff ha hR (dist_nonneg _ _)).2 hj
    refine and_congr (norm_lift_le_one_iff (margin_pos g) (sq_add_sq_le_of_dist_lt j hj)
      (sq_add_sq_le_of_dist_lt j hlt)).symm (forall_congr' fun k => ?_)
    obtain ⟨h3R, h2R, h30, h20, e2, e3⟩ := hsmall k
    rw [lift_zero, lift_one]
    change (1 / (3 * g : ℝ)) ^ 2 ≤ ((x 0, x 1).1 - centre g k) ^ 2 + (x 0, x 1).2 ^ 2 ↔
      (1 / (2 * g : ℝ)) ^ 2 ≤ ((planarMap g (x 0, x 1)).1 - centre g k) ^ 2 +
        (planarMap g (x 0, x 1)).2 ^ 2
    rw [sq_le_iff_le_dist h30, sq_le_iff_le_dist h20]
    by_cases hk : k = j
    · subst hk
      rw [hd, ← e2, ← e3]
      exact (le_mult_mul_iff hR (dist_nonneg _ _)).symm
    · have h1 := le_dist_of_dist_lt hsep (Ne.symm hk) hj
      have h2 := le_dist_of_dist_lt hsep (Ne.symm hk) hlt
      constructor <;> intro _ <;> linarith
  · push Not at h
    have hfix : planarMap g (x 0, x 1) = (x 0, x 1) := planar_of_le_dist ha hR h
    rw [lift_eq_self (margin_pos g) hfix]
    refine and_congr Iff.rfl (forall_congr' fun k => ?_)
    obtain ⟨h3R, h2R, h30, h20, -, -⟩ := hsmall k
    change (1 / (3 * g : ℝ)) ^ 2 ≤ ((x 0, x 1).1 - centre g k) ^ 2 + (x 0, x 1).2 ^ 2 ↔
      (1 / (2 * g : ℝ)) ^ 2 ≤ ((x 0, x 1).1 - centre g k) ^ 2 + (x 0, x 1).2 ^ 2
    rw [sq_le_iff_le_dist h30, sq_le_iff_le_dist h20]
    have h1 := h k
    constructor <;> intro _ <;> linarith

end TunnelRescale
