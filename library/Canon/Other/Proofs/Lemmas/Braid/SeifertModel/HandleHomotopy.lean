import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.CylinderChart
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandleTarget
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.HandleWord

/-!
# The mover of a handle against the clasped target

Relative to the strand that rests, the mover of a handle passes, in the angle about the circle and
the logarithm of the distance in the disc, through the same gaps between the points where they
would meet as the clasped target loops do at suitable times. So their difference is joined to
that of the target by segments which miss those points.

## Main definitions

* `Canon.cylinderRatio`: the cotangent of the angle about the circle;
* `Canon.stairs`: a staircase through given values at given times.

## Main results

* `Canon.BraidSchedule.exists_handle_homotopy`.
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

/-- The cotangent of the angle about the circle of the points at the radius and height. -/
def cylinderRatio (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2 - 1) / (-(2 * p.2))

variable {p p' : ℝ × ℝ} {φ φ' : ℝ}

theorem IsCylinderAngle.add_two_mul (h : IsCylinderAngle p φ) (k : ℤ) :
    IsCylinderAngle p (φ + 2 * k) := by
  refine h.trans (congrArg (fun z : Circle => (‖cylinderDirection p‖ : ℂ) * z) ?_)
  exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩

theorem exists_cylinderAngle_of_neg (h : p.2 < 0) :
    ∃ φ ∈ Ioo (0 : ℝ) 1, IsCylinderAngle p φ := by
  have hi : 0 < (cylinderDirection p).im := by simp [cylinderDirection]; linarith
  have h0 : (cylinderDirection p).arg ≠ 0 := fun e => by
    rw [Complex.arg_eq_zero_iff] at e
    exact hi.ne' e.2
  have h1 : (cylinderDirection p).arg ≠ π := fun e => by
    rw [Complex.arg_eq_pi_iff] at e
    exact hi.ne' e.2
  have h2 : 0 ≤ (cylinderDirection p).arg := Complex.arg_nonneg_iff.2 hi.le
  refine ⟨(cylinderDirection p).arg / π, ⟨div_pos (h2.lt_of_ne' h0) pi_pos,
    (div_lt_one pi_pos).2 ((Complex.arg_le_pi _).lt_of_ne h1)⟩, ?_⟩
  rw [IsCylinderAngle, mul_div_cancel₀ _ pi_ne_zero, Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

theorem IsCylinderAngle.cos_eq (h : IsCylinderAngle p φ) (hz : p.2 < 0) :
    cos (π * φ) = cylinderRatio p * sin (π * φ) := by
  rw [cylinderRatio, h.re_eq, h.im_eq, div_mul_eq_mul_div, eq_div_iff]
  · ring
  · rw [← h.im_eq]; linarith

/-- Below the plane of the circle the angle decreases with the ratio. -/
theorem IsCylinderAngle.lt_of_ratio_lt (h : IsCylinderAngle p φ) (h' : IsCylinderAngle p' φ')
    (hz : p.2 < 0) (hz' : p'.2 < 0) (hd : |φ - φ'| < 1)
    (hlt : cylinderRatio p < cylinderRatio p') : φ' < φ := by
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  by_contra hle
  have h1 : sin (π * φ - π * φ') ≤ 0 :=
    sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos, not_lt.1 hle]) (by nlinarith [pi_pos])
  rw [sin_sub, h.cos_eq hz, h'.cos_eq hz'] at h1
  nlinarith [mul_pos (mul_pos (h.sin_pos hz) (h'.sin_pos hz')) (sub_pos.2 hlt)]

/-- The staircase with the values `K` at the knots `T`, the first `n` steps. -/
def stairs (T K : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  K 0 + ∑ l ∈ Finset.range n, (K (l + 1) - K l) * smoothTransition ((u - T l) / (T (l + 1) - T l))

theorem contDiff_stairs (T K : ℕ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (stairs T K n) :=
  contDiff_const.add (ContDiff.sum fun _ _ => contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

variable {T K : ℕ → ℝ}

theorem stairs_of_le (hT : StrictMono T) {n : ℕ} {u : ℝ} (hu : u ≤ T 0) :
    stairs T K n u = K 0 := by
  rw [stairs, Finset.sum_eq_zero fun l _ => ?_, add_zero]
  rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith [hT.monotone (Nat.zero_le l)]) (by linarith [hT l.lt_succ_self])), mul_zero]

theorem stairs_of_ge (hT : StrictMono T) : ∀ {n : ℕ} {u : ℝ}, T n ≤ u → stairs T K n u = K n
  | 0, u, _ => by simp [stairs]
  | n + 1, u, hu => by
    rw [stairs, Finset.sum_range_succ, ← add_assoc]
    show stairs T K n u + _ = _
    rw [stairs_of_ge hT ((hT n.lt_succ_self).le.trans hu), smoothTransition.one_of_one_le]
    · ring
    · rw [le_div_iff₀ (sub_pos.2 (hT n.lt_succ_self))]; linarith

theorem stairs_mem_Icc (hT : StrictMono T) (hK : Monotone K) :
    ∀ {n k : ℕ} {u : ℝ}, k < n → u ∈ Icc (T k) (T (k + 1)) →
      stairs T K n u ∈ Icc (K k) (K (k + 1))
  | 0, k, _, h, _ => absurd h k.not_lt_zero
  | n + 1, k, u, h, hu => by
    rw [stairs, Finset.sum_range_succ, ← add_assoc]
    show stairs T K n u + _ ∈ _
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [hu.2, hT.monotone (Nat.succ_le_of_lt h)])
        (by linarith [hT n.lt_succ_self])), mul_zero, add_zero]
      exact stairs_mem_Icc hT hK h hu
    · rw [stairs_of_ge hT hu.1]
      have h1 := smoothTransition.nonneg ((u - T k) / (T (k + 1) - T k))
      have h2 := smoothTransition.le_one ((u - T k) / (T (k + 1) - T k))
      have := hK k.le_succ
      constructor <;> nlinarith

/-- A staircase over the turn which stands still near its ends goes on turn after turn. -/
theorem contDiff_floor_add_stairs (hT : StrictMono T) {n : ℕ} (h0 : 0 < T 0) (h1 : T n < 1)
    (hK : K n = K 0 + 1) :
    ContDiff ℝ ∞ fun t : ℝ => (⌊t⌋ : ℝ) + stairs T K n (Int.fract t) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  rcases eq_or_ne (Int.fract t₀) 0 with e | e
  · refine (contDiffAt_const (c := (⌊t₀⌋ : ℝ) + K 0)).congr_of_eventuallyEq ?_
    have he : t₀ = ⌊t₀⌋ := by linarith [Int.fract_add_floor t₀]
    have hd : 0 < min (T 0) (1 - T n) := lt_min h0 (by linarith)
    filter_upwards [Ioo_mem_nhds (by linarith : t₀ - min (T 0) (1 - T n) < t₀)
      (by linarith : t₀ < t₀ + min (T 0) (1 - T n))] with t ht
    have ha := min_le_left (T 0) (1 - T n)
    have hb := min_le_right (T 0) (1 - T n)
    have hle : T 0 ≤ T n := hT.monotone (Nat.zero_le n)
    rcases le_or_gt t₀ t with hle' | hlt
    · have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨he ▸ hle', by linarith [ht.2]⟩
      rw [stairs_of_le hT (by linarith [Int.fract_add_floor t, hfl ▸ Int.fract_add_floor t, ht.2]),
        hfl]
    · have hfl : ⌊t⌋ = ⌊t₀⌋ - 1 := Int.floor_eq_iff.2 (by
        push_cast; constructor <;> linarith [ht.1])
      rw [stairs_of_ge hT (by
        rw [Int.fract, hfl]; push_cast; linarith [ht.1]), hK, hfl]
      push_cast
      ring
  · have hlt : (⌊t₀⌋ : ℝ) < t₀ := by
      linarith [Int.fract_add_floor t₀, (Int.fract_nonneg t₀).lt_of_ne' e]
    refine ((contDiffAt_const (c := (⌊t₀⌋ : ℝ))).add ((contDiff_stairs T K n).comp
      (contDiff_id.sub (contDiff_const (c := (⌊t₀⌋ : ℝ))))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one t₀)] with t ht
    have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
    simp [Int.fract, hfl]

namespace BraidSchedule

/-- The times of the target at the knots of the phases, in thirty-seconds of a turn. -/
def targetKnot (k : ℕ) : ℝ :=
  (if k ≤ 12 then [13, 19, 21, 23, 25, 27, 29, 35, 37, 39, 41, 43, 45].getD k 0 else 45 + k) / 32

theorem monotone_targetKnot : Monotone targetKnot := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold targetKnot
  rcases lt_or_ge k 13 with h | h
  · interval_cases k <;> norm_num
  · rw [if_neg (by omega), if_neg (by omega)]; push_cast; linarith

/-- Two numbers with one strict sign joined by a segment keep it. -/
private theorem segment_ne_zero {x y u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : x < 0 ∧ y < 0 ∨ 0 < x ∧ 0 < y) : (1 - u) * x + u * y ≠ 0 := by
  obtain ⟨h0, h1⟩ := hu
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ne_of_lt (by rcases h0.eq_or_lt with rfl | h0 <;> nlinarith)
  · exact ne_of_gt (by rcases h0.eq_or_lt with rfl | h0 <;> nlinarith)

/-- Two numbers between two neighbouring even ones joined by a segment stay between. -/
private theorem segment_ne_two_mul {x y u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (m : ℤ)
    (hx : x ∈ Ioo (2 * (m : ℝ)) (2 * m + 2)) (hy : y ∈ Ioo (2 * (m : ℝ)) (2 * m + 2)) (k : ℤ) :
    (1 - u) * x + u * y ≠ 2 * k := by
  intro e
  have h := convex_Ioo (2 * (m : ℝ)) (2 * m + 2) hx hy (sub_nonneg.2 hu.2) hu.1 (by ring)
  simp only [smul_eq_mul, e] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (2 * m : ℤ) < 2 * k := by exact_mod_cast h1
  have h2' : (2 * k : ℤ) < 2 * m + 2 := by exact_mod_cast h2
  omega

variable {x : ℝ}

/-- The first loop is the outer one about these times. -/
theorem HandleTarget.modulus_lt_near (n : ℕ) (h : |4 * x - 2 * n| < 1 / 2) :
    HandleTarget.modulus 1 x < HandleTarget.modulus 0 x := by
  refine HandleTarget.modulus_lt_of_cos_pos ?_
  rw [show 4 * π * x = π * (4 * x - 2 * n) + n * (2 * π) by ring, cos_add_nat_mul_two_pi]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

/-- The second loop is the outer one about these times. -/
theorem HandleTarget.modulus_gt_near (n : ℕ) (h : |4 * x - (2 * n + 1)| < 1 / 2) :
    HandleTarget.modulus 0 x < HandleTarget.modulus 1 x := by
  refine HandleTarget.modulus_lt_of_cos_neg ?_
  rw [show 4 * π * x = π * (4 * x - (2 * n + 1)) + π + n * (2 * π) by ring,
    cos_add_nat_mul_two_pi, cos_add_pi, neg_lt_zero]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩

private theorem sin_cos_near {d : ℝ} (hd : |d| ≤ 1 / 16) :
    |sin (π * d)| ≤ 1 / 5 ∧ 49 / 50 ≤ cos (π * d) := by
  have hb : |π * d| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_lt_d2, pi_pos, abs_nonneg d]
  refine ⟨abs_sin_le_abs.trans hb, ?_⟩
  have := one_sub_sq_div_two_le_cos (x := π * d)
  nlinarith [sq_abs (π * d), abs_nonneg (π * d)]

private theorem sqrt_two_mem : √2 ∈ Ioo (1.41 : ℝ) 1.42 :=
  ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

/-- The difference of the target angles where it is furthest back. -/
theorem HandleTarget.lift_sub_mem_back (h : |2 * x + 1 / 4 - 3 / 2| ≤ 1 / 16) :
    HandleTarget.lift 1 x - HandleTarget.lift 0 x ∈ Ioo (-2 : ℝ) 0 := by
  rw [HandleTarget.lift_sub_eq, show 2 * π * x + π / 4 =
    π * (2 * x + 1 / 4 - 3 / 2) - π / 2 + 2 * π by ring, sin_add_two_pi, sin_sub_pi_div_two]
  obtain ⟨-, h1⟩ := sin_cos_near h
  have := cos_le_one (π * (2 * x + 1 / 4 - 3 / 2))
  constructor <;> nlinarith [sqrt_two_mem.1, sqrt_two_mem.2]

/-- The difference of the target angles where it is furthest on. -/
theorem HandleTarget.lift_sub_mem_on (h : |2 * x + 1 / 4 - 5 / 2| ≤ 1 / 16) :
    HandleTarget.lift 1 x - HandleTarget.lift 0 x ∈ Ioo (2 : ℝ) 4 := by
  rw [HandleTarget.lift_sub_eq, show 2 * π * x + π / 4 =
    π * (2 * x + 1 / 4 - 5 / 2) + π / 2 + 2 * π by ring, sin_add_two_pi, sin_add_pi_div_two]
  obtain ⟨-, h1⟩ := sin_cos_near h
  have := cos_le_one (π * (2 * x + 1 / 4 - 5 / 2))
  constructor <;> nlinarith [sqrt_two_mem.1, sqrt_two_mem.2]

/-- The difference of the target angles midway. -/
theorem HandleTarget.lift_sub_mem_mid (n : ℕ) (h : |2 * x + 1 / 4 - n| ≤ 1 / 16) :
    HandleTarget.lift 1 x - HandleTarget.lift 0 x ∈ Ioo (0 : ℝ) 2 := by
  rw [HandleTarget.lift_sub_eq, show 2 * π * x + π / 4 = π * (2 * x + 1 / 4 - n) + n * π by ring,
    sin_add_nat_mul_pi]
  obtain ⟨h1, -⟩ := sin_cos_near h
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] <;> constructor <;>
    nlinarith [sqrt_two_mem.1, sqrt_two_mem.2]

variable {r L : ℝ} {q : ℝ × ℝ}

/-- A mover at its own radius is inside the strand that rests. -/
theorem cylinderModulus_lt_rest (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : 2 ≤ L) (h1 : q.1 = r / 4)
    (h2 : q.2 ≤ -(L - 1)) : cylinderModulus q < cylinderModulus (r, -L) := by
  rw [cylinderModulus, cylinderModulus, div_lt_div_iff₀ (by positivity) (by positivity), h1]
  show 2 * (r / 4) * (r ^ 2 + (-L) ^ 2 + 1) < 2 * r * ((r / 4) ^ 2 + q.2 ^ 2 + 1)
  have hz : (L - 1) ^ 2 ≤ q.2 ^ 2 := by nlinarith
  have key : r ^ 2 + L ^ 2 + 1 < 4 * ((r / 4) ^ 2 + q.2 ^ 2 + 1) := by
    nlinarith [mul_le_mul hr' hr' hr.le (by norm_num : (0 : ℝ) ≤ 1 / 16)]
  nlinarith [mul_lt_mul_of_pos_left key hr]

/-- A mover beyond twice the radius of the strand that rests is outside it. -/
theorem cylinderModulus_rest_lt (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : 2 ≤ L)
    (h1 : q.1 ∈ Icc (2 * r) 2) (h2 : q.2 ∈ Icc (-(L + 1 / 2)) 1) :
    cylinderModulus (r, -L) < cylinderModulus q := by
  rw [cylinderModulus, cylinderModulus, div_lt_div_iff₀ (by positivity) (by positivity)]
  show 2 * r * _ < 2 * q.1 * (r ^ 2 + (-L) ^ 2 + 1)
  have hsq : q.2 ^ 2 ≤ (L + 1 / 2) ^ 2 := sq_le_sq' h2.1 (by linarith [h2.2])
  have key : (L + 1 / 2) ^ 2 + 1 < 2 * (r ^ 2 + L ^ 2 + 1 - 2 * r) := by
    nlinarith [sq_nonneg r]
  have k1 : r * q.1 ^ 2 ≤ 2 * r * q.1 := by
    nlinarith [mul_nonneg hr.le (mul_nonneg (sub_nonneg.2 h1.2) (by linarith [h1.1] : 0 ≤ q.1))]
  nlinarith [mul_lt_mul_of_pos_left key hr, mul_le_mul_of_nonneg_left hsq hr.le,
    mul_le_mul_of_nonneg_right h1.1 (by nlinarith : 0 ≤ r ^ 2 + L ^ 2 + 1 - 2 * r)]

/-- The lowest points have the larger ratio. -/
theorem cylinderRatio_rest_lt (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : 2 ≤ L)
    (h : q.2 = -(L + 1 / 2)) : cylinderRatio (r, -L) < cylinderRatio q := by
  simp only [cylinderRatio, h]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have h256 : r ^ 2 ≤ 1 / 256 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg q.1) (by linarith : (0 : ℝ) ≤ L),
    mul_le_mul_of_nonneg_right h256 (by linarith : (0 : ℝ) ≤ L + 1 / 2)]

/-- The highest points of rest, out to the half, have the smaller ratio. -/
theorem cylinderRatio_lt_rest (hL : 2 ≤ L) (h : q.2 = -(L - 1)) (h0 : 0 < q.1)
    (h1 : q.1 ≤ 1 / 2) : cylinderRatio q < cylinderRatio (r, -L) := by
  simp only [cylinderRatio, h]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul h1 h1 h0.le (by norm_num), sq_nonneg r,
    mul_nonneg (sq_nonneg r) (sub_nonneg.2 (hL.trans' one_le_two))]

/-- The angle of a mover, located in the phases in which it passes the other strand. -/
theorem exists_phase_angle {g : ℝ → ℝ × ℝ} {r L : ℝ} {N i : ℕ} (hi : i < N)
    (hg : ContDiff ℝ ∞ g) (hper : Periodic g 1) (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : 2 ≤ L)
    (hpos : ∀ t, 0 < (g t).1) (hne : ∀ t, g t ≠ (1, 0))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ handleKnot N i 0 ∨ handleKnot N i 12 ≤ t →
      g t = (r / 4, -(L - 1)))
    (hreg : ∀ k < 12, ∀ t ∈ Icc (handleKnot N i k) (handleKnot N i (k + 1)),
      g t ∈ handleRegion r L k) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Periodic φ 1 ∧ (∀ t, IsCylinderAngle (g t) (φ t)) ∧
      (∀ t ∈ Icc 0 (handleKnot N i 2), φ t ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (handleKnot N i 4) (handleKnot N i 9), φ t ∈ Ioo (2 : ℝ) 3) ∧
      ∀ t ∈ Icc (handleKnot N i 11) 1, φ t ∈ Ioo (0 : ℝ) 1 := by
  set T := handleKnot N i
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hT : StrictMono T := fun k l hkl => by
    simp only [T, handleKnot]; gcongr
  have hT0 : 0 < T 0 := by simp only [T, handleKnot]; positivity
  have hT1 : T 12 < 1 := by
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    simp only [T, handleKnot]; rw [div_lt_one hN]; norm_num; linarith
  have hzb : -(L - 1) < 0 := by linarith
  have hrest0 := hrest 0 ⟨le_rfl, zero_le_one⟩ (.inl hT0.le)
  obtain ⟨φ₀, hφ₀, hφ₀'⟩ := exists_cylinderAngle_of_neg (p := g 0) (by rw [hrest0]; exact hzb)
  obtain ⟨φ, w, hφ, hφ0, hang, hw⟩ := exists_cylinderAngle hg hper hpos hne hφ₀'
  have hc : ∀ a b, ContinuousOn φ (Icc a b) := fun a b => hφ.continuous.continuousOn
  have hneg : ∀ {t}, (g t).2 < 0 → ∀ k : ℤ, φ t ≠ k := fun hz k =>
    (hang _).ne_intCast (hpos _) (hne _) fun e => absurd e hz.ne
  have hne' : ∀ {t} (k : ℤ), ((g t).2 = 0 → if Even k then (g t).1 < 1 else 1 < (g t).1) →
      φ t ≠ k := fun {t} k hk => (hang t).ne_intCast (hpos t) (hne t) hk
  -- below the plane the angle stays in one half turn
  have hlow : ∀ {a b s : ℝ} (m : ℤ), (∀ t ∈ Icc a b, (g t).2 < 0) → s ∈ Icc a b →
      φ s ∈ Ioo (m : ℝ) (m + 1) → ∀ t ∈ Icc a b, φ t ∈ Ioo (m : ℝ) (m + 1) :=
    fun {a b s} m hz hs h t ht => mem_Ioo_of_avoids (hc a b)
      (fun v hv => ⟨hneg (hz v hv) m, by exact_mod_cast hneg (hz v hv) (m + 1)⟩) hs h ht
  have hz : ∀ k < 12, k ≠ 2 → k ≠ 3 → k ≠ 9 → k ≠ 10 → ∀ t ∈ Icc (T k) (T (k + 1)),
      (g t).2 < 0 := fun k hk h2 h3 h9 h10 t ht => by
    have := hreg k hk t ht
    interval_cases k <;> simp [handleRegion] at this ⊢ <;>
      first | omega | linarith [this.2.2.1] | linarith [this.2.2]
  have hTT : ∀ {k l : ℕ}, k ≤ l → T k ≤ T l := fun h => hT.monotone h
  -- the lift in the phases
  have p01 : ∀ t ∈ Icc (0 : ℝ) (T 2), φ t ∈ Ioo (0 : ℝ) 1 := by
    have := hlow (a := 0) (b := T 2) (s := 0) 0 (fun t ht => ?_) ⟨le_rfl, hT0.le.trans (hTT
      (Nat.zero_le 2))⟩ (by simpa [hφ0] using hφ₀)
    · simpa using this
    rcases le_or_gt t (T 0) with e | e
    · rw [hrest t ⟨ht.1, by linarith [hTT (Nat.zero_le 12)]⟩ (.inl e)]; exact hzb
    · rcases le_or_gt t (T 1) with e' | e'
      · exact hz 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
          ⟨e.le, e'⟩
      · exact hz 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
          ⟨e'.le, ht.2⟩
  have s2 := hreg 2 (by norm_num)
  have s3 := hreg 3 (by norm_num)
  have s9 := hreg 9 (by norm_num)
  have s10 := hreg 10 (by norm_num)
  have heven : ∀ k : ℤ, ∀ {t}, ((g t).2 = 0 → (g t).1 < 1) → φ t ≠ 2 * k := fun k {t} h => by
    exact_mod_cast hne' (2 * k) (by simpa using h)
  have hodd : ∀ k : ℤ, ∀ {t}, (g t).1 = 2 → φ t ≠ 2 * k + 1 := fun k {t} h => by
    exact_mod_cast hne' (2 * k + 1) (fun _ => by simp [h])
  have p2 : ∀ t ∈ Icc (T 2) (T 3), φ t ∈ Ioo (0 : ℝ) 2 := fun t ht =>
    mem_Ioo_of_avoids (hc _ _) (fun v hv => ⟨by simpa using heven 0 (s2 v hv).2.2.1,
      by simpa using heven 1 (s2 v hv).2.2.1⟩) ⟨le_rfl, hTT (by norm_num)⟩
      (Ioo_subset_Ioo_right one_le_two (p01 _ ⟨hT0.le.trans (hTT (by norm_num)), le_rfl⟩)) ht
  have e3 : φ (T 3) ∈ Ioo (1 : ℝ) 3 := by
    obtain ⟨h1, h2⟩ := p2 _ ⟨hTT (by norm_num), le_rfl⟩
    have hp := (s2 _ ⟨hTT (by norm_num), le_rfl⟩).2.2.2.1 (s3 _ ⟨le_rfl, hTT (by norm_num)⟩).1
    refine ⟨lt_of_not_ge fun e => ?_, by linarith⟩
    exact ((hang _).sin_neg hp).not_ge (sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [pi_pos]))
  have p3 : ∀ t ∈ Icc (T 3) (T 4), φ t ∈ Ioo (1 : ℝ) 3 := fun t ht =>
    mem_Ioo_of_avoids (hc _ _) (fun v hv => ⟨by simpa using hodd 0 (s3 v hv).1, by
      have := hodd 1 (s3 v hv).1; norm_num at this; exact this⟩) ⟨le_rfl, hTT (by norm_num)⟩ e3 ht
  have hmid : ∀ t ∈ Icc (T 4) (T 9), (g t).2 < 0 := fun t ht => by
    obtain ⟨k, hk, hkt⟩ := exists_mem_Icc_knot (T := fun k => T (4 + k)) ht.1 5 (by norm_num) ht.2
    exact hz (4 + k) (by omega) (by omega) (by omega) (by omega) (by omega) t hkt
  have e4 : φ (T 4) ∈ Ioo (2 : ℝ) 3 := by
    obtain ⟨h1, h2⟩ := p3 _ ⟨hTT (by norm_num), le_rfl⟩
    refine ⟨lt_of_not_ge fun e => ?_, h2⟩
    refine ((hang _).sin_pos (hmid _ ⟨le_rfl, hTT (by norm_num)⟩)).not_ge ?_
    rw [show π * φ (T 4) = π * (φ (T 4) - 2) + 2 * π by ring, sin_add_two_pi]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have p4 : ∀ t ∈ Icc (T 4) (T 9), φ t ∈ Ioo (2 : ℝ) 3 := by
    have := hlow (a := T 4) (b := T 9) (s := T 4) 2 hmid ⟨le_rfl, hTT (by norm_num)⟩
      (by norm_num; exact e4)
    norm_num at this
    exact fun t ht => this t ht.1 ht.2
  have p9 : ∀ t ∈ Icc (T 9) (T 10), φ t ∈ Ioo (1 : ℝ) 3 := fun t ht =>
    mem_Ioo_of_avoids (hc _ _) (fun v hv => ⟨by simpa using hodd 0 (s9 v hv).1, by
      have := hodd 1 (s9 v hv).1; norm_num at this; exact this⟩) ⟨le_rfl, hTT (by norm_num)⟩
      (Ioo_subset_Ioo_left one_le_two (p4 _ ⟨hTT (by norm_num), le_rfl⟩)) ht
  have e10 : φ (T 10) ∈ Ioo (0 : ℝ) 2 := by
    obtain ⟨h1, h2⟩ := p9 _ ⟨hTT (by norm_num), le_rfl⟩
    have hp := (s10 _ ⟨le_rfl, hTT (by norm_num)⟩).2.2.2.1 (s9 _ ⟨hTT (by norm_num), le_rfl⟩).1
    refine ⟨by linarith, lt_of_not_ge fun e => ?_⟩
    refine ((hang _).sin_neg hp).not_ge ?_
    rw [show π * φ (T 10) = π * (φ (T 10) - 2) + 2 * π by ring, sin_add_two_pi]
    exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  have p10 : ∀ t ∈ Icc (T 10) (T 11), φ t ∈ Ioo (0 : ℝ) 2 := fun t ht =>
    mem_Ioo_of_avoids (hc _ _) (fun v hv => ⟨by simpa using heven 0 (s10 v hv).2.2.1,
      by simpa using heven 1 (s10 v hv).2.2.1⟩) ⟨le_rfl, hTT (by norm_num)⟩ e10 ht
  have p11 : ∀ t ∈ Icc (T 11) 1, φ t ∈ Ioo (0 : ℝ) 1 := by
    have hzz : ∀ t ∈ Icc (T 11) 1, (g t).2 < 0 := fun t ht => by
      rcases le_or_gt (T 12) t with e | e
      · rw [hrest t ⟨(hT0.le.trans (hTT (Nat.zero_le 12))).trans e, ht.2⟩ (.inr e)]; exact hzb
      · exact hz 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
          ⟨ht.1, e.le⟩
    have hle : T 11 ≤ 1 := (hTT (by norm_num)).trans hT1.le
    obtain ⟨h1, h2⟩ := p10 _ ⟨hTT (by norm_num), le_rfl⟩
    have h3 : φ (T 11) < 1 := lt_of_not_ge fun e => by
      refine ((hang _).sin_pos (hzz _ ⟨le_rfl, hle⟩)).not_ge ?_
      rw [show π * φ (T 11) = π * (φ (T 11) - 2) + 2 * π by ring, sin_add_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    simpa using hlow (a := T 11) (b := 1) (s := T 11) 0 hzz ⟨le_rfl, hle⟩ (by simpa using ⟨h1, h3⟩)
  have hwz : w = 0 := by
    have h1 := p11 1 ⟨(hTT (by norm_num : 11 ≤ 12)).trans hT1.le, le_rfl⟩
    have h0 := p01 0 ⟨le_rfl, hT0.le.trans (hTT (Nat.zero_le 2))⟩
    rw [show (1 : ℝ) = 0 + 1 by norm_num, hw 0] at h1
    have e1 : ((2 * w : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h0.1, h1.2]
    have e2 : ((-1 : ℤ) : ℝ) < ((2 * w : ℤ) : ℝ) := by push_cast; linarith [h0.2, h1.1]
    have := Int.cast_lt.1 e1
    have := Int.cast_lt.1 e2
    omega
  have hφper : Periodic φ 1 := fun t => by simp [hw t, hwz]
  exact ⟨φ, hφ, hφper, hang, p01, p4, p11⟩

/-- The loop of a mover and a staircase through the times of the target. -/
theorem exists_handle_homotopy {g : ℝ → ℝ × ℝ} {r L : ℝ} {N i : ℕ} (hi : i < N)
    (hg : ContDiff ℝ ∞ g) (hper : Periodic g 1) (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : 2 ≤ L)
    (hpos : ∀ t, 0 < (g t).1) (hne : ∀ t, g t ≠ (1, 0))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ handleKnot N i 0 ∨ handleKnot N i 12 ≤ t →
      g t = (r / 4, -(L - 1)))
    (hreg : ∀ k < 12, ∀ t ∈ Icc (handleKnot N i k) (handleKnot N i (k + 1)),
      g t ∈ handleRegion r L k) :
    ∃ (φ τ : ℝ → ℝ) (φa : ℝ), ContDiff ℝ ∞ φ ∧ Periodic φ 1 ∧ ContDiff ℝ ∞ τ ∧
      (∀ t, τ (t + 1) = τ t + 1) ∧ IsCylinderAngle (r, -L) φa ∧
      (∀ t, IsCylinderAngle (g t) (φ t)) ∧
      ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
        (1 - u) * (φ t - φa) + u * (HandleTarget.lift 1 (τ t) - HandleTarget.lift 0 (τ t)) = 2 * k →
        (1 - u) * (Real.log (cylinderModulus (g t)) - Real.log (cylinderModulus (r, -L))) +
          u * (Real.log (HandleTarget.modulus 1 (τ t)) -
            Real.log (HandleTarget.modulus 0 (τ t))) ≠ 0 := by
  obtain ⟨φ, hφ, hφper, hang, p01, p4, p11⟩ :=
    exists_phase_angle hi hg hper hr hr' hL hpos hne hrest hreg
  set T := handleKnot N i
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have hT : StrictMono T := fun k l hkl => by
    simp only [T, handleKnot]; gcongr
  have hT0 : 0 < T 0 := by simp only [T, handleKnot]; positivity
  have hT1 : T 12 < 1 := by
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    simp only [T, handleKnot]; rw [div_lt_one hN]; norm_num; linarith
  have hTT : ∀ {k l : ℕ}, k ≤ l → T k ≤ T l := fun h => hT.monotone h
  obtain ⟨φa, hφa01, hφa⟩ := exists_cylinderAngle_of_neg (p := (r, -L)) (by show -L < 0; linarith)
  -- the staircase
  let τ : ℝ → ℝ := fun t => (⌊t⌋ : ℝ) + stairs T targetKnot 12 (Int.fract t)
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_floor_add_stairs hT hT0 hT1 (by simp [targetKnot]; norm_num)
  have hτper : ∀ t, τ (t + 1) = τ t + 1 := fun t => by
    simp [τ, Int.fract_add_one]; ring
  refine ⟨φ, τ, φa, hφ, hφper, hτ, hτper, hφa, hang, fun t u hu k hk => ?_⟩
  -- reduce to the first turn
  have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have eφ : φ t = φ (Int.fract t) := by
    conv_lhs => rw [← Int.fract_add_floor t]
    simpa using hφper.int_mul ⌊t⌋ (Int.fract t)
  have eg : g t = g (Int.fract t) := by
    conv_lhs => rw [← Int.fract_add_floor t]
    simpa using hper.int_mul ⌊t⌋ (Int.fract t)
  have eT : ∀ {f : ℝ → ℝ}, Periodic f 1 → f (τ t) = f (stairs T targetKnot 12 (Int.fract t)) :=
    fun {f} hf => by
      have := hf.int_mul ⌊t⌋ (stairs T targetKnot 12 (Int.fract t))
      simpa [τ, add_comm] using this
  rw [eφ, eT (HandleTarget.lift_periodic 1), eT (HandleTarget.lift_periodic 0)] at hk
  rw [eg, eT (HandleTarget.modulus_periodic 1), eT (HandleTarget.modulus_periodic 0)]
  set v := Int.fract t
  set x := stairs T targetKnot 12 v with hx
  have hma : 0 < cylinderModulus (r, -L) := cylinderModulus_pos hr
  have hmb : 0 < cylinderModulus (g v) := cylinderModulus_pos (hpos v)
  have hm := fun i => HandleTarget.modulus_pos i x
  -- the mover inside, outside, or in a strip
  have hD : cylinderModulus (g v) < cylinderModulus (r, -L) →
      HandleTarget.modulus 1 x < HandleTarget.modulus 0 x →
      (1 - u) * (log (cylinderModulus (g v)) - log (cylinderModulus (r, -L))) +
        u * (log (HandleTarget.modulus 1 x) - log (HandleTarget.modulus 0 x)) ≠ 0 := fun h h' =>
    segment_ne_zero hu (.inl ⟨sub_neg.2 (log_lt_log hmb h),
      sub_neg.2 (log_lt_log (hm 1) h')⟩)
  have hU : cylinderModulus (r, -L) < cylinderModulus (g v) →
      HandleTarget.modulus 0 x < HandleTarget.modulus 1 x →
      (1 - u) * (log (cylinderModulus (g v)) - log (cylinderModulus (r, -L))) +
        u * (log (HandleTarget.modulus 1 x) - log (HandleTarget.modulus 0 x)) ≠ 0 := fun h h' =>
    segment_ne_zero hu (.inr ⟨sub_pos.2 (log_lt_log hma h),
      sub_pos.2 (log_lt_log (hm 0) h')⟩)
  have hS : ∀ m : ℤ, φ v - φa ∈ Ioo (2 * (m : ℝ)) (2 * m + 2) →
      HandleTarget.lift 1 x - HandleTarget.lift 0 x ∈ Ioo (2 * (m : ℝ)) (2 * m + 2) → False :=
    fun m h h' => segment_ne_two_mul hu m h h' k hk
  have hua : (r, -L).2 < 0 := by show -L < 0; linarith
  have hangv := hang v
  have hangv2 : IsCylinderAngle (g v) (φ v - 2) := by
    have := hangv.add_two_mul (-1)
    norm_num [sub_eq_add_neg] at this ⊢
    exact this
  obtain ⟨ha0, ha1⟩ := hφa01
  rcases le_or_gt v (T 0) with e0 | e0
  · have hgv := hrest v hfr (.inl e0)
    refine hD (cylinderModulus_lt_rest hr hr' hL (by rw [hgv]) (by rw [hgv]))
      (HandleTarget.modulus_lt_near 1 ?_)
    rw [hx, stairs_of_le hT e0]; norm_num [targetKnot, abs_lt]
  rcases le_or_gt (T 12) v with e12 | e12
  · have hgv := hrest v hfr (.inr e12)
    refine hD (cylinderModulus_lt_rest hr hr' hL (by rw [hgv]) (by rw [hgv]))
      (HandleTarget.modulus_lt_near 3 ?_)
    rw [hx, stairs_of_ge hT e12]; norm_num [targetKnot, abs_lt]
  obtain ⟨l, hl, hlv⟩ := exists_mem_Icc_knot e0.le 12 (by norm_num) e12.le
  have hxl := stairs_mem_Icc hT monotone_targetKnot hl hlv (K := targetKnot)
  rw [← hx] at hxl
  have hgl := hreg l hl v hlv
  interval_cases l <;> norm_num [targetKnot] at hxl <;> simp only [handleRegion] at hgl
  · exact hD (cylinderModulus_lt_rest hr hr' hL hgl.1 hgl.2.2)
      (HandleTarget.modulus_lt_near 1 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨h1, h2⟩ := p01 v ⟨hfr.1, hlv.2⟩
    have hz' : (g v).2 < 0 := by rw [hgl.1]; linarith
    have := hφa.lt_of_ratio_lt hangv hua hz' (abs_lt.2 ⟨by linarith, by linarith⟩)
      (cylinderRatio_rest_lt hr hr' hL hgl.1)
    have := HandleTarget.lift_sub_mem_back (x := x) (abs_le.2 ⟨by linarith, by linarith⟩)
    exact (hS (-1) ⟨by push_cast; linarith, by push_cast; linarith⟩ (by simpa using this)).elim
  · exact hU (cylinderModulus_rest_lt hr hr' hL hgl.1 hgl.2.1)
      (HandleTarget.modulus_gt_near 1 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · exact hU (cylinderModulus_rest_lt hr hr' hL ⟨by linarith [hgl.1], hgl.1.le⟩ hgl.2)
      (HandleTarget.modulus_gt_near 1 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · exact hU (cylinderModulus_rest_lt hr hr' hL hgl.1 hgl.2.1)
      (HandleTarget.modulus_gt_near 1 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨h1, h2⟩ := p4 v ⟨(hTT (by norm_num)).trans hlv.1, hlv.2.trans (hTT (by norm_num))⟩
    have hz' : (g v).2 < 0 := by rw [hgl.1]; linarith
    have := hφa.lt_of_ratio_lt hangv2 hua hz' (abs_lt.2 ⟨by linarith, by linarith⟩)
      (cylinderRatio_rest_lt hr hr' hL hgl.1)
    have := HandleTarget.lift_sub_mem_mid 2 (x := x)
      (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
    exact (hS 0 ⟨by push_cast; linarith, by push_cast; linarith⟩ (by simpa using this)).elim
  · exact hD (cylinderModulus_lt_rest hr hr' hL hgl.1 hgl.2.2)
      (HandleTarget.modulus_lt_near 2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨h1, h2⟩ := p4 v ⟨(hTT (by norm_num)).trans hlv.1, hlv.2.trans (hTT (by norm_num))⟩
    have hz' : (g v).2 < 0 := by rw [hgl.1]; linarith
    have := hangv2.lt_of_ratio_lt hφa hz' hua (abs_lt.2 ⟨by linarith, by linarith⟩)
      (cylinderRatio_lt_rest hL hgl.1 (hpos v) hgl.2.2)
    have := HandleTarget.lift_sub_mem_on (x := x) (abs_le.2 ⟨by linarith, by linarith⟩)
    exact (hS 1 ⟨by push_cast; linarith, by push_cast; linarith⟩ (by norm_num; exact this)).elim
  · exact hU (cylinderModulus_rest_lt hr hr' hL hgl.1 hgl.2.1)
      (HandleTarget.modulus_gt_near 2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · exact hU (cylinderModulus_rest_lt hr hr' hL ⟨by linarith [hgl.1], hgl.1.le⟩ hgl.2)
      (HandleTarget.modulus_gt_near 2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · exact hU (cylinderModulus_rest_lt hr hr' hL hgl.1 hgl.2.1)
      (HandleTarget.modulus_gt_near 2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨h1, h2⟩ := p11 v ⟨hlv.1, hfr.2⟩
    have hz' : (g v).2 < 0 := by rw [hgl.1]; linarith
    have := hangv.lt_of_ratio_lt hφa hz' hua (abs_lt.2 ⟨by linarith, by linarith⟩)
      (cylinderRatio_lt_rest hL hgl.1 (hpos v) hgl.2.2)
    have := HandleTarget.lift_sub_mem_mid 3 (x := x)
      (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
    exact (hS 0 ⟨by push_cast; linarith, by push_cast; linarith⟩ (by simpa using this)).elim

end BraidSchedule

end Canon

end
