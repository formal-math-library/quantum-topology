/-
A homeomorphism of three-space that carries a planar wedge of circles to kites.
-/
import Canon.Lemmas.Manifold3.PlanarWedgeTame
import Canon.Manifold3.WaldhausenSphere
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Order.Monotone.Odd

/-!
# Circles and kites, smoothly off the circles

The homeomorphism of `Canon.Lemmas.Manifold3.PlanarWedgeTame` that carries the circles
`x² + y² = 2ax` of the plane `z = 0` to kites has the second coordinate
`y |y| (x² + y²) / (x² + y² + |x² - y²|)`.  It is not smooth where `y = 0` and where `|x| = |y|`.
Here the absolute values are replaced by smooth functions that agree with them on the circles, so
that the map is smooth off the circles, and still carries them to the kites.

## Main result

* `Manifold3.IsPlanarCircleWedge.exists_homeomorph_kites`: a homeomorphism of space, smooth with
  invertible derivative off a wedge of round circles in a plane, carries the wedge onto a
  polyhedron.
-/

open Set Geometry Filter Topology
open scoped ContDiff

noncomputable section

namespace PlanarWedge

/-- The flat function increases more slowly than the identity. -/
theorem monotone_sub_expNegInvGlue : Monotone fun t : ℝ => t - expNegInvGlue t := by
  have hd : ∀ t : ℝ, HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := fun t => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  have hd' : ∀ t : ℝ, HasDerivAt (fun t => t - expNegInvGlue t)
      (1 - t⁻¹ ^ 2 * expNegInvGlue t) t := fun t => (hasDerivAt_id t).sub (hd t)
  refine monotone_of_deriv_nonneg (fun t => (hd' t).differentiableAt) fun t => ?_
  rw [(hd' t).deriv, sub_nonneg]
  rcases le_or_gt t 0 with ht | ht
  · simp [expNegInvGlue.zero_of_nonpos ht]
  · have hs : 0 < t⁻¹ := inv_pos.2 ht
    have h1 := Real.quadratic_le_exp_of_nonneg (half_pos hs).le
    have h2 : t⁻¹ ≤ Real.exp (t⁻¹ / 2) := by nlinarith [sq_nonneg (t⁻¹ - 2)]
    have h3 : t⁻¹ ^ 2 ≤ Real.exp t⁻¹ := by
      calc t⁻¹ ^ 2 ≤ Real.exp (t⁻¹ / 2) ^ 2 := by gcongr
        _ = Real.exp t⁻¹ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [expNegInvGlue, if_neg ht.not_ge, Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ h3 (Real.exp_pos _).le

/-- The number `y`, raised a little where it is smaller than `u`. -/
def soft (u y : ℝ) : ℝ := y + u * expNegInvGlue (1 - y / u)

theorem soft_of_le {u y : ℝ} (hu : 0 ≤ u) (h : u ≤ y) : soft u y = y := by
  rcases hu.eq_or_lt with rfl | hu
  · simp [soft]
  · rw [soft, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ((one_le_div hu).2 h)), mul_zero, add_zero]

theorem le_soft {u : ℝ} (hu : 0 ≤ u) (y : ℝ) : y ≤ soft u y :=
  le_add_of_nonneg_right (mul_nonneg hu (expNegInvGlue.nonneg _))

theorem soft_pos {u y : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ y) (h : 0 < u ∨ 0 < y) : 0 < soft u y := by
  rcases hy.eq_or_lt with rfl | hy
  · have hu : 0 < u := h.resolve_right (lt_irrefl _)
    simpa [soft, hu] using expNegInvGlue.pos_of_pos one_pos
  · exact hy.trans_le (le_soft hu y)

theorem monotone_soft {u : ℝ} (hu : 0 ≤ u) : Monotone (soft u) := fun y y' h => by
  rcases hu.eq_or_lt with rfl | hu
  · simpa [soft] using h
  · have h1 := monotone_sub_expNegInvGlue
      (sub_le_sub_left (div_le_div_of_nonneg_right h hu.le) 1 : 1 - y' / u ≤ 1 - y / u)
    have h2 := mul_le_mul_of_nonneg_left h1 hu.le
    simp only [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at h2
    simp only [soft]
    linarith

/-- What is added decreases. -/
theorem soft_sub_le {u y y' : ℝ} (hu : 0 ≤ u) (h : y ≤ y') : soft u y' - y' ≤ soft u y - y := by
  simp only [soft, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone
    (sub_le_sub_left (div_le_div_of_nonneg_right h hu) 1)) hu

/-- A number below `u` stays below `u`. -/
theorem soft_lt {u y : ℝ} (h : y < u) (hy : 0 ≤ y) : soft u y < u := by
  have hu : 0 < u := hy.trans_lt h
  have ht : 0 < 1 - y / u := sub_pos.2 ((div_lt_one hu).2 h)
  have h1 : expNegInvGlue (1 - y / u) < 1 - y / u := by
    rw [expNegInvGlue, if_neg ht.not_ge, Real.exp_neg]
    refine inv_lt_of_inv_lt₀ ht ?_
    linarith [Real.add_one_lt_exp (inv_pos.2 ht).ne']
  have h2 := mul_lt_mul_of_pos_left h1 hu
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at h2
  simp only [soft]
  linarith

/-- The distance, raised a little near zero, changes no faster than the distance itself. -/
theorem sqrt_soft_le {v : ℝ} (hv : 0 ≤ v) (s t : ℝ) :
    √(soft v (t ^ 2)) ≤ √(soft v (s ^ 2)) + |t - s| := by
  have hs : 0 ≤ soft v (s ^ 2) := (sq_nonneg s).trans (le_soft hv _)
  have h1 : |s| ≤ √(soft v (s ^ 2)) := Real.abs_le_sqrt (le_soft hv _)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hs, sq_abs]
  rcases le_total (t ^ 2) (s ^ 2) with h | h
  · have := monotone_soft hv h
    have : 0 ≤ 2 * √(soft v (s ^ 2)) * |t - s| := by positivity
    nlinarith [sq_nonneg (t - s)]
  · have h2 := soft_sub_le hv h
    have h3 : s * (t - s) ≤ √(soft v (s ^ 2)) * |t - s| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (by gcongr))
    nlinarith

/-- The denominator of `kink`. -/
def kinkDen (X u v y : ℝ) : ℝ := X + soft u (y ^ 2) + √(soft v ((X - soft u (y ^ 2)) ^ 2))

/-- A smooth odd function of `y` in place of `y |y| / (X + y² + |X - y²|)`. -/
def kink (X u v y : ℝ) : ℝ := y * (√(soft u (y ^ 2)) / kinkDen X u v y)

theorem two_soft_le_kinkDen {X v : ℝ} (hv : 0 ≤ v) (u y : ℝ) :
    2 * soft u (y ^ 2) ≤ kinkDen X u v y := by
  have h := (neg_le_abs (X - soft u (y ^ 2))).trans (Real.abs_le_sqrt (le_soft hv _))
  rw [kinkDen]
  linarith

theorem kink_neg (X u v y : ℝ) : kink X u v (-y) = -kink X u v y := by
  simp [kink, kinkDen]

theorem kink_nonneg {X u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) : 0 ≤ kink X u v y := by
  have h := (sq_nonneg y).trans (le_soft hu _)
  exact mul_nonneg hy (div_nonneg (Real.sqrt_nonneg _)
    ((mul_nonneg two_pos.le h).trans (two_soft_le_kinkDen hv u y)))

theorem kink_pos {X u v y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 < y) : 0 < kink X u v y := by
  have h := soft_pos hu (sq_nonneg y) (Or.inr (by positivity))
  exact mul_pos hy (div_pos (Real.sqrt_pos.2 h)
    ((mul_pos two_pos h).trans_le (two_soft_le_kinkDen hv u y)))

theorem monotone_kink {X u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Monotone (kink X u v) := by
  refine monotone_of_odd_of_monotoneOn_nonneg (kink_neg X u v) fun y (hy : 0 ≤ y) y' _ h => ?_
  rcases hy.eq_or_lt with rfl | hy0
  · simpa [kink] using kink_nonneg hu hv h
  have hy' : 0 < y' := hy0.trans_le h
  have hsq : y ^ 2 ≤ y' ^ 2 := pow_le_pow_left₀ hy h 2
  have hb := soft_pos hu (sq_nonneg y) (Or.inr (by positivity))
  have hb' := soft_pos hu (sq_nonneg y') (Or.inr (by positivity))
  have hbb' := monotone_soft hu hsq
  have hk := soft_sub_le hu hsq
  have hk0 := le_soft hu (y ^ 2)
  have hD := two_soft_le_kinkDen (X := X) hv u y
  have hD' := two_soft_le_kinkDen (X := X) hv u y'
  have hl := sqrt_soft_le hv (X - soft u (y ^ 2)) (X - soft u (y' ^ 2))
  rw [show X - soft u (y' ^ 2) - (X - soft u (y ^ 2)) = -(soft u (y' ^ 2) - soft u (y ^ 2)) by ring,
    abs_neg, abs_of_nonneg (sub_nonneg.2 hbb')] at hl
  have hDD' : kinkDen X u v y' ≤ kinkDen X u v y + 2 * (soft u (y' ^ 2) - soft u (y ^ 2)) := by
    simp only [kinkDen]
    linarith
  have hr := Real.sq_sqrt hb.le
  have hr' := Real.sq_sqrt hb'.le
  have hr0 := Real.sqrt_pos.2 hb
  have hr0' := Real.sqrt_pos.2 hb'
  have hM : y * √(soft u (y' ^ 2)) ≤ y' * √(soft u (y ^ 2)) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, hr, hr']
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg y),
      mul_le_mul_of_nonneg_right hsq (sub_nonneg.2 hk0)]
  have hD0 : 0 < kinkDen X u v y := (mul_pos two_pos hb).trans_le hD
  have hD0' : 0 < kinkDen X u v y' := (mul_pos two_pos hb').trans_le hD'
  have h3 : soft u (y ^ 2) * kinkDen X u v y' ≤ soft u (y' ^ 2) * kinkDen X u v y := by
    nlinarith [mul_le_mul_of_nonneg_left hDD' hb.le,
      mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hbb')]
  rw [kink, kink, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hD0 hD0']
  refine le_of_mul_le_mul_left ?_ hr0
  calc √(soft u (y ^ 2)) * (y * √(soft u (y ^ 2)) * kinkDen X u v y')
      = y * (√(soft u (y ^ 2)) ^ 2 * kinkDen X u v y') := by ring
    _ ≤ y * (√(soft u (y' ^ 2)) ^ 2 * kinkDen X u v y) := by
      rw [hr, hr']
      exact mul_le_mul_of_nonneg_left h3 hy
    _ = y * √(soft u (y' ^ 2)) * (√(soft u (y' ^ 2)) * kinkDen X u v y) := by ring
    _ ≤ y' * √(soft u (y ^ 2)) * (√(soft u (y' ^ 2)) * kinkDen X u v y) := by gcongr
    _ = √(soft u (y ^ 2)) * (y' * √(soft u (y' ^ 2)) * kinkDen X u v y) := by ring

/-- The function is bounded. -/
theorem abs_kink_le {X u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (y : ℝ) : |kink X u v y| ≤ 1 := by
  have hb := (sq_nonneg y).trans (le_soft hu (y ^ 2))
  have hD := two_soft_le_kinkDen (X := X) hv u y
  have hD0 : 0 ≤ kinkDen X u v y := (mul_nonneg two_pos.le hb).trans hD
  have hy : |y| ≤ √(soft u (y ^ 2)) := Real.abs_le_sqrt (le_soft hu _)
  rw [kink, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hD0,
    ← mul_div_assoc]
  refine div_le_one_of_le₀ ?_ hD0
  calc |y| * √(soft u (y ^ 2)) ≤ √(soft u (y ^ 2)) * √(soft u (y ^ 2)) := by gcongr
    _ = soft u (y ^ 2) := Real.mul_self_sqrt hb
    _ ≤ kinkDen X u v y := by linarith

/-- A product that vanishes only if `z` and one of the numbers vanish, and that is small where one
of them is. -/
def gate {g : ℕ} (t : Fin g → ℝ) (z : ℝ) : ℝ := ∏ i, (t i ^ 2 + z ^ 2) / (1 + (t i ^ 2 + z ^ 2))

theorem gate_nonneg {g : ℕ} (t : Fin g → ℝ) (z : ℝ) : 0 ≤ gate t z :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem gate_eq_zero {g : ℕ} {t : Fin g → ℝ} {z : ℝ} (h : gate t z = 0) : z = 0 ∧ ∃ i, t i = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
  have h1 := (div_eq_zero_iff.1 hi).resolve_right (by positivity)
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h1
  exact ⟨by simpa using h1.2, i, by simpa using h1.1⟩

theorem gate_le {g : ℕ} (t : Fin g → ℝ) (i : Fin g) : gate t 0 ≤ t i ^ 2 / (1 + t i ^ 2) := by
  have h : ∀ j, (t j ^ 2 + 0 ^ 2) / (1 + (t j ^ 2 + 0 ^ 2)) ≤ 1 := fun j =>
    div_le_one_of_le₀ (by linarith) (by positivity)
  rw [gate, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine (mul_le_of_le_one_right (by positivity)
    (Finset.prod_le_one (fun _ _ => by positivity) fun j _ => h j)).trans_eq (by simp)

theorem gate_le_sq {g : ℕ} (t : Fin g → ℝ) (i : Fin g) : gate t 0 ≤ t i ^ 2 :=
  (gate_le t i).trans (div_le_self (sq_nonneg _) (by linarith [sq_nonneg (t i)]))

theorem gate_le_abs {g : ℕ} (t : Fin g → ℝ) (i : Fin g) : gate t 0 ≤ |t i| := by
  refine (gate_le t i).trans ?_
  rw [div_le_iff₀ (by positivity), ← sq_abs]
  nlinarith [abs_nonneg (t i), sq_nonneg (|t i| - 1),
    mul_nonneg (abs_nonneg (t i)) (sq_nonneg (t i))]

theorem contDiff_gate {g : ℕ} {t : Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}
    (ht : ∀ i, ContDiff ℝ ∞ (t i)) : ContDiff ℝ ∞ fun x => gate (fun i => t i x) (x 2) := by
  have h2 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2 ^ 2 := by fun_prop
  exact contDiff_prod fun i _ => (((ht i).pow 2).add h2).div
    (contDiff_const.add (((ht i).pow 2).add h2)) fun x => by positivity

theorem continuous_soft {X : Type*} [TopologicalSpace X] {u y : X → ℝ} (hu : Continuous u)
    (hy : Continuous y) : Continuous fun x => soft (u x) (y x) := by
  refine hy.add (continuous_iff_continuousAt.2 fun x => ?_)
  by_cases h : u x = 0
  · have h1 : ∀ t, ‖expNegInvGlue t‖ ≤ 1 := fun t => by
      rw [Real.norm_of_nonneg (expNegInvGlue.nonneg t), expNegInvGlue]
      split_ifs with ht
      · exact zero_le_one
      · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 ht).le))
    rw [ContinuousAt, h, zero_mul]
    refine squeeze_zero_norm (a := fun x => ‖u x‖) (fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h1 _)
    · simpa [h] using hu.norm.tendsto x
  · exact hu.continuousAt.mul (expNegInvGlue.contDiff (n := 0).continuous.continuousAt.comp
      (continuousAt_const.sub (hy.continuousAt.div hu.continuousAt h)))

theorem contDiffAt_soft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u y : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ ∞ u x) (hy : ContDiffAt ℝ ∞ y x) (h0 : ∀ x, 0 ≤ u x)
    (h : 0 < u x ∨ 0 < y x) : ContDiffAt ℝ ∞ (fun x => soft (u x) (y x)) x := by
  rcases (h0 x).eq_or_lt with hx | hx
  · refine hy.congr_of_eventuallyEq ?_
    have h1 : u x < y x := hx ▸ h.resolve_left (hx ▸ lt_irrefl _)
    filter_upwards [hu.continuousAt.eventually_lt hy.continuousAt h1] with x hx
    exact soft_of_le (h0 x) hx.le
  · exact hy.add (hu.mul (expNegInvGlue.contDiff.contDiffAt.comp x
      (contDiffAt_const.sub (hy.div hu hx.ne'))))

variable {g : ℕ} (a : Fin g → ℝ)

/-- Zero where a circle meets the first axis. -/
def axisGate (x : EuclideanSpace ℝ (Fin 3)) : ℝ := gate (fun i => x 0 * (2 * a i - x 0)) (x 2)

/-- Zero above and below the centres of the circles. -/
def centreGate (x : EuclideanSpace ℝ (Fin 3)) : ℝ := gate (fun i => x 0 * (x 0 - a i)) (x 2)

/-- The bounded factor of the new second coordinate. -/
def kiteFactor (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kink (x 0 ^ 2) (axisGate a x) (centreGate a x) (x 1)

/-- The new second coordinate. -/
def smoothHeight (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  kiteFactor a x * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

variable {a}

/-- On the circles the second coordinate is that of the map to the kites. -/
theorem smoothHeight_eq {x : EuclideanSpace ℝ (Fin 3)} (h2 : x 2 = 0) {i : Fin g}
    (hi : x 0 ^ 2 + x 1 ^ 2 = 2 * a i * x 0) : smoothHeight a x = kiteHeight (x 0) (x 1) := by
  have h1 : soft (axisGate a x) (x 1 ^ 2) = x 1 ^ 2 := by
    refine soft_of_le (gate_nonneg _ _) ?_
    rw [axisGate, h2]
    refine (gate_le_abs _ i).trans_eq ?_
    rw [show x 0 * (2 * a i - x 0) = x 1 ^ 2 by linarith, abs_of_nonneg (sq_nonneg _)]
  have h3 : soft (centreGate a x) ((x 0 ^ 2 - x 1 ^ 2) ^ 2) = (x 0 ^ 2 - x 1 ^ 2) ^ 2 := by
    refine soft_of_le (gate_nonneg _ _) ?_
    rw [centreGate, h2]
    refine (gate_le_sq _ i).trans ?_
    rw [show x 0 ^ 2 - x 1 ^ 2 = 2 * (x 0 * (x 0 - a i)) by linarith]
    nlinarith [sq_nonneg (x 0 * (x 0 - a i))]
  have h4 : x 0 ^ 2 + x 1 ^ 2 + |x 0 ^ 2 - x 1 ^ 2| = 2 * max (x 0 ^ 2) (x 1 ^ 2) := by
    rcases le_total (x 0 ^ 2) (x 1 ^ 2) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  rw [smoothHeight, kiteFactor, kink, kinkDen, h1, h3, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, h4,
    h2, kiteHeight]
  ring

/-- The two numbers to which a little is added are positive off the circles. -/
theorem gates_pos {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = 0 → ∀ i, x 0 ^ 2 + x 1 ^ 2 ≠ 2 * a i * x 0) :
    (0 < axisGate a x ∨ 0 < x 1 ^ 2) ∧
      (0 < centreGate a x ∨ 0 < (x 0 ^ 2 - soft (axisGate a x) (x 1 ^ 2)) ^ 2) := by
  have h1 : 0 < axisGate a x ∨ 0 < x 1 ^ 2 := by
    by_contra! h
    obtain ⟨h2, i, hi⟩ := gate_eq_zero (h.1.antisymm (gate_nonneg _ _))
    refine hx h2 i ?_
    rw [h.2.antisymm (sq_nonneg _)]
    linarith
  refine ⟨h1, ?_⟩
  by_contra! h
  obtain ⟨h2, i, hi⟩ := gate_eq_zero (h.1.antisymm (gate_nonneg _ _))
  have hg : 0 ≤ axisGate a x := gate_nonneg _ _
  have hb := soft_pos hg (sq_nonneg (x 1)) h1
  have he : x 0 ^ 2 = soft (axisGate a x) (x 1 ^ 2) :=
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.2.antisymm (sq_nonneg _)))
  have h0 : x 0 ≠ 0 := fun h0 => by
    rw [h0] at he
    simp at he
    exact hb.ne he
  have hai : x 0 = a i := sub_eq_zero.1 ((mul_eq_zero.1 hi).resolve_left h0)
  rcases le_or_gt (axisGate a x) (x 1 ^ 2) with h3 | h3
  · rw [soft_of_le hg h3] at he
    refine hx h2 i ?_
    rw [← he, ← hai]
    ring
  · have h4 := soft_lt h3 (sq_nonneg _)
    have h5 : axisGate a x ≤ x 0 ^ 2 := by
      rw [axisGate, h2]
      refine (gate_le_abs _ i).trans_eq ?_
      rw [← hai, show x 0 * (2 * x 0 - x 0) = x 0 ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
    linarith

theorem kinkDen_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    0 < kinkDen (x 0 ^ 2) (axisGate a x) (centreGate a x) (x 1) := by
  have hg : 0 ≤ axisGate a x := gate_nonneg _ _
  have h1 := (sq_nonneg (x 1)).trans (le_soft hg _)
  have h2 := Real.sqrt_nonneg (soft (centreGate a x)
    ((x 0 ^ 2 - soft (axisGate a x) (x 1 ^ 2)) ^ 2))
  rw [kinkDen]
  by_contra! h
  have h0 : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0)]
  have h3 : ¬ (0 < axisGate a x ∨ 0 < x 1 ^ 2) := fun h3 => by
    linarith [soft_pos hg (sq_nonneg (x 1)) h3, sq_nonneg (x 0)]
  push Not at h3
  obtain ⟨h4, -⟩ := gate_eq_zero (h3.1.antisymm hg)
  refine hx ?_
  ext j
  fin_cases j
  · simpa using h0
  · simpa using h3.2.antisymm (sq_nonneg _)
  · simpa using h4

theorem continuous_smoothHeight : Continuous (smoothHeight a) := by
  have hx : ∀ i, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i => by fun_prop
  have h1 : Continuous (axisGate a) := (contDiff_gate fun i => by fun_prop).continuous
  have h2 : Continuous (centreGate a) := (contDiff_gate fun i => by fun_prop).continuous
  have hb := continuous_soft h1 ((hx 1).pow 2)
  have hc := continuous_soft h2 ((((hx 0).pow 2).sub hb).pow 2)
  have hN : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    fun_prop
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · have h : smoothHeight a 0 = 0 := by simp [smoothHeight]
    rw [ContinuousAt, h]
    refine squeeze_zero_norm (fun x => ?_) (by simpa using hN.tendsto 0)
    rw [smoothHeight, norm_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)]
    exact mul_le_of_le_one_left (by positivity) (abs_kink_le (gate_nonneg _ _) (gate_nonneg _ _) _)
  · exact ((hx 1).continuousAt.mul (hb.sqrt.continuousAt.div
      ((((hx 0).pow 2).add hb).add hc.sqrt).continuousAt (kinkDen_pos h0).ne')).mul hN.continuousAt

theorem strictMono_height {X u v Z : ℝ} (hX : 0 ≤ X) (hu : 0 ≤ u) (hv : 0 ≤ v) (hZ : 0 ≤ Z) :
    StrictMono fun y => kink X u v y * (X + y ^ 2 + Z) := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun y => by rw [kink_neg, neg_sq, neg_mul])
    fun y (hy : 0 ≤ y) y' _ h => ?_
  have hsq : y ^ 2 < y' ^ 2 := pow_lt_pow_left₀ h hy two_ne_zero
  calc kink X u v y * (X + y ^ 2 + Z) ≤ kink X u v y' * (X + y ^ 2 + Z) :=
        mul_le_mul_of_nonneg_right (monotone_kink hu hv h.le) (by positivity)
    _ < kink X u v y' * (X + y' ^ 2 + Z) :=
        mul_lt_mul_of_pos_left (by linarith) (kink_pos hu hv (hy.trans_lt h))

theorem smoothHeight_mk (x y z : ℝ) : smoothHeight a !₂[x, y, z] =
    kink (x ^ 2) (axisGate a !₂[x, 0, z]) (centreGate a !₂[x, 0, z]) y *
      (x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [smoothHeight, kiteFactor, axisGate, centreGate]

theorem surjective_height (x z : ℝ) : Function.Surjective fun y => smoothHeight a !₂[x, y, z] := by
  have hc : Continuous fun y => smoothHeight a !₂[x, y, z] :=
    continuous_smoothHeight.comp (by fun_prop)
  have hu : 0 ≤ axisGate a !₂[x, 0, z] := gate_nonneg _ _
  have hv : 0 ≤ centreGate a !₂[x, 0, z] := gate_nonneg _ _
  have h1 := kink_pos (X := x ^ 2) hu hv one_pos
  have hle : ∀ t : ℝ, ∃ y, 0 ≤ y ∧ |t| ≤ smoothHeight a !₂[x, y, z] := fun t => by
    refine ⟨max 1 (|t| / kink (x ^ 2) (axisGate a !₂[x, 0, z]) (centreGate a !₂[x, 0, z]) 1),
      zero_le_one.trans (le_max_left _ _), ?_⟩
    set y := max 1 (|t| / kink (x ^ 2) (axisGate a !₂[x, 0, z]) (centreGate a !₂[x, 0, z]) 1)
    have hy : 1 ≤ y := le_max_left _ _
    have hy' : |t| ≤ kink (x ^ 2) (axisGate a !₂[x, 0, z]) (centreGate a !₂[x, 0, z]) 1 * y := by
      rw [← div_le_iff₀' h1]
      exact le_max_right _ _
    rw [smoothHeight_mk]
    refine hy'.trans (mul_le_mul (monotone_kink hu hv hy) ?_ (by positivity) (h1.le.trans
      (monotone_kink hu hv hy)))
    nlinarith [sq_nonneg x, sq_nonneg z]
  intro t
  obtain ⟨y, -, hy⟩ := hle t
  refine mem_range_of_exists_le_of_exists_ge hc ⟨-y, ?_⟩ ⟨y, (le_abs_self t).trans hy⟩
  have : smoothHeight a !₂[x, -y, z] = -smoothHeight a !₂[x, y, z] := by
    rw [smoothHeight_mk, smoothHeight_mk, kink_neg, neg_sq, neg_mul]
  rw [this]
  linarith [neg_abs_le t]

/-- Off the circles the new coordinate is smooth and increases along the second axis. -/
theorem smoothHeight_spec {x : EuclideanSpace ℝ (Fin 3)} (h0 : x ≠ 0)
    (hx : x 2 = 0 → ∀ i, x 0 ^ 2 + x 1 ^ 2 ≠ 2 * a i * x 0) :
    ContDiffAt ℝ ∞ (smoothHeight a) x ∧
      0 < fderiv ℝ (smoothHeight a) x (EuclideanSpace.single 1 1) := by
  obtain ⟨h1, h2⟩ := gates_pos hx
  have hu : ∀ x, 0 ≤ axisGate a x := fun x => gate_nonneg _ _
  have hv : ∀ x, 0 ≤ centreGate a x := fun x => gate_nonneg _ _
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) x := fun i => by fun_prop
  have hb : ContDiffAt ℝ ∞ (fun x => soft (axisGate a x) (x 1 ^ 2)) x :=
    contDiffAt_soft (contDiff_gate fun i => by fun_prop).contDiffAt ((hp 1).pow 2) hu h1
  have hc : ContDiffAt ℝ ∞ (fun x => soft (centreGate a x)
      ((x 0 ^ 2 - soft (axisGate a x) (x 1 ^ 2)) ^ 2)) x :=
    contDiffAt_soft (contDiff_gate fun i => by fun_prop).contDiffAt
      ((((hp 0).pow 2).sub hb).pow 2) hv h2
  have hb0 := soft_pos (hu x) (sq_nonneg (x 1)) h1
  have hc0 := soft_pos (hv x) (sq_nonneg _) h2
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => √(soft (axisGate a x) (x 1 ^ 2)) /
    kinkDen (x 0 ^ 2) (axisGate a x) (centreGate a x) (x 1) with hGdef
  have hG : ContDiffAt ℝ ∞ G x := (hb.sqrt hb0.ne').div
    ((((hp 0).pow 2).add hb).add (hc.sqrt hc0.ne')) (kinkDen_pos h0).ne'
  have hG0 : 0 < G x := div_pos (Real.sqrt_pos.2 hb0) (kinkDen_pos h0)
  have hK : ContDiffAt ℝ ∞ (kiteFactor a) x := (hp 1).mul hG
  have hN : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) x := by
    fun_prop
  have hH : ContDiffAt ℝ ∞ (smoothHeight a) x := hK.mul hN
  refine ⟨hH, ?_⟩
  -- along the second axis
  have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add x
  have hline : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiffAt ℝ ∞ f x →
      HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
        (fderiv ℝ f x (EuclideanSpace.single 1 1)) 0 := fun {f} hf => by
    have h : HasFDerivAt f (fderiv ℝ f x)
        (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact (hf.differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt 0 hl
  have hd : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
  have hk := hline hK
  have hmono : Monotone fun t : ℝ =>
      kiteFactor a (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := fun s t hst => by
    have h := monotone_kink (X := x 0 ^ 2) (hu x) (hv x) (by linarith : x 1 + s ≤ x 1 + t)
    simpa [kiteFactor, axisGate, centreGate] using h
  have hk0 := hk.nonneg_of_monotone hmono
  have hk1 : fderiv ℝ (kiteFactor a) x (EuclideanSpace.single 1 1) =
      G x + x 1 * fderiv ℝ G x (EuclideanSpace.single 1 1) := by
    have h := hd.mul (hline hG)
    rw [← show (fun t : ℝ => kiteFactor a (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
      (fun t => x 1 + t) * fun t => G (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) from
      funext fun t => by simp [kiteFactor, kink, hGdef]] at h
    rw [hk.unique h]
    simp
  have hH1 : fderiv ℝ (smoothHeight a) x (EuclideanSpace.single 1 1) =
      fderiv ℝ (kiteFactor a) x (EuclideanSpace.single 1 1) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        kiteFactor a x * (2 * x 1) := by
    have h := hk.mul (((hd.pow 2).const_add (x 0 ^ 2)).add_const (x 2 ^ 2))
    rw [← show (fun t : ℝ => smoothHeight a (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
      (fun t => kiteFactor a (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) *
        fun t => x 0 ^ 2 + ((fun t => x 1 + t) ^ 2) t + x 2 ^ 2 from
      funext fun t => by simp [smoothHeight]] at h
    rw [(hline hH).unique h]
    simp
  have hKx : kiteFactor a x = x 1 * G x := rfl
  rw [hH1, hKx]
  rcases eq_or_ne (x 1) 0 with h3 | h3
  · rw [hk1, h3]
    have : 0 < x 0 ^ 2 + x 2 ^ 2 := by
      by_contra! h
      refine h0 ?_
      ext j
      fin_cases j
      · simp
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
      · simpa using h3
      · simp
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    have := mul_pos hG0 this
    nlinarith
  · have : 0 < x 1 * G x * (2 * x 1) := by
      have : 0 < x 1 ^ 2 := by positivity
      nlinarith [mul_pos this hG0]
    have := mul_nonneg hk0 (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    linarith

/-- A homeomorphism of space with the new second coordinate. -/
theorem exists_smoothHomeomorph (a : Fin g → ℝ) :
    ∃ s : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ∀ x, s x = !₂[x 0, smoothHeight a x, x 2] := by
  have hmono : ∀ q : ℝ × ℝ, StrictMono fun y => smoothHeight a !₂[q.1, y, q.2] := fun q => by
    simp only [smoothHeight_mk]
    exact strictMono_height (sq_nonneg _) (gate_nonneg _ _) (gate_nonneg _ _) (sq_nonneg _)
  choose h hh using fun q : ℝ × ℝ => surjective_height (a := a) q.1 q.2
  have hc := continuous_inverse_family (f := fun (q : ℝ × ℝ) y => smoothHeight a !₂[q.1, y, q.2])
    (fun y => continuous_smoothHeight.comp (by fun_prop)) hmono hh
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3), !₂[x 0, x 1, x 2] = x := fun x => by
    ext j
    fin_cases j <;> rfl
  have key : ∀ f : EuclideanSpace ℝ (Fin 3) → ℝ, Continuous f →
      Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
        (!₂[x 0, f x, x 2] : EuclideanSpace ℝ (Fin 3)) := fun f hf => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0)
    · exact hf
    · exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2)
  exact ⟨{ toFun := fun x => !₂[x 0, smoothHeight a x, x 2]
           invFun := fun x => !₂[x 0, h (x 0, x 2) (x 1), x 2]
           left_inv := fun x => by
             have h1 : h (x 0, x 2) (smoothHeight a x) = x 1 :=
               (hmono (x 0, x 2)).injective ((hh _ _).trans (by simp [hx]))
             simp [h1, hx]
           right_inv := fun x => by
             have h1 := hh (x 0, x 2) (x 1)
             simp at h1
             simp [h1, hx]
           continuous_toFun := key _ continuous_smoothHeight
           continuous_invFun := key _ (hc.comp
             (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => ((x 0, x 2), x 1))) },
    fun _ => rfl⟩

/-- Off the circles this homeomorphism is smooth with invertible derivative. -/
theorem contDiffAt_of_smoothHeight {s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ x, s x = !₂[x 0, smoothHeight a x, x 2]) {x : EuclideanSpace ℝ (Fin 3)} (h0 : x ≠ 0)
    (hx : x 2 = 0 → ∀ i, x 0 ^ 2 + x 1 ^ 2 ≠ 2 * a i * x 0) :
    ContDiffAt ℝ ∞ s x ∧ Function.Surjective (fderiv ℝ s x) := by
  obtain ⟨hH, hpos⟩ := smoothHeight_spec h0 hx
  have hc : ContDiffAt ℝ ∞ s x := contDiffAt_euclidean.2 fun j => by
    simp only [hs]
    fin_cases j
    · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) x)
    · exact hH
    · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 2) x)
  refine ⟨hc, LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero (fderiv ℝ s x)).2 fun v hv => ?_)⟩
  have hd : ∀ j, HasFDerivAt (fun x => s x j) (EuclideanSpace.proj j ∘L fderiv ℝ s x) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
      (hc.differentiableAt (by simp)).hasFDerivAt
  have hv0 : ∀ {f : EuclideanSpace ℝ (Fin 3) → ℝ} (j : Fin 3), (∀ x, s x j = f x) →
      fderiv ℝ f x v = 0 := fun {f} j hf => by
    have h := hd j
    rw [funext hf] at h
    rw [h.fderiv]
    simp [hv]
  have hp : ∀ j : Fin 3, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x j) x v = v j := fun j => by
    rw [show (fun x : EuclideanSpace ℝ (Fin 3) => x j) = EuclideanSpace.proj j from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  have h1 : v 0 = 0 := (hp 0).symm.trans (hv0 0 fun x => by simp [hs])
  have h2 : v 2 = 0 := (hp 2).symm.trans (hv0 2 fun x => by simp [hs])
  have hv1 : v = v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [h1, h2]
  have h3 := hv0 (f := smoothHeight a) 1 fun x => by simp [hs]
  rw [hv1, map_smul, smul_eq_mul] at h3
  rw [hv1, (mul_eq_zero.1 h3).resolve_right hpos.ne', zero_smul]

end PlanarWedge

open PlanarWedge in
/-- **Circles and kites.**  A homeomorphism of three-space carries a wedge `Γ` of round circles in a
plane onto the polyhedron of a finite complex and is smooth with invertible derivative off `Γ`. -/
theorem Manifold3.IsPlanarCircleWedge.exists_homeomorph_kites {g : ℕ}
    {Γ : Set (EuclideanSpace ℝ (Fin 3))} (hΓ : IsPlanarCircleWedge g Γ) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))), K.faces.Finite ∧ f '' Γ = K.space ∧
        ∀ x ∉ Γ, ContDiffAt ℝ ∞ f x ∧ Function.Surjective (fderiv ℝ f x) := by
  obtain ⟨p, c, hp, hc, hcc, rfl⟩ := hΓ
  obtain ⟨F, a, K, ha, hK, -, hcirc, hF⟩ := exists_frame_kites hp hc hcc
  obtain ⟨s, hs⟩ := exists_smoothHomeomorph a
  refine ⟨_, K, hK, hF s ?_ fun i x => ?_, fun x hx => ?_⟩
  · rw [hs]
    ext j
    fin_cases j <;> simp [smoothHeight]
  · simp only [hs]
    simp
    refine fun h2 => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy⟩ := surjective_kiteHeight (x 0) (smoothHeight a x)
      rw [← hy, kite_iff (ha i)] at h
      have hxy : (!₂[x 0, y, 0] : EuclideanSpace ℝ (Fin 3)) = x := s.injective (by
        rw [hs, hs, smoothHeight_eq (x := !₂[x 0, y, 0]) rfl (i := i) (by simpa using h)]
        simp [hy, h2])
      rw [← hxy]
      simpa using h
    · rw [smoothHeight_eq h2 h, kite_iff (ha i), h]
  · have h0 : F (x - p) ≠ 0 := fun h => hx (Or.inl (sub_eq_zero.1 (F.map_eq_zero_iff.1 h)))
    obtain ⟨h1, h2⟩ := contDiffAt_of_smoothHeight hs h0 fun h2 i hi =>
      hx (Or.inr (mem_iUnion.2 ⟨i, (hcirc i x).2 ⟨h2, hi⟩⟩))
    have hd : HasFDerivAt (fun x => F (x - p)) (F ∘L .id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      F.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    refine ⟨ContDiffAt.comp x (f := fun x => F (x - p)) h1
      (F.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt, ?_⟩
    have h3 := HasFDerivAt.comp x (f := fun x => F (x - p))
      (h1.differentiableAt (by simp)).hasFDerivAt hd
    have h4 : fderiv ℝ ((Homeomorph.subRight p).trans (F.toHomeomorph.trans s)) x = _ := h3.fderiv
    rw [h4]
    exact h2.comp F.surjective
