import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Sums over half-integers as integrals over two lines

The sum of a holomorphic function over the points `(k + 1/2) / N` of an interval is `N` times its
integral plus two integrals over horizontal lines below and above the interval, whose kernels decay
exponentially in the distance from the real axis, up to side terms weighted in the same way.  When
the function is a derivative the first integral is an end term, and the two lines carry the sum.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.rootExp N z`: the exponential `exp (2 π i N z)`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.norm_sum_sub_lines_le`: the sum against the three integrals.
* `KashaevVolumeConjecture.TwistKnots.norm_sum_sub_integral_le`: the sum against the first integral.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology

namespace KashaevVolumeConjecture.TwistKnots

/-- The exponential of period `1 / N`. -/
def rootExp (N : ℕ) (z : ℂ) : ℂ := exp (2 * Real.pi * I * N * z)

variable {N : ℕ}

/-- The norm of the exponential depends on the height alone. -/
theorem norm_rootExp (N : ℕ) (z : ℂ) : ‖rootExp N z‖ = Real.exp (-(2 * Real.pi * N * z.im)) := by
  rw [rootExp, norm_exp]
  simp

/-- The exponential has no zero. -/
theorem rootExp_ne_zero (N : ℕ) (z : ℂ) : rootExp N z ≠ 0 := exp_ne_zero _

/-- The exponential is entire. -/
theorem differentiable_rootExp (N : ℕ) : Differentiable ℂ (rootExp N) := by
  unfold rootExp
  fun_prop

/-- The derivative of the exponential. -/
theorem hasDerivAt_rootExp (N : ℕ) (z : ℂ) :
    HasDerivAt (rootExp N) (2 * Real.pi * I * N * rootExp N z) z := by
  have h := ((hasDerivAt_id z).const_mul (2 * Real.pi * I * N)).cexp
  refine h.congr_deriv ?_
  simp only [rootExp, id, mul_one]
  ring

/-- The exponential at the opposite point is the inverse. -/
theorem rootExp_neg (N : ℕ) (z : ℂ) : rootExp N (-z) = (rootExp N z)⁻¹ := by
  rw [rootExp, mul_neg, exp_neg, rootExp]

/-- At the half-integers over `N` the exponential is `-1`, and only there. -/
theorem rootExp_eq_neg_one_iff (hN : 0 < N) {z : ℂ} :
    rootExp N z = -1 ↔ ∃ k : ℤ, z = (2 * k + 1) / (2 * N) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [rootExp, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor <;> intro h
  · have hI := I_ne_zero
    have h2 : 2 * (N : ℂ) * z = 2 * k + 1 := by
      have : (Real.pi * I) * (2 * (N : ℂ) * z) = (Real.pi * I) * (2 * k + 1) := by
        linear_combination h
      exact mul_left_cancel₀ (mul_ne_zero hp hI) this
    rw [eq_div_iff (by simp [hNC])]
    linear_combination h2
  · rw [h]
    field_simp
    ring

/-- The exponential is `-1` at the half-integers over `N`. -/
theorem rootExp_center (hN : 0 < N) (k : ℕ) :
    rootExp N ((2 * k + 1) / (2 * N)) = -1 :=
  (rootExp_eq_neg_one_iff hN).2 ⟨k, by push_cast; rfl⟩

/-- The period. -/
theorem rootExp_add_div (hN : 0 < N) (z : ℂ) (k : ℕ) : rootExp N (z + k / N) = rootExp N z := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [rootExp, rootExp, exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; field_simp⟩

/-- The integral over the boundary of the rectangle `[a, b] × [-Y, Y]`. -/
def edgeIntegral (f : ℂ → ℂ) (a b Y : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x - Y * I)) - (∫ x : ℝ in a..b, f (x + Y * I)) +
    I * (∫ y : ℝ in -Y..Y, f (b + y * I)) - I * ∫ y : ℝ in -Y..Y, f (a + y * I)

/-- The kernel with a simple pole at each half-integer over `N`. -/
def poleKernel (N : ℕ) (z : ℂ) : ℂ := -(1 + rootExp N z)⁻¹

/-- The boundary of the rectangle `[a, b] × [-Y, Y]`. -/
def edge (a b Y : ℝ) : Set ℂ :=
  {z | (a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ Y) ∧ (|z.im| = Y ∨ z.re = a ∨ z.re = b)}

variable {f g : ℂ → ℂ} {U : Set ℂ} {a b c Y : ℝ}

/-- Cauchy's theorem for the rectangle. -/
theorem edgeIntegral_eq_zero (hf : DifferentiableOn ℂ f U) (hab : a ≤ b) (hY : 0 ≤ Y)
    (hmem : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ Y → z ∈ U) : edgeIntegral f a b Y = 0 := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f (a - Y * I) (b + Y * I)
    (hf.mono fun z hz => ?_)
  · simpa [edgeIntegral, sub_eq_add_neg] using h
  · rw [mem_reProdIm] at hz
    simp only [sub_re, add_re, sub_im, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add, uIcc_of_le hab,
      uIcc_of_le (neg_le_self hY)] at hz
    exact hmem z hz.1.1 hz.1.2 (abs_le.2 hz.2)

/-- The points at the heights `Y` and `-Y` over the interval belong to the boundary. -/
theorem mem_edge_of_height {x y : ℝ} (hx : x ∈ Icc a b) (hy : |y| = Y) :
    (x : ℂ) + y * I ∈ edge a b Y := by
  simp [edge, hx.1, hx.2, hy]

/-- The points on the two vertical sides belong to the boundary. -/
theorem mem_edge_of_side (hab : a ≤ b) {x y : ℝ} (hx : x = a ∨ x = b) (hy : y ∈ Icc (-Y) Y) :
    (x : ℂ) + y * I ∈ edge a b Y := by
  rcases hx with rfl | rfl <;> simp [edge, hab, abs_le.2 hy]

/-- Functions that agree on the boundary have the same integral. -/
theorem edgeIntegral_congr (hab : a ≤ b) (hY : 0 ≤ Y) (h : EqOn f g (edge a b Y)) :
    edgeIntegral f a b Y = edgeIntegral g a b Y := by
  have hx : ∀ c : ℝ, |c| = Y → ∫ x : ℝ in a..b, f (x + c * I) = ∫ x : ℝ in a..b, g (x + c * I) :=
    fun c hc => intervalIntegral.integral_congr fun x hx =>
      h (mem_edge_of_height (by rwa [uIcc_of_le hab] at hx) hc)
  have hy : ∀ c : ℝ, c = a ∨ c = b →
      ∫ y : ℝ in -Y..Y, f (c + y * I) = ∫ y : ℝ in -Y..Y, g (c + y * I) :=
    fun c hc => intervalIntegral.integral_congr fun y hy =>
      h (mem_edge_of_side hab hc (by rwa [uIcc_of_le (neg_le_self hY)] at hy))
  have h1 := hx (-Y) (by simp [abs_of_nonneg hY])
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1
  rw [edgeIntegral, edgeIntegral, h1, hx Y (abs_of_nonneg hY), hy a (.inl rfl), hy b (.inr rfl)]

/-- A function continuous on the boundary is integrable along the edges. -/
theorem intervalIntegrable_height (hf : ContinuousOn f (edge a b Y)) (hab : a ≤ b)
    {y : ℝ} (hy : |y| = Y) : IntervalIntegrable (fun x : ℝ => f (x + y * I)) volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hf.comp (by fun_prop) fun _ hx =>
    mem_edge_of_height hx hy)

/-- A continuous function on the boundary is integrable over the vertical sides. -/
theorem intervalIntegrable_side (hf : ContinuousOn f (edge a b Y)) (hab : a ≤ b) (hY : 0 ≤ Y)
    {x : ℝ} (hx : x = a ∨ x = b) :
    IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume (-Y) Y :=
  ContinuousOn.intervalIntegrable_of_Icc (neg_le_self hY) (hf.comp (by fun_prop) fun _ hy =>
    mem_edge_of_side hab hx hy)

/-- The integral over the boundary is linear. -/
theorem edgeIntegral_const_mul_sub (hf : ContinuousOn f (edge a b Y))
    (hg : ContinuousOn g (edge a b Y)) (hab : a ≤ b) (hY : 0 ≤ Y) (α : ℂ) :
    edgeIntegral (fun z => α * f z - g z) a b Y =
      α * edgeIntegral f a b Y - edgeIntegral g a b Y := by
  have hx : ∀ y : ℝ, |y| = Y → ∫ x : ℝ in a..b, (α * f (x + y * I) - g (x + y * I)) =
      α * (∫ x : ℝ in a..b, f (x + y * I)) - ∫ x : ℝ in a..b, g (x + y * I) := fun y hy => by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_height hf hab hy).const_mul α)
      (intervalIntegrable_height hg hab hy), intervalIntegral.integral_const_mul]
  have hy : ∀ x : ℝ, x = a ∨ x = b → ∫ y : ℝ in -Y..Y, (α * f (x + y * I) - g (x + y * I)) =
      α * (∫ y : ℝ in -Y..Y, f (x + y * I)) - ∫ y : ℝ in -Y..Y, g (x + y * I) := fun x hx => by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_side hf hab hY hx).const_mul α)
      (intervalIntegrable_side hg hab hY hx), intervalIntegral.integral_const_mul]
  have h1 := hx (-Y) (by simp [abs_of_nonneg hY])
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1
  rw [edgeIntegral, h1, hx Y (abs_of_nonneg hY), hy a (.inl rfl), hy b (.inr rfl), edgeIntegral,
    edgeIntegral]
  ring

/-- Adjacent rectangles. -/
theorem edgeIntegral_add (hf : ContinuousOn f (edge a b Y)) (hf' : ContinuousOn f (edge b c Y))
    (hab : a ≤ b) (hbc : b ≤ c) (hY : 0 ≤ Y) :
    edgeIntegral f a b Y + edgeIntegral f b c Y = edgeIntegral f a c Y := by
  have hx : ∀ y : ℝ, |y| = Y → (∫ x : ℝ in a..b, f (x + y * I)) + ∫ x : ℝ in b..c, f (x + y * I) =
      ∫ x : ℝ in a..c, f (x + y * I) := fun y hy =>
    intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_height hf hab hy)
      (intervalIntegrable_height hf' hbc hy)
  have h1 := hx (-Y) (by simp [abs_of_nonneg hY])
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1
  rw [edgeIntegral, edgeIntegral, edgeIntegral, ← h1, ← hx Y (abs_of_nonneg hY)]
  ring

/-- Below the real axis the kernel is small. -/
theorem poleKernel_eq_below (N : ℕ) (z : ℂ) :
    poleKernel N z = -(rootExp N (-z) / (1 + rootExp N (-z))) := by
  have h := rootExp_ne_zero N z
  rw [poleKernel, rootExp_neg, neg_inj]
  rcases eq_or_ne (1 + rootExp N z) 0 with h0 | h0
  · rw [h0, inv_zero, show 1 + (rootExp N z)⁻¹ = 0 by field_simp; linear_combination h0, div_zero]
  · rw [inv_eq_one_div, div_eq_div_iff h0 (by
      intro h1
      field_simp at h1
      exact h0 (by linear_combination h1))]
    field_simp
    ring

/-- Above the real axis it is near `-1`. -/
theorem poleKernel_eq_above {z : ℂ} (h : 1 + rootExp N z ≠ 0) :
    poleKernel N z = -1 + rootExp N z / (1 + rootExp N z) := by
  rw [poleKernel]
  field_simp
  ring

/-- Above the real axis the exponential has norm less than one. -/
theorem norm_rootExp_lt_one (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : ‖rootExp N z‖ < 1 := by
  rw [norm_rootExp, Real.exp_lt_one_iff, neg_lt_zero]
  have := Nat.cast_pos (α := ℝ).2 hN
  positivity

/-- On a horizontal line above the real axis a function of the exponential has a periodic
primitive. -/
theorem integral_rootExp_div (hN : 0 < N) (a : ℝ) {α : ℂ} (hα : 0 < α.im) :
    ∫ x : ℝ in a..a + 1 / N, rootExp N (x + α) / (1 + rootExp N (x + α)) = 0 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hlt : ∀ x : ℝ, ‖rootExp N (x + α)‖ < 1 := fun x => norm_rootExp_lt_one hN (by simpa using hα)
  have hne : ∀ x : ℝ, 1 + rootExp N (x + α) ≠ 0 := fun x =>
    slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (hlt x))
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => log (1 + rootExp N (x + α)) / (2 * Real.pi * I * N))
      (rootExp N (x + α) / (1 + rootExp N (x + α))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => rootExp N (x + α))
        (2 * Real.pi * I * N * rootExp N (x + α)) x :=
      ((hasDerivAt_rootExp N (x + α)).comp_add_const (x : ℂ) α).comp_ofReal
    refine (((h1.const_add 1).clog_real (mem_slitPlane_of_norm_lt_one (hlt x))).div_const
      _).congr_deriv ?_
    have := hne x
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · rw [show ((a + 1 / N : ℝ) : ℂ) + α = a + α + (1 : ℕ) / N by push_cast; ring,
      rootExp_add_div hN, sub_self]
  · refine Continuous.intervalIntegrable ?_ _ _
    have := (differentiable_rootExp N).continuous
    exact (by fun_prop : Continuous fun x : ℝ => rootExp N (x + α)).div (by fun_prop) hne

/-- The residue of the kernel. -/
theorem edgeIntegral_poleKernel (hN : 0 < N) (a : ℝ) (hY : 0 < Y) :
    edgeIntegral (poleKernel N) a (a + 1 / N) Y = 1 / N := by
  have h1 : ∫ x : ℝ in a..a + 1 / N, poleKernel N (x - Y * I) = 0 := by
    have h := integral_rootExp_div hN (-(a + 1 / N)) (α := Y * I) (by simpa using hY)
    rw [show -(a + 1 / (N : ℝ)) + 1 / N = -a by ring, ← intervalIntegral.integral_comp_neg,
      ← neg_eq_zero, ← intervalIntegral.integral_neg] at h
    refine Eq.trans (intervalIntegral.integral_congr fun x _ => ?_) h
    simp only [poleKernel_eq_below, neg_sub, ofReal_neg, neg_add_eq_sub]
  have h2 : ∫ x : ℝ in a..a + 1 / N, poleKernel N (x + Y * I) = -(1 / N) := by
    have hlt : ∀ x : ℝ, ‖rootExp N (x + Y * I)‖ < 1 := fun x =>
      norm_rootExp_lt_one hN (by simpa using hY)
    have hne : ∀ x : ℝ, 1 + rootExp N (x + Y * I) ≠ 0 := fun x =>
      slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (hlt x))
    have := (differentiable_rootExp N).continuous
    simp only [fun x : ℝ => poleKernel_eq_above (hne x)]
    rw [intervalIntegral.integral_add, integral_rootExp_div hN a (by simpa using hY)]
    · simp
    · exact intervalIntegrable_const
    · exact ((by fun_prop : Continuous fun x : ℝ => rootExp N (x + Y * I)).div (by fun_prop)
        hne).intervalIntegrable _ _
  have h3 : ∫ y : ℝ in -Y..Y, poleKernel N ((a + 1 / N : ℝ) + y * I) =
      ∫ y : ℝ in -Y..Y, poleKernel N (a + y * I) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [poleKernel]
    rw [← rootExp_add_div hN (a + y * I) 1]
    congr 4
    push_cast
    ring
  rw [edgeIntegral, h1, h2, h3]
  ring

/-- In a cell the exponential is `-1` at the centre only. -/
theorem eq_center_of_mem_cell (hN : 0 < N) {θ : ℝ} (hθ : |θ| < 1 / 2) {k : ℕ} {z : ℂ}
    (h : 1 + rootExp N z = 0) (h1 : ((k + θ) / N : ℝ) ≤ z.re)
    (h2 : z.re ≤ ((k + θ) / N + 1 / N : ℝ)) : z = (2 * k + 1) / (2 * N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨j, rfl⟩ := (rootExp_eq_neg_one_iff hN).1 (eq_neg_of_add_eq_zero_right h)
  have hre : ((2 * (j : ℂ) + 1) / (2 * N)).re = (2 * (j : ℝ) + 1) / (2 * N) := by
    rw [show (2 * (j : ℂ) + 1) / (2 * N) = (((2 * (j : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by
        push_cast; rfl,
      ofReal_re]
  rw [hre, div_le_div_iff₀ hN' (by positivity)] at h1
  rw [hre, ← add_div, div_le_div_iff₀ (by positivity) hN'] at h2
  obtain ⟨h0, h0'⟩ := abs_lt.1 hθ
  have h3 : (k : ℝ) < j + 1 := by nlinarith
  have h4 : (j : ℝ) < k + 1 := by nlinarith
  have h5 : (k : ℤ) < j + 1 := by exact_mod_cast h3
  have h6 : j < (k : ℤ) + 1 := by exact_mod_cast h4
  obtain rfl : j = k := by omega
  push_cast
  rfl

/-- The poles are real and have distance `1 / (2 * N)` from the multiples of `1 / N`. -/
theorem one_add_rootExp_ne_zero_of_abs_lt (hN : 0 < N) {θ : ℝ} (hθ : |θ| < 1 / 2) {z : ℂ}
    (hz : z.im ≠ 0 ∨ ∃ k : ℕ, z.re = (k + θ) / N) : 1 + rootExp N z ≠ 0 := fun h => by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have him : z.im = 0 := by
    obtain ⟨j, rfl⟩ := (rootExp_eq_neg_one_iff hN).1 (eq_neg_of_add_eq_zero_right h)
    rw [show (2 * (j : ℂ) + 1) / (2 * N) = (((2 * (j : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by
      push_cast; rfl, ofReal_im]
  obtain ⟨k, hk⟩ := hz.resolve_left (not_not.2 him)
  have hc := eq_center_of_mem_cell hN hθ h hk.ge (hk.trans_le (by linarith [one_div_pos.2 hN']))
  rw [hc, show (2 * (k : ℂ) + 1) / (2 * N) = (((2 * (k : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by
    push_cast; rfl, ofReal_re, div_eq_div_iff (by positivity) hN'.ne'] at hk
  have := (abs_lt.1 hθ).2
  nlinarith

/-- The poles are real and not at the multiples of `1 / N`. -/
theorem one_add_rootExp_ne_zero (hN : 0 < N) {z : ℂ} (hz : z.im ≠ 0 ∨ ∃ k : ℕ, z.re = k / N) :
    1 + rootExp N z ≠ 0 :=
  one_add_rootExp_ne_zero_of_abs_lt hN (θ := 0) (by norm_num) (by simpa using hz)

/-- A point of the boundary is off the real axis or on one of the vertical sides. -/
theorem ne_zero_or_of_mem_edge_add (hY : 0 < Y) {θ : ℝ} {n m : ℕ} {z : ℂ}
    (hz : z ∈ edge ((n + θ) / N) ((m + θ) / N) Y) : z.im ≠ 0 ∨ ∃ k : ℕ, z.re = (k + θ) / N :=
  hz.2.imp (fun h h0 => hY.ne (by rw [← h, h0, abs_zero])) fun h => h.elim (fun h => ⟨n, h⟩)
    fun h => ⟨m, h⟩

/-- A point of the boundary is off the real axis or an integer over `N`. -/
theorem ne_zero_or_of_mem_edge (hY : 0 < Y) {n m : ℕ} {z : ℂ}
    (hz : z ∈ edge (n / N) (m / N) Y) : z.im ≠ 0 ∨ ∃ k : ℕ, z.re = k / N := by
  simpa using ne_zero_or_of_mem_edge_add hY (θ := 0) (n := n) (m := m) (by simpa using hz)

/-- The kernel is continuous on a boundary without poles. -/
theorem continuousOn_poleKernel (h : ∀ z ∈ edge a b Y, 1 + rootExp N z ≠ 0) :
    ContinuousOn (poleKernel N) (edge a b Y) := by
  have := (differentiable_rootExp N).continuous
  exact (ContinuousOn.inv₀ (by fun_prop) h).neg

/-- The residue theorem for a cell. -/
theorem edgeIntegral_mul_poleKernel_cell (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hN : 0 < N) {θ : ℝ} (hθ : |θ| < 1 / 2) (k : ℕ) (hY : 0 < Y)
    (hmem : ∀ z : ℂ, ((k + θ) / N : ℝ) ≤ z.re → z.re ≤ ((k + θ) / N + 1 / N : ℝ) → |z.im| ≤ Y →
      z ∈ U) :
    edgeIntegral (fun z => f z * poleKernel N z) ((k + θ) / N) ((k + θ) / N + 1 / N) Y =
      f ((2 * k + 1) / (2 * N)) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨h0, h0'⟩ := abs_lt.1 hθ
  set c : ℂ := (2 * k + 1) / (2 * N) with hc
  have hcreal : c = (((2 * (k : ℝ) + 1) / (2 * N) : ℝ) : ℂ) := by push_cast; rfl
  have hab : ((k + θ) / N : ℝ) ≤ (k + θ) / N + 1 / N := le_add_of_nonneg_right (by positivity)
  have hcU : c ∈ U := by
    refine hmem c ?_ ?_ (by rw [hcreal, ofReal_im, abs_zero]; exact hY.le)
    · rw [hcreal, ofReal_re, div_le_div_iff₀ hN' (by positivity)]
      nlinarith
    · rw [hcreal, ofReal_re, ← add_div, div_le_div_iff₀ (by positivity) hN']
      nlinarith
  have hE : rootExp N c = -1 := rootExp_center hN k
  set h : ℂ → ℂ := fun z => dslope f c z / dslope (rootExp N) c z
  set V : Set ℂ := U ∩ {z | dslope (rootExp N) c z ≠ 0} with hV
  have hdE : Differentiable ℂ (dslope (rootExp N) c) := fun z =>
    ((differentiableOn_dslope Filter.univ_mem).2
      (differentiable_rootExp N).differentiableOn).differentiableAt Filter.univ_mem
  have hh : DifferentiableOn ℂ h V :=
    (((differentiableOn_dslope (hU.mem_nhds hcU)).2 hf).mono inter_subset_left).div
      hdE.differentiableOn fun z hz => hz.2
  have hVmem : ∀ z : ℂ, ((k + θ) / N : ℝ) ≤ z.re → z.re ≤ ((k + θ) / N + 1 / N : ℝ) → |z.im| ≤ Y →
      z ∈ V :=
    fun z h1 h2 h3 => ⟨hmem z h1 h2 h3, fun h0 => by
      rcases eq_or_ne z c with rfl | hzc
      · rw [dslope_same, (hasDerivAt_rootExp N _).deriv, hE] at h0
        simp [Real.pi_ne_zero, hNC] at h0
      · rw [dslope_of_ne _ hzc, slope_def_field, hE, div_eq_zero_iff, sub_neg_eq_add,
          add_comm] at h0
        rcases h0 with h0 | h0
        · exact hzc (eq_center_of_mem_cell hN hθ h0 h1 h2)
        · exact hzc (sub_eq_zero.1 h0)⟩
  have hz := edgeIntegral_eq_zero hh hab hY.le hVmem
  have hne : ∀ z ∈ edge ((k + θ) / N) ((k + θ) / N + 1 / N) Y, 1 + rootExp N z ≠ 0 := fun z hz =>
    one_add_rootExp_ne_zero_of_abs_lt hN hθ (ne_zero_or_of_mem_edge_add (n := k) (m := k + 1) hY (by
      rwa [Nat.cast_succ, add_right_comm, add_div _ 1]))
  have hcont := continuousOn_poleKernel hne
  have key : EqOn (fun z => f z * poleKernel N z) (fun z => f c * poleKernel N z - h z)
      (edge ((k + θ) / N) ((k + θ) / N + 1 / N) Y) := fun z hz => by
    have hz1 := hne z hz
    have hzc : z ≠ c := fun h => hz1 (by rw [h, hE]; ring)
    have hzc' := sub_ne_zero.2 hzc
    simp only [h, poleKernel]
    rw [dslope_of_ne _ hzc, dslope_of_ne _ hzc, slope_def_field, slope_def_field, hE,
      sub_neg_eq_add,
      add_comm (rootExp N z)]
    field_simp
    ring
  rw [edgeIntegral_congr hab hY.le key, edgeIntegral_const_mul_sub hcont
    (hh.continuousOn.mono fun z hz => hVmem z hz.1.1 hz.1.2.1 hz.1.2.2) hab hY.le, hz,
    edgeIntegral_poleKernel hN _ hY]
  ring

/-- The residue theorem for a row of cells whose ends are not half-integers over `N`. -/
theorem sum_eq_edgeIntegral_add (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N) {θ : ℝ}
    (hθ : |θ| < 1 / 2) {n m : ℕ} (hnm : n ≤ m) (hY : 0 < Y)
    (hmem : ∀ z : ℂ, ((n + θ) / N : ℝ) ≤ z.re → z.re ≤ ((m + θ) / N : ℝ) → |z.im| ≤ Y → z ∈ U) :
    ∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N)) =
      N * edgeIntegral (fun z => f z * poleKernel N z) ((n + θ) / N) ((m + θ) / N) Y := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle : ∀ {k l : ℕ}, k ≤ l → ((k + θ) / N : ℝ) ≤ (l + θ) / N := fun h => by gcongr
  have hsucc : ∀ k : ℕ, ((k + 1 : ℕ) + θ) / N = (k + θ) / N + 1 / N := fun k => by
    push_cast
    ring
  induction m, hnm using Nat.le_induction with
  | base => simp [edgeIntegral]
  | succ m hnm ih =>
    have hcont : ∀ k l : ℕ, n ≤ k → l ≤ m + 1 → ContinuousOn (fun z => f z * poleKernel N z)
        (edge ((k + θ) / N) ((l + θ) / N) Y) := fun k l hk hl =>
      (hf.continuousOn.mono fun z hz => hmem z ((hle hk).trans hz.1.1)
        (hz.1.2.1.trans (hle hl)) hz.1.2.2).mul
        (continuousOn_poleKernel fun z hz =>
          one_add_rootExp_ne_zero_of_abs_lt hN hθ (ne_zero_or_of_mem_edge_add hY hz))
    have hcell := edgeIntegral_mul_poleKernel_cell hU hf hN hθ m hY fun z h1 h2 h3 =>
      hmem z ((hle hnm).trans h1) (by rwa [hsucc]) h3
    rw [← hsucc] at hcell
    rw [Finset.sum_Ico_succ_top hnm, ih fun z h1 h2 h3 => hmem z h1 (h2.trans (hle m.le_succ)) h3,
      ← edgeIntegral_add (hcont n m le_rfl m.le_succ) (hcont m (m + 1) hnm le_rfl) (hle hnm)
        (hle m.le_succ) hY.le, mul_add, hcell]
    field_simp

/-- The residue theorem for a row of cells. -/
theorem sum_eq_edgeIntegral (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N) {n m : ℕ}
    (hnm : n ≤ m) (hY : 0 < Y)
    (hmem : ∀ z : ℂ, (n / N : ℝ) ≤ z.re → z.re ≤ (m / N : ℝ) → |z.im| ≤ Y → z ∈ U) :
    ∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N)) =
      N * edgeIntegral (fun z => f z * poleKernel N z) (n / N) (m / N) Y := by
  simpa using sum_eq_edgeIntegral_add hU hf hN (θ := 0) (by norm_num) hnm hY (by simpa using hmem)

/-- On a vertical line between the poles the kernel decays away from the real axis. -/
theorem norm_poleKernel_side_le (hN : 0 < N) (k : ℕ) (y : ℝ) :
    (y ≤ 0 → ‖poleKernel N ((k / N : ℝ) + y * I)‖ ≤ Real.exp (-(2 * Real.pi * N * |y|))) ∧
      (0 ≤ y → ‖1 + poleKernel N ((k / N : ℝ) + y * I)‖ ≤ Real.exp (-(2 * Real.pi * N * |y|))) := by
  have hE : rootExp N ((k / N : ℝ) + y * I) = (Real.exp (-(2 * Real.pi * N * y)) : ℝ) := by
    rw [show ((k / N : ℝ) : ℂ) + y * I = y * I + k / N by push_cast; ring, rootExp_add_div hN,
      rootExp, ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * N * y) * I_mul_I
  set r := Real.exp (-(2 * Real.pi * N * y)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have h1 : poleKernel N ((k / N : ℝ) + y * I) = ((-(1 + r)⁻¹ : ℝ) : ℂ) := by
    rw [poleKernel, hE]
    push_cast
    rfl
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rw [h1, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), abs_of_nonpos hy,
      show -(2 * Real.pi * N * -y) = -(-(2 * Real.pi * N * y)) by ring, Real.exp_neg, ← hr]
    exact inv_anti₀ hr0 (by linarith)
  · rw [h1, abs_of_nonneg hy, ← hr,
      show (1 : ℂ) + ((-(1 + r)⁻¹ : ℝ) : ℂ) = ((r / (1 + r) : ℝ) : ℂ) by
        push_cast
        have : (1 : ℂ) + r ≠ 0 := by exact_mod_cast (by positivity : (1 + r : ℝ) ≠ 0)
        field_simp
        ring, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_self hr0.le (by linarith)

/-- **Sums as integrals over two lines.** The sum over half-integers is the integral plus the
integrals over the lines at height `± Y` against kernels of size `exp (-2 π N Y)`, up to the sides
weighted by `exp (-2 π N |y|)`. -/
theorem norm_sum_sub_lines_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N) {n m : ℕ}
    (hnm : n ≤ m) (hY : 0 < Y) {S : ℝ}
    (hmem : ∀ z : ℂ, (n / N : ℝ) ≤ z.re → z.re ≤ (m / N : ℝ) → |z.im| ≤ Y → z ∈ U)
    (hside : ∀ x : ℝ, (x = n / N ∨ x = m / N) → ∀ y : ℝ, |y| ≤ Y →
      ‖f (x + y * I)‖ * Real.exp (-(2 * Real.pi * N * |y|)) ≤ S) :
    ‖(∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N))) - N * ((∫ x : ℝ in (n / N : ℝ)..m / N, f x) +
        (∫ x : ℝ in (n / N : ℝ)..m / N, f (x - Y * I) * poleKernel N (x - Y * I)) -
        ∫ x : ℝ in (n / N : ℝ)..m / N, f (x + Y * I) * (1 + poleKernel N (x + Y * I)))‖ ≤
      N * (4 * Y * S) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set a : ℝ := n / N with ha
  set b : ℝ := m / N with hb
  have hab : a ≤ b := by rw [ha, hb]; gcongr
  have hne : ∀ z ∈ edge a b Y, 1 + rootExp N z ≠ 0 := fun z hz =>
    one_add_rootExp_ne_zero hN (ne_zero_or_of_mem_edge hY hz)
  have hκ := continuousOn_poleKernel hne
  have hfe : ContinuousOn f (edge a b Y) :=
    hf.continuousOn.mono fun z hz => hmem z hz.1.1 hz.1.2.1 hz.1.2.2
  have hfκ : ContinuousOn (fun z => f z * poleKernel N z) (edge a b Y) := hfe.mul hκ
  have hfκ1 : ContinuousOn (fun z => f z * (1 + poleKernel N z)) (edge a b Y) :=
    hfe.mul (continuousOn_const.add hκ)
  -- the top
  have htop : ∫ x : ℝ in a..b, f (x + Y * I) * poleKernel N (x + Y * I) =
      (∫ x : ℝ in a..b, f (x + Y * I) * (1 + poleKernel N (x + Y * I))) -
        ∫ x : ℝ in a..b, f (x + Y * I) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_height hfκ1 hab (abs_of_pos hY))
      (intervalIntegrable_height hfe hab (abs_of_pos hY))]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have hcauchy : (∫ x : ℝ in a..b, f x) - (∫ x : ℝ in a..b, f (x + Y * I)) +
      I * (∫ y : ℝ in 0..Y, f (b + y * I)) - I * (∫ y : ℝ in 0..Y, f (a + y * I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f a (b + Y * I)
      (hf.mono fun z hz => ?_)
    · simpa using h
    · rw [mem_reProdIm] at hz
      simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
        mul_one, sub_zero, add_zero, zero_add, uIcc_of_le hab, uIcc_of_le hY.le] at hz
      exact hmem z hz.1.1 hz.1.2 (abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩)
  -- the sides
  have hhalf : ∀ {F : ℝ → ℂ}, IntervalIntegrable F volume (-Y) Y →
      IntervalIntegrable F volume (-Y) 0 ∧ IntervalIntegrable F volume 0 Y := fun hF =>
    ⟨hF.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                     exact Icc_subset_Icc_right hY.le),
      hF.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                      exact Icc_subset_Icc_left (by linarith))⟩
  have hsplit : ∀ x : ℝ, x = a ∨ x = b → ∃ R : ℂ, ‖R‖ ≤ 2 * Y * S ∧
      ∫ y : ℝ in -Y..Y, f (x + y * I) * poleKernel N (x + y * I) =
        R - ∫ y : ℝ in 0..Y, f (x + y * I) := fun x hx => by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x = k / N := hx.elim (fun h => ⟨n, h⟩) fun h => ⟨m, h⟩
    have h1 := hhalf (intervalIntegrable_side hfκ hab hY.le hx)
    have h2 := hhalf (intervalIntegrable_side hfκ1 hab hY.le hx)
    have h3 := hhalf (intervalIntegrable_side hfe hab hY.le hx)
    refine ⟨(∫ y : ℝ in -Y..0, f (x + y * I) * poleKernel N (x + y * I)) +
      ∫ y : ℝ in 0..Y, f (x + y * I) * (1 + poleKernel N (x + y * I)), ?_, ?_⟩
    · refine (norm_add_le_of_le
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := S) fun y hy => ?_)
        (intervalIntegral.norm_integral_le_of_norm_le_const (C := S) fun y hy => ?_)).trans_eq ?_
      · rw [uIoc_of_le (by linarith)] at hy
        rw [norm_mul]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          (hside x hx y (abs_le.2 ⟨hy.1.le, by linarith [hy.2]⟩))
        rw [hk]
        exact (norm_poleKernel_side_le hN k y).1 hy.2
      · rw [uIoc_of_le (by linarith)] at hy
        rw [norm_mul]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          (hside x hx y (abs_le.2 ⟨by linarith [hy.1], hy.2⟩))
        rw [hk]
        exact (norm_poleKernel_side_le hN k y).2 hy.1.le
      · rw [sub_zero, zero_sub, neg_neg, abs_of_pos hY]
        ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h1.2, add_sub_assoc,
        ← intervalIntegral.integral_sub h2.2 h3.2]
      congr 1
      exact intervalIntegral.integral_congr fun y _ => by ring
  obtain ⟨Ra, hRa, ea⟩ := hsplit a (.inl rfl)
  obtain ⟨Rb, hRb, eb⟩ := hsplit b (.inr rfl)
  have hsum := sum_eq_edgeIntegral hU hf hN hnm hY hmem
  rw [edgeIntegral, ← ha, ← hb, htop, ea, eb] at hsum
  rw [hsum, show ∀ A B C D : ℂ, (N : ℂ) * (A - (B - C) + I * (Rb - D) -
      I * (Ra - ∫ y : ℝ in 0..Y, f (a + y * I))) - N * ((∫ x : ℝ in a..b, f x) + A - B) =
      N * (I * Rb - I * Ra) - N * ((∫ x : ℝ in a..b, f x) - C + I * D -
        I * ∫ y : ℝ in 0..Y, f (a + y * I)) from fun A B C D => by ring, hcauchy, mul_zero,
      sub_zero,
    norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hN'.le
  rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
  linarith

/-- The kernels are small away from the real axis. -/
theorem norm_div_one_add_le {r : ℂ} (hr : ‖r‖ ≤ 1 / 2) : ‖r / (1 + r)‖ ≤ 2 * ‖r‖ := by
  have h : 1 / 2 ≤ ‖1 + r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-r)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg r]

/-- **Sums as integrals.** The sum over half-integers is the integral, up to the values on the
boundary of a rectangle weighted by `exp (-2 π N |y|)`. -/
theorem norm_sum_sub_integral_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N)
    {n m : ℕ} (hnm : n ≤ m) {S : ℝ}
    (hmem : ∀ z : ℂ, (n / N : ℝ) ≤ z.re → z.re ≤ (m / N : ℝ) → |z.im| ≤ 1 → z ∈ U)
    (hS : ∀ x y : ℝ, (n / N : ℝ) ≤ x → x ≤ m / N → |y| ≤ 1 → (x = n / N ∨ x = m / N ∨ |y| = 1) →
      ‖f (x + y * I)‖ * Real.exp (-(2 * Real.pi * N * |y|)) ≤ S) :
    ‖(∑ k ∈ Finset.Ico n m, f ((2 * k + 1) / (2 * N))) - N * ∫ x : ℝ in (n / N : ℝ)..m / N, f x‖ ≤
      N * (4 * S * (1 + (m / N - n / N))) := by
  have hπ := Real.pi_pos
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hab : (n / N : ℝ) ≤ m / N := by gcongr
  have h1 := norm_sum_sub_lines_le hU hf hN hnm one_pos (S := S) hmem fun x hx y hy =>
    hS x y (by rcases hx with rfl | rfl <;> linarith) (by rcases hx with rfl | rfl <;> linarith) hy
      (by tauto)
  have hsmall : Real.exp (-(2 * Real.pi * N)) ≤ 1 / 2 := by
    have h2 := Real.add_one_le_exp (2 * Real.pi * N)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by nlinarith [Real.two_le_pi])
  have hlow : ‖∫ x : ℝ in (n / N : ℝ)..m / N,
      f (x - (1 : ℝ) * I) * poleKernel N (x - (1 : ℝ) * I)‖ ≤ 2 * S * |(m / N - n / N : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have h2 := hS x (-1) hx.1.le hx.2 (by simp) (by simp)
    have h3 : ‖rootExp N (-(x - (1 : ℝ) * I))‖ = Real.exp (-(2 * Real.pi * N)) := by
      rw [norm_rootExp]
      simp
    rw [poleKernel_eq_below, norm_mul, norm_neg]
    refine (mul_le_mul_of_nonneg_left (norm_div_one_add_le (h3.trans_le hsmall))
      (norm_nonneg _)).trans ?_
    rw [h3]
    simp at h2 ⊢
    rw [← sub_eq_add_neg] at h2
    linarith
  have hup : ‖∫ x : ℝ in (n / N : ℝ)..m / N,
      f (x + (1 : ℝ) * I) * (1 + poleKernel N (x + (1 : ℝ) * I))‖ ≤
        2 * S * |(m / N - n / N : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have h2 := hS x 1 hx.1.le hx.2 (by simp) (by simp)
    have h3 : ‖rootExp N (x + (1 : ℝ) * I)‖ = Real.exp (-(2 * Real.pi * N)) := by
      rw [norm_rootExp]
      simp
    rw [poleKernel_eq_above (one_add_rootExp_ne_zero hN (Or.inl (by simp))), ← add_assoc,
      add_neg_cancel, zero_add, norm_mul]
    refine (mul_le_mul_of_nonneg_left (norm_div_one_add_le (h3.trans_le hsmall))
      (norm_nonneg _)).trans ?_
    rw [h3]
    simp at h2 ⊢
    linarith
  rw [abs_of_nonneg (by linarith)] at hlow hup
  have h2 := mul_le_mul_of_nonneg_left (norm_sub_le_of_le hlow hup) (norm_nonneg (N : ℂ))
  rw [← norm_mul] at h2
  refine (le_of_eq (congrArg _ ?_)).trans ((norm_add_le_of_le h1 h2).trans_eq ?_)
  · ring
  · rw [norm_natCast]
    ring

end KashaevVolumeConjecture.TwistKnots
