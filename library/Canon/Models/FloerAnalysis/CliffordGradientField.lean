/-
A gradient-like field of the three-sphere for the standard diagram of genus one.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A gradient-like field for the Clifford torus

With `P = x₀² + x₁²`, `Q = x₂² + x₃²` and a cutoff that is `1` for `P ≥ 3/4` and `0` for
`P ≤ 11/20`, the field raises `log (P / Q)` at speed two and turns the angle of `(x₀, x₁)` towards
zero where `P` is large and that of `(x₂, x₃)` towards `π` where `Q` is large.  Its zeros are a
source `(0,0,1,0)`, saddles `(0,0,-1,0)` and `(-1,0,0,0)` and a sink `(1,0,0,0)`, and a function
vanishing on the torus `P = Q` increases along it.

## Main definitions

* `FloerAnalysis.CliffordGradient.V`: the field in `ℝ⁴`.
* `FloerAnalysis.CliffordGradient.height`: the function increasing along it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real

noncomputable section

namespace FloerAnalysis.CliffordGradient

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The square of the length of `(x₀, x₁)`. -/
def normFst (x : E4) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The square of the length of `(x₂, x₃)`. -/
def normSnd (x : E4) : ℝ := x 2 ^ 2 + x 3 ^ 2

/-- The cutoff, `0` up to `11/20` and `1` from `3/4` on. -/
def cutoff (p : ℝ) : ℝ := smoothTransition ((p - 11 / 20) * 5)

/-- The cutoff over the square root: the speed of turning. -/
def speed (p : ℝ) : ℝ := cutoff p / √p

/-- The field in `ℝ⁴`. -/
def V (x : E4) : E4 :=
  !₂[normSnd x * x 0 + speed (normFst x) * x 1 ^ 2,
    normSnd x * x 1 - speed (normFst x) * x 0 * x 1,
    -normFst x * x 2 - speed (normSnd x) * x 3 ^ 2,
    -normFst x * x 3 + speed (normSnd x) * x 2 * x 3]

theorem V_apply_zero (x : E4) :
    V x 0 = normSnd x * x 0 + speed (normFst x) * x 1 ^ 2 := rfl

theorem V_apply_one (x : E4) :
    V x 1 = normSnd x * x 1 - speed (normFst x) * x 0 * x 1 := rfl

theorem V_apply_two (x : E4) :
    V x 2 = -normFst x * x 2 - speed (normSnd x) * x 3 ^ 2 := rfl

theorem V_apply_three (x : E4) :
    V x 3 = -normFst x * x 3 + speed (normSnd x) * x 2 * x 3 := rfl

theorem cutoff_eq_zero {p : ℝ} (h : p ≤ 11 / 20) : cutoff p = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_eq_one {p : ℝ} (h : 3 / 4 ≤ p) : cutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cutoff_nonneg (p : ℝ) : 0 ≤ cutoff p := smoothTransition.nonneg _

theorem cutoff_le_one (p : ℝ) : cutoff p ≤ 1 := smoothTransition.le_one _

theorem speed_eq_zero {p : ℝ} (h : p ≤ 11 / 20) : speed p = 0 := by
  rw [speed, cutoff_eq_zero h, zero_div]

theorem speed_eq_inv_sqrt {p : ℝ} (h : 3 / 4 ≤ p) : speed p = (√p)⁻¹ := by
  rw [speed, cutoff_eq_one h, one_div]

theorem speed_nonneg (p : ℝ) : 0 ≤ speed p := div_nonneg (cutoff_nonneg p) (sqrt_nonneg p)

theorem speed_mul_sqrt (p : ℝ) : speed p * √p = cutoff p := by
  rcases le_or_gt p (11 / 20) with h | h
  · rw [speed_eq_zero h, cutoff_eq_zero h, zero_mul]
  · exact div_mul_cancel₀ _ (sqrt_ne_zero'.2 (by linarith))

/-- The speed is smooth: it vanishes near zero. -/
theorem contDiff_speed : ContDiff ℝ ∞ speed := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge p (11 / 20) with h | h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds h) fun q hq => speed_eq_zero (le_of_lt hq))
  · exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul
      contDiff_const)).contDiffAt.div (contDiffAt_id.sqrt (by simp; linarith))
      (sqrt_ne_zero'.2 (by linarith))

theorem continuous_speed : Continuous speed := contDiff_speed.continuous

theorem contDiff_normFst : ContDiff ℝ ∞ normFst := by
  unfold normFst; fun_prop

theorem contDiff_normSnd : ContDiff ℝ ∞ normSnd := by
  unfold normSnd; fun_prop

/-- The field is smooth. -/
theorem contDiff_V : ContDiff ℝ ∞ V := by
  have := contDiff_speed.comp contDiff_normFst
  have := contDiff_speed.comp contDiff_normSnd
  have := contDiff_normFst
  have := contDiff_normSnd
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;>
    simp only [V, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

theorem normFst_add_normSnd (q : S3) : normFst q + normSnd q = 1 := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four q
  rw [normFst, normSnd]
  linarith

/-- The field is tangent to the sphere. -/
theorem inner_V (q : S3) :
    (q : E4) 0 * V q 0 + (q : E4) 1 * V q 1 + (q : E4) 2 * V q 2 + (q : E4) 3 * V q 3 = 0 := by
  rw [V_apply_zero, V_apply_one, V_apply_two, V_apply_three, normFst, normSnd]
  ring

/-- The field turns `P` at the speed `2 P Q`. -/
theorem sum_fst (x : E4) : x 0 * V x 0 + x 1 * V x 1 = normSnd x * normFst x := by
  rw [V_apply_zero, V_apply_one, normFst]
  ring

/-- The field turns `Q` at the speed `-2 P Q`. -/
theorem sum_snd (x : E4) : x 2 * V x 2 + x 3 * V x 3 = -(normFst x * normSnd x) := by
  rw [V_apply_two, V_apply_three, normSnd]
  ring

/-- The zeros of the field on the sphere are the four points on the two axes. -/
theorem V_eq_zero_iff (q : S3) : V q = 0 ↔
    ((q : E4) 1 = 0 ∧ (q : E4) 2 = 0 ∧ (q : E4) 3 = 0) ∨
      (q : E4) 0 = 0 ∧ (q : E4) 1 = 0 ∧ (q : E4) 3 = 0 := by
  have hs := normFst_add_normSnd q
  constructor
  · intro h
    have h1 := sum_fst (q : E4)
    rw [h] at h1
    simp only [PiLp.zero_apply, mul_zero, add_zero] at h1
    have hV0 : V q 0 = 0 := by rw [h]; rfl
    have hV2 : V q 2 = 0 := by rw [h]; rfl
    rcases mul_eq_zero.1 h1.symm with hq | hp
    · left
      have h2 : (q : E4) 2 = 0 ∧ (q : E4) 3 = 0 := by
        rw [normSnd] at hq
        constructor <;> nlinarith [sq_nonneg ((q : E4) 2), sq_nonneg ((q : E4) 3)]
      rw [V_apply_zero, hq, zero_mul, zero_add, speed_eq_inv_sqrt (by linarith)] at hV0
      refine ⟨?_, h2⟩
      rcases mul_eq_zero.1 hV0 with h0 | h0
      · exact absurd h0 (inv_ne_zero (sqrt_ne_zero'.2 (by linarith)))
      · exact pow_eq_zero_iff two_ne_zero |>.1 h0
    · right
      have h2 : (q : E4) 0 = 0 ∧ (q : E4) 1 = 0 := by
        rw [normFst] at hp
        constructor <;> nlinarith [sq_nonneg ((q : E4) 0), sq_nonneg ((q : E4) 1)]
      rw [V_apply_two, hp, neg_zero, zero_mul, zero_sub, neg_eq_zero,
        speed_eq_inv_sqrt (by linarith)] at hV2
      refine ⟨h2.1, h2.2, ?_⟩
      rcases mul_eq_zero.1 hV2 with h0 | h0
      · exact absurd h0 (inv_ne_zero (sqrt_ne_zero'.2 (by linarith)))
      · exact pow_eq_zero_iff two_ne_zero |>.1 h0
  · rintro (⟨h1, h2, h3⟩ | ⟨h0, h1, h3⟩) <;> ext i <;> fin_cases i <;>
      simp [V_apply_zero, V_apply_one, V_apply_two, V_apply_three, normFst, normSnd, *]

/-- A bound of the derivative of the speed on `[0, 1]`, plus twelve. -/
def weight : ℝ :=
  (isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_speed.continuous_deriv (by simp)).continuousOn
      : ∃ K, ∀ p ∈ Icc (0 : ℝ) 1, ‖deriv speed p‖ ≤ K).choose + 12

theorem abs_deriv_speed_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    |deriv speed p| ≤ weight - 12 := by
  rw [weight, add_sub_cancel_right]
  exact (isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_speed.continuous_deriv (by simp)).continuousOn
      : ∃ K, ∀ p ∈ Icc (0 : ℝ) 1, ‖deriv speed p‖ ≤ K).choose_spec p hp

theorem twelve_le_weight : 12 ≤ weight := by
  have := (abs_nonneg _).trans (abs_deriv_speed_le (left_mem_Icc.2 zero_le_one))
  linarith

/-- The function `c (P - Q) + ψ(P) cos φ₁ - ψ(Q) cos φ₂`. -/
def height (x : E4) : ℝ :=
  weight * (normFst x - normSnd x) + speed (normFst x) * x 0 - speed (normSnd x) * x 2

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height := by
  have := contDiff_speed.comp contDiff_normFst
  have := contDiff_speed.comp contDiff_normSnd
  have := contDiff_normFst
  have := contDiff_normSnd
  unfold height
  fun_prop

/-- A speed of turning times the square root dominates the coordinate. -/
theorem abs_speed_mul_le {p a : ℝ} (ha : a ^ 2 ≤ p) : |speed p * a| ≤ cutoff p := by
  rw [abs_mul, abs_of_nonneg (speed_nonneg p), ← speed_mul_sqrt]
  refine mul_le_mul_of_nonneg_left ?_ (speed_nonneg p)
  exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

/-- The height on the lower solid torus is negative and on the upper one positive. -/
theorem height_pos {q : S3} (h : normSnd q < normFst q) : 0 < height q := by
  have hs := normFst_add_normSnd q
  have h0 : speed (normSnd q) = 0 := speed_eq_zero (by linarith)
  rw [height, h0, zero_mul, sub_zero]
  have hb := abs_le.1 (abs_speed_mul_le (p := normFst q) (a := (q : E4) 0)
    (by rw [normFst]; nlinarith))
  have hw := twelve_le_weight
  rcases le_or_gt (normFst q) (11 / 20) with hp | hp
  · rw [speed_eq_zero hp, zero_mul, add_zero]
    exact mul_pos (by linarith) (by linarith)
  · nlinarith [cutoff_le_one (normFst q)]

theorem height_neg {q : S3} (h : normFst q < normSnd q) : height q < 0 := by
  have hs := normFst_add_normSnd q
  have h0 : speed (normFst q) = 0 := speed_eq_zero (by linarith)
  rw [height, h0, zero_mul, add_zero]
  have hb := abs_le.1 (abs_speed_mul_le (p := normSnd q) (a := (q : E4) 2)
    (by rw [normSnd]; nlinarith))
  have hw := twelve_le_weight
  rcases le_or_gt (normSnd q) (11 / 20) with hp | hp
  · rw [speed_eq_zero hp, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · nlinarith [cutoff_le_one (normSnd q)]

theorem height_eq_zero {q : S3} (h : normFst q = normSnd q) : height q = 0 := by
  have hs := normFst_add_normSnd q
  rw [height, speed_eq_zero (by linarith), speed_eq_zero (by linarith), h]
  ring

/-- Where the speed is not zero the other radius is small against the product. -/
theorem speed_mul_snd_le {p r a : ℝ} (hr : 0 ≤ r) (ha : a ^ 2 ≤ p) :
    -(2 * (p * r)) ≤ speed p * r * a := by
  have hp : 0 ≤ p := (sq_nonneg a).trans ha
  rcases le_or_gt p (11 / 20) with h | h
  · rw [speed_eq_zero h]
    simp only [zero_mul]
    nlinarith [mul_nonneg hp hr]
  · have hb := (abs_le.1 (abs_speed_mul_le ha)).1
    nlinarith [cutoff_le_one p, mul_le_mul_of_nonneg_right hb hr]

/-- The derivative of the height in the direction of the field. -/
theorem fderiv_height (x : E4) :
    fderiv ℝ height x (V x) =
      2 * normFst x * normSnd x * (2 * weight + deriv speed (normFst x) * x 0 +
          deriv speed (normSnd x) * x 2) + speed (normFst x) * V x 0 -
        speed (normSnd x) * V x 2 := by
  have hP : ∀ (i j : Fin 4), HasDerivAt
      (fun t : ℝ => (x i + t * V x i) ^ 2 + (x j + t * V x j) ^ 2)
      (2 * (x i * V x i + x j * V x j)) 0 := fun i j => by
    have hl : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => x k + t * V x k) (V x k) 0 := fun k => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V x k)).const_add (x k)
    exact (((hl i).pow 2).add ((hl j).pow 2)).congr_deriv (by simp; ring)
  have hl : ∀ k : Fin 4, HasDerivAt (fun t : ℝ => x k + t * V x k) (V x k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (V x k)).const_add (x k)
  have hs : ∀ p, HasDerivAt speed (deriv speed p) p := fun p =>
    (contDiff_speed.differentiable (by simp) p).hasDerivAt
  have h0 : ∀ (i j : Fin 4), HasDerivAt
      (fun t : ℝ => speed ((x i + t * V x i) ^ 2 + (x j + t * V x j) ^ 2))
      (deriv speed (x i ^ 2 + x j ^ 2) * (2 * (x i * V x i + x j * V x j))) 0 := fun i j =>
    (hs _).comp_of_eq 0 (hP i j) (by simp)
  have hline : HasDerivAt (fun t : ℝ => x + t • V x) (V x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V x)).const_add x
  have h1 : HasDerivAt (fun t : ℝ => height (x + t • V x)) (fderiv ℝ height x (V x)) 0 :=
    ((contDiff_height.differentiable (by simp) x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have h2 := ((((hP 0 1).sub (hP 2 3)).const_mul weight).add ((h0 0 1).mul (hl 0))).sub
    ((h0 2 3).mul (hl 2))
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp [height, normFst, normSnd]))
  rw [h3, sum_fst, sum_snd]
  simp [normFst, normSnd]
  ring

/-- On the circles `P = 0` and `Q = 0` the field vanishes where neither angle turns. -/
theorem V_eq_zero_of {q : S3} (h : normFst q * normSnd q = 0)
    (h1 : speed (normFst q) * (q : E4) 1 = 0) (h3 : speed (normSnd q) * (q : E4) 3 = 0) :
    V q = 0 := by
  have hs := normFst_add_normSnd q
  refine (V_eq_zero_iff q).2 ?_
  rcases mul_eq_zero.1 h with hp | hq
  · have h01 := (add_eq_zero_iff_of_nonneg (sq_nonneg ((q : E4) 0))
      (sq_nonneg ((q : E4) 1))).1 hp
    refine Or.inr ⟨pow_eq_zero_iff two_ne_zero |>.1 h01.1, pow_eq_zero_iff two_ne_zero |>.1 h01.2,
      (mul_eq_zero.1 h3).resolve_left ?_⟩
    rw [speed_eq_inv_sqrt (by linarith)]
    exact inv_ne_zero (sqrt_ne_zero'.2 (by linarith))
  · have h23 := (add_eq_zero_iff_of_nonneg (sq_nonneg ((q : E4) 2))
      (sq_nonneg ((q : E4) 3))).1 hq
    refine Or.inl ⟨(mul_eq_zero.1 h1).resolve_left ?_, pow_eq_zero_iff two_ne_zero |>.1 h23.1,
      pow_eq_zero_iff two_ne_zero |>.1 h23.2⟩
    rw [speed_eq_inv_sqrt (by linarith)]
    exact inv_ne_zero (sqrt_ne_zero'.2 (by linarith))

/-- The height increases along the field off its zeros. -/
theorem height_increases {q : S3} (hq : V q ≠ 0) : 0 < fderiv ℝ height (q : E4) (V q) := by
  have hs := normFst_add_normSnd q
  have hP0 : 0 ≤ normFst (q : E4) := by rw [normFst]; positivity
  have hQ0 : 0 ≤ normSnd (q : E4) := by rw [normSnd]; positivity
  have hsq := Manifold.sum_sq_of_mem_sphere_fin_four q
  have hx0 : |(q : E4) 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [sq_nonneg ((q : E4) 1), sq_nonneg ((q : E4) 2), sq_nonneg ((q : E4) 3)])
  have hx2 : |(q : E4) 2| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by
    nlinarith [sq_nonneg ((q : E4) 1), sq_nonneg ((q : E4) 0), sq_nonneg ((q : E4) 3)])
  have hA := abs_deriv_speed_le (p := normFst q) ⟨hP0, by linarith⟩
  have hB := abs_deriv_speed_le (p := normSnd q) ⟨hQ0, by linarith⟩
  have e0 : |deriv speed (normFst q) * (q : E4) 0| ≤ weight - 12 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hx0).trans hA
  have e2 : |deriv speed (normSnd q) * (q : E4) 2| ≤ weight - 12 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hx2).trans hB
  have h0 := speed_mul_snd_le (p := normFst q) (a := (q : E4) 0) hQ0
    (by rw [normFst]; nlinarith)
  have h2 := speed_mul_snd_le (p := normSnd q) (a := (q : E4) 2) hP0
    (by rw [normSnd]; nlinarith)
  have hpq : 0 ≤ normFst (q : E4) * normSnd (q : E4) := mul_nonneg hP0 hQ0
  have key : normFst (q : E4) * normSnd (q : E4) * 44 +
      ((speed (normFst q) * (q : E4) 1) ^ 2 + (speed (normSnd q) * (q : E4) 3) ^ 2) ≤
      fderiv ℝ height (q : E4) (V q) := by
    rw [fderiv_height, V_apply_zero, V_apply_two]
    nlinarith [mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.1 e0).1 (abs_le.1 e2).1) (mul_nonneg zero_le_two hpq)]
  refine lt_of_lt_of_le ?_ key
  rcases hpq.lt_or_eq with h | h
  · linarith [sq_nonneg (speed (normFst q) * (q : E4) 1),
      sq_nonneg (speed (normSnd q) * (q : E4) 3)]
  · refine lt_of_le_of_ne ?_ fun he => hq ?_
    · nlinarith [sq_nonneg (speed (normFst q) * (q : E4) 1),
        sq_nonneg (speed (normSnd q) * (q : E4) 3)]
    rw [← h, zero_mul, zero_add] at he
    obtain ⟨h1, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 he.symm
    exact V_eq_zero_of h.symm (pow_eq_zero_iff two_ne_zero |>.1 h1)
      (pow_eq_zero_iff two_ne_zero |>.1 h3)

end FloerAnalysis.CliffordGradient
