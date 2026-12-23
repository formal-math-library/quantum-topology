/-
The energy behind the radial profile of the model knot solution.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The energy of a system of Toda type on the half line

For vectors `h a` of a Euclidean space `V` and weights `c a ≥ 0` the system
`W'' = source c h m s W` is the Euler-Lagrange equation of a strictly convex energy in the velocity
`W' ∈ L²(0, ∞)`.  Almost minimisers over growing intervals form a Cauchy sequence, and their limit
satisfies the equation against tent functions (`exists_weak`).
-/

open scoped RealInnerProductSpace Topology
open Real Set Filter MeasureTheory

namespace KapustinWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι]

namespace Toda

variable {c : ι → ℝ} {h : ι → V} {m : ι → ℕ}

/-- The right hand side of the equation for `W = q - log (sinh s) • v₀ - s • η`. -/
noncomputable def source (c : ι → ℝ) (h : ι → V) (m : ι → ℕ) (s : ℝ) (y : V) : V :=
  ∑ a, (c a / sinh s ^ 2 * (1 - exp (-2 * m a * s) * exp (-2 * ⟪h a, y⟫))) • h a

/-- The density whose gradient in `y` is `source c h m s y`, vanishing at `y = 0`. -/
noncomputable def density (c : ι → ℝ) (h : ι → V) (m : ι → ℕ) (s : ℝ) (y : V) : ℝ :=
  ∑ a, c a / sinh s ^ 2 * (⟪h a, y⟫ + exp (-2 * m a * s) * (exp (-2 * ⟪h a, y⟫) - 1) / 2)

theorem continuousOn_source {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ} {y : X → V}
    (hf : ContinuousOn f S) (hpos : ∀ x ∈ S, 0 < f x) (hy : ContinuousOn y S) :
    ContinuousOn (fun x => source c h m (f x) (y x)) S :=
  continuousOn_finsetSum _ fun a _ => by
    have : ∀ x ∈ S, sinh (f x) ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (sinh_pos_iff.2 (hpos x hx)).ne'
    fun_prop (disch := assumption)

theorem continuousOn_density {y : ℝ → V} (hy : ContinuousOn y (Ioi 0)) :
    ContinuousOn (fun s => density c h m s (y s)) (Ioi 0) :=
  continuousOn_finsetSum _ fun a _ => by
    have : ∀ s ∈ Ioi (0 : ℝ), sinh s ^ 2 ≠ 0 := fun s hs => pow_ne_zero 2 (sinh_pos_iff.2 hs).ne'
    fun_prop (disch := assumption)

theorem density_add_sub_le (hc : ∀ a, 0 ≤ c a) (s : ℝ) (y d : V) :
    density c h m s (y + d) - density c h m s y ≤ ⟪d, source c h m s (y + d)⟫ := by
  simp only [density, source, inner_sum, real_inner_smul_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [real_inner_comm (h a) d, ← mul_sub]
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (div_nonneg (hc a) (sq_nonneg _)))
    (mul_assoc _ _ _).symm
  have hb := exp_pos (-2 * (m a : ℝ) * s)
  have he : exp (-2 * ⟪h a, y + d⟫) * exp (2 * ⟪h a, d⟫) = exp (-2 * ⟪h a, y⟫) := by
    rw [← exp_add, inner_add_right]; congr 1; ring
  rw [inner_add_right] at he ⊢
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (2 * ⟪h a, d⟫))
    (mul_pos hb (exp_pos (-2 * (⟪h a, y⟫ + ⟪h a, d⟫)))).le]

theorem density_midpoint_le (hc : ∀ a, 0 ≤ c a) (s : ℝ) (y y' : V) :
    density c h m s ((1 / 2 : ℝ) • (y + y')) ≤ (density c h m s y + density c h m s y') / 2 := by
  simp only [density, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add, mul_div_assoc (c a / sinh s ^ 2), real_inner_smul_right, inner_add_right]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hc a) (sq_nonneg _))
  have he : ∀ x : ℝ, exp (-2 * x) = exp (-x) ^ 2 := fun x => by rw [sq, ← exp_add]; ring_nf
  have hp : exp (-2 * (1 / 2 * (⟪h a, y⟫ + ⟪h a, y'⟫))) = exp (-⟪h a, y⟫) * exp (-⟪h a, y'⟫) := by
    rw [← exp_add]; ring_nf
  rw [hp, he, he]
  nlinarith [mul_nonneg (exp_pos (-2 * (m a : ℝ) * s)).le
    (sq_nonneg (exp (-⟪h a, y⟫) - exp (-⟪h a, y'⟫)))]

/-- `√s / (1 + √s)`, whose derivative dominates `s^(3/2) / sinh s ^ 2`. -/
noncomputable def weight (s : ℝ) : ℝ := √s / (1 + √s)

theorem hasDerivAt_weight {s : ℝ} (hs : 0 < s) :
    HasDerivAt weight (1 / (2 * √s * (1 + √s) ^ 2)) s := by
  have := (hasDerivAt_sqrt hs.ne').div ((hasDerivAt_sqrt hs.ne').const_add 1)
    (by positivity)
  refine this.congr_deriv ?_
  field_simp
  ring

theorem mul_sqrt_div_sinh_sq_le {s : ℝ} (hs : 0 < s) :
    s * √s / sinh s ^ 2 ≤ 18 * (1 / (2 * √s * (1 + √s) ^ 2)) := by
  have h3 : s + s ^ 3 / 6 ≤ sinh s := by
    refine le_trans (le_of_eq ?_) (sum_le_hasSum (Finset.range 2) (fun i _ => by positivity)
      (Real.hasSum_sinh s))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hr := sq_sqrt hs.le
  rw [mul_one_div, div_le_div_iff₀ (pow_pos (sinh_pos_iff.2 hs) 2) (by positivity)]
  rw [show s * √s * (2 * √s * (1 + √s) ^ 2) = 2 * (√s ^ 2) * s * (1 + 2 * √s + √s ^ 2) by ring, hr]
  nlinarith [pow_le_pow_left₀ (by positivity) h3 2, mul_nonneg (sq_nonneg s) (sq_nonneg (√s - 1)),
    mul_nonneg (sq_nonneg s) (sq_nonneg (s - 1)), pow_nonneg hs.le 6, pow_nonneg hs.le 4]

theorem le_density (hc : ∀ a, 0 ≤ c a) {s R : ℝ} (hs : 0 < s) {y : V}
    (hy : ‖y‖ ≤ R * √s) :
    -((36 * ∑ a, c a * m a * ‖h a‖) * R) * (1 / (2 * √s * (1 + √s) ^ 2)) ≤
      density c h m s y := by
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_left ((norm_nonneg y).trans hy) (sqrt_pos.2 hs)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  set b := exp (-2 * (m a : ℝ) * s)
  have hb : 1 - b ≤ 2 * m a * s := by linarith [add_one_le_exp (-2 * (m a : ℝ) * s)]
  have hb1 : 0 ≤ 1 - b := sub_nonneg.2 (exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ m a * s := mul_nonneg (Nat.cast_nonneg _) hs.le
    linarith))
  have hb0 : 0 ≤ b := (exp_pos _).le
  have hx : -(‖h a‖ * (R * √s)) ≤ ⟪h a, y⟫ :=
    (neg_le_neg (mul_le_mul_of_nonneg_left hy (norm_nonneg _))).trans
      (abs_le.1 (abs_real_inner_le_norm _ _)).1
  have hG : -(2 * m a * ‖h a‖ * R * (s * √s)) ≤
      ⟪h a, y⟫ + b * (exp (-2 * ⟪h a, y⟫) - 1) / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-2 * ⟪h a, y⟫)) hb0,
      mul_le_mul_of_nonneg_left hx hb1, mul_le_mul_of_nonneg_right hb
        (mul_nonneg (norm_nonneg (h a)) (mul_nonneg hR (sqrt_nonneg s)))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (div_nonneg (hc a) (sq_nonneg _)))
  have := mul_le_mul_of_nonneg_left (mul_sqrt_div_sinh_sq_le hs)
    (show 0 ≤ 2 * c a * m a * ‖h a‖ * R from mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg zero_le_two (hc a)) (Nat.cast_nonneg _)) (norm_nonneg _)) hR)
  field_simp at this ⊢
  linarith

section Hilbert

/-- The space `L²(0, ∞)` of velocities. -/
noncomputable abbrev Velocity (V : Type*) [NormedAddCommGroup V] :=
  Lp V 2 (volume.restrict (Ioi (0 : ℝ)))

/-- The velocity equal to `z` on `(0, s]` and to `0` beyond. -/
noncomputable def step (s : ℝ) (z : V) : Velocity V :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := s))
    (ne_top_of_le_ne_top measure_Ioc_lt_top.ne (Measure.restrict_apply_le _ _)) z

variable [CompleteSpace V]

/-- The primitive of a velocity vanishing at `0`. -/
noncomputable def prim (v : Velocity V) (s : ℝ) : V :=
  ∫ t in Ioc 0 s, v t ∂volume.restrict (Ioi 0)

theorem inner_step (s : ℝ) (z : V) (v : Velocity V) : ⟪step s z, v⟫ = ⟪z, prim v s⟫ :=
  L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ _ _ z v

theorem inner_step_step {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (y z : V) :
    ⟪step s y, step r z⟫ = min s r * ⟪y, z⟫ := by
  rw [step, step, L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ) measurableSet_Ioc
    measurableSet_Ioc _ _, smul_eq_mul, measureReal_def,
    Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc),
    inter_eq_left.2 (inter_subset_left.trans Ioc_subset_Ioi_self), Ioc_inter_Ioc,
    Real.volume_Ioc]
  simp [ENNReal.toReal_min, hs, hr]

theorem prim_add_smul (v e : Velocity V) (t s : ℝ) :
    prim (v + t • e) s = prim v s + t • prim e s :=
  ext_inner_left ℝ fun z => by
    simp [← inner_step, inner_add_right, real_inner_smul_right]

theorem norm_prim_sub_le (v : Velocity V) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ‖prim v s - prim v r‖ ≤ ‖v‖ * √|s - r| := by
  set D := prim v s - prim v r
  have h1 : ‖D‖ * ‖D‖ ≤ ‖step s D - step r D‖ * ‖v‖ := by
    refine le_trans (le_of_eq ?_) (real_inner_le_norm _ _)
    rw [inner_sub_left, inner_step, inner_step, ← inner_sub_right, real_inner_self_eq_norm_mul_norm]
  have h2 : ‖step s D - step r D‖ = √|s - r| * ‖D‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner D,
      ← sqrt_mul (abs_nonneg _)]
    congr 1
    simp only [inner_sub_left, inner_sub_right, inner_step_step hs hr, inner_step_step hr hs,
      inner_step_step hs hs, inner_step_step hr hr, min_self, min_comm r s]
    rcases le_total s r with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.2 hle)]; ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.2 hle)]; ring
  rcases (norm_nonneg D).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by rw [h2] at h1; linarith) h0

omit [CompleteSpace V] in
theorem prim_zero_right (v : Velocity V) : prim v 0 = 0 := by simp [prim]

theorem norm_prim_le (v : Velocity V) {s : ℝ} (hs : 0 ≤ s) : ‖prim v s‖ ≤ ‖v‖ * √s := by
  simpa [prim_zero_right, abs_of_nonneg hs] using norm_prim_sub_le v hs le_rfl

theorem continuous_prim_max {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun w : Velocity V × ℝ => prim w.1 (max p w.2) := by
  refine continuous_iff_continuousAt.2 fun w₀ => ?_
  set r : ℝ → ℝ := fun s => max p s
  have hr : ∀ s, 0 ≤ r s := fun s => hp.trans (le_max_left _ _)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_)
    (g := fun w => ‖w.1 - w₀.1‖ * √(r w.2) + ‖w₀.1‖ * √|r w.2 - r w₀.2|) ?_)
  · have hlin : prim w.1 (r w.2) - prim w₀.1 (r w.2) = prim (w.1 - w₀.1) (r w.2) :=
      ext_inner_left ℝ fun z => by simp [inner_sub_right, ← inner_step]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (prim w₀.1 (r w.2)) _).trans ?_
    rw [hlin]
    exact add_le_add (norm_prim_le _ (hr _)) (norm_prim_sub_le _ (hr _) (hr _))
  · exact (Continuous.tendsto (by fun_prop) w₀).trans (by simp)

theorem continuousOn_prim (v : Velocity V) : ContinuousOn (prim v) (Ioi 0) :=
  (((continuous_prim_max le_rfl).comp (continuous_const.prodMk continuous_id)).continuousOn).congr
    fun s (hs : 0 < s) => (congrArg (prim v) (max_eq_right hs.le)).symm

theorem intervalIntegrable_density (u : Velocity V) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    IntervalIntegrable (fun s => density c h m s (prim u s)) volume p q :=
  ((continuousOn_density (continuousOn_prim u)).mono
    fun _ hs => hp.trans_le (by simpa [hpq] using hs.1)).intervalIntegrable

/-- The energy of a velocity, truncated to `[1 / (n + 1), n + 1]`. -/
noncomputable def energy (c : ι → ℝ) (h : ι → V) (m : ι → ℕ) (n : ℕ) (u : Velocity V) : ℝ :=
  ‖u‖ ^ 2 / 2 + ∫ s in ((n : ℝ) + 1)⁻¹..(n : ℝ) + 1, density c h m s (prim u s)

/-- Almost minimisers of the truncated energies converge. -/
theorem exists_tendsto_almostMinimiser (hc : ∀ a, 0 ≤ c a) :
    ∃ (v : ℕ → Velocity V) (L : Velocity V), Tendsto v atTop (𝓝 L) ∧
      ∀ n u, energy c h m n (v n) ≤ energy c h m n u + 1 / ((n : ℝ) + 1) := by
  set A : ℝ := 36 * ∑ a, c a * m a * ‖h a‖
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg (hc a) (Nat.cast_nonneg _)) (norm_nonneg _))
  set P : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  set Q : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hP : ∀ n, 0 < P n := fun n => by positivity
  have hPQ : ∀ n, P n ≤ Q n := fun n =>
    (inv_le_one_of_one_le₀ (by simp)).trans (by simp [Q])
  set K : ℕ → Velocity V → ℝ := energy c h m
  set τ : ℕ → ℝ := fun n => weight (Q n) - weight (P n)
  have hτ : ∀ n, τ n ≤ 1 := fun n => by
    have h1 : weight (Q n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h2 : 0 ≤ weight (P n) := div_nonneg (sqrt_nonneg _) (by positivity)
    simp only [τ]; linarith
  have hlow : ∀ (u : Velocity V) {R p q : ℝ}, ‖u‖ ≤ R → 0 < p → p ≤ q →
      -(A * R) * (weight q - weight p) ≤ ∫ s in p..q, density c h m s (prim u s) :=
    fun u {R p q} hu hp hpq => by
    have hpos : ∀ {s}, s ∈ uIcc p q → 0 < s := fun hs => hp.trans_le (by simpa [hpq] using hs.1)
    have hint : IntervalIntegrable (fun s => 1 / (2 * √s * (1 + √s) ^ 2)) volume p q :=
      ContinuousOn.intervalIntegrable fun s hs => by
        have := hpos hs
        exact (ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity)))
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hasDerivAt_weight (hpos hs))
      hint, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hpq (hint.const_mul _)
      (intervalIntegrable_density u hp hpq) fun s hs => le_density hc (hp.trans_le hs.1)
        ((norm_prim_le u (hp.trans_le hs.1).le).trans
          (mul_le_mul_of_nonneg_right hu (sqrt_nonneg s)))
  have hKlow : ∀ n u, ‖u‖ ^ 2 / 2 - A * ‖u‖ ≤ K n u := fun n u => by
    have := hlow u le_rfl (hP n) (hPQ n)
    have := mul_le_mul_of_nonneg_left (hτ n) (mul_nonneg hA (norm_nonneg u))
    simp only [K, energy, τ, P, Q] at *
    linarith
  have hbdd : ∀ n, BddBelow (range (K n)) := fun n =>
    ⟨-A ^ 2 / 2, forall_mem_range.2 fun u => by nlinarith [hKlow n u, sq_nonneg (‖u‖ - A)]⟩
  set μ : ℕ → ℝ := fun n => ⨅ u, K n u
  have hμ0 : ∀ n, μ n ≤ 0 := fun n => (ciInf_le (hbdd n) 0).trans_eq (by
    have h0 : ∀ s, prim (0 : Velocity V) s = 0 := fun s =>
      ext_inner_left ℝ fun z => by simp [← inner_step]
    simp [K, energy, h0, density])
  set R : ℝ := 2 * A + 2
  have hR : ∀ n u, K n u ≤ 1 → ‖u‖ ≤ R := fun n u hu => by
    nlinarith [hKlow n u, norm_nonneg u]
  have hmono : ∀ {n k}, n ≤ k → ∀ u, ‖u‖ ≤ R → K n u ≤ K k u + A * R * (τ k - τ n) :=
    fun {n k} hnk u hu => by
    have hPm : P k ≤ P n := inv_anti₀ (by positivity) (by simpa using hnk)
    have hQm : Q n ≤ Q k := by simpa [Q] using hnk
    have hi := fun {p q : ℝ} => intervalIntegrable_density (c := c) (h := h) (m := m) u (p := p)
      (q := q)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hi (hP k) hPm) (hi (hP n) (hPQ n))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hi (hP k) (hPm.trans (hPQ n))) (hi ((hP n).trans_le (hPQ n)) hQm)
    have h3 := hlow u hu (hP k) hPm
    have h4 := hlow u hu ((hP n).trans_le (hPQ n)) hQm
    simp only [K, energy, τ, P, Q] at *
    linarith
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n ∧ ε n ≤ 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩
  choose v hv using fun n => exists_lt_of_ciInf_lt (f := K n)
    (show ⨅ u, K n u < μ n + ε n from lt_add_of_pos_right _ (hε n).1)
  have hvR : ∀ n, ‖v n‖ ≤ R := fun n => hR n _ (by linarith [hv n, hμ0 n, (hε n).2])
  set a : ℕ → ℝ := fun n => μ n + A * R * τ n
  have ha : Monotone a := fun n k hnk => le_of_forall_pos_le_add fun δ hδ => by
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (f := K k)
      (show ⨅ u, K k u < μ k + min δ 1 from lt_add_of_pos_right _ (lt_min hδ one_pos))
    have := hmono hnk u (hR k u (by linarith [hμ0 k, min_le_right δ 1]))
    have := ciInf_le (hbdd n) u
    simp only [a, μ] at *
    linarith [min_le_left δ 1]
  have haB : BddAbove (range a) := ⟨A * R, forall_mem_range.2 fun n => by
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hvR n)
    simp only [a]; linarith [hμ0 n, mul_le_mul_of_nonneg_left (hτ n) (mul_nonneg hA hR0)]⟩
  have hmid : ∀ {n k}, n ≤ k → ‖v n - v k‖ ^ 2 ≤ 4 * (a k - a n + ε n + ε k) :=
    fun {n k} hnk => by
    set w := (1 / 2 : ℝ) • (v n + v k)
    have hpw : ∀ s, prim w s = (1 / 2 : ℝ) • (prim (v n) s + prim (v k) s) := fun s =>
      ext_inner_left ℝ fun z => by simp [w, ← inner_step, inner_add_right, real_inner_smul_right]
    have hi := fun x => intervalIntegrable_density (c := c) (h := h) (m := m) x (hP n) (hPQ n)
    have hI : (∫ s in P n..Q n, density c h m s (prim w s)) ≤
        ((∫ s in P n..Q n, density c h m s (prim (v n) s)) +
          ∫ s in P n..Q n, density c h m s (prim (v k) s)) / 2 := by
      rw [← intervalIntegral.integral_add (hi _) (hi _), ← intervalIntegral.integral_div]
      exact intervalIntegral.integral_mono_on (hPQ n) (hi _) (((hi _).add (hi _)).div_const 2)
        fun s _ => (hpw s).symm ▸ density_midpoint_le hc s _ _
    have hw : ‖w‖ = ‖v n + v k‖ / 2 := by
      rw [show w = (1 / 2 : ℝ) • (v n + v k) from rfl, norm_smul]; norm_num; ring
    have hpar := parallelogram_law_with_norm ℝ (v n) (v k)
    have hKw : K n w ≤ (K n (v n) + K n (v k)) / 2 - ‖v n - v k‖ ^ 2 / 8 := by
      simp only [K, energy, P, Q, hw] at hI ⊢
      linear_combination hI + (1 / 8 : ℝ) * hpar
    have h1 : μ n ≤ K n w := ciInf_le (hbdd n) w
    simp only [a]
    linarith [hmono hnk (v k) (hvR k), hv n, hv k]
  obtain ⟨L, hL⟩ : ∃ L, Tendsto v atTop (𝓝 L) := by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
      (fun N => √(4 * ((⨆ n, a n) - a N + 2 * ε N))) (fun n k N hn hk => ?_) ?_)
    · have hεm : ∀ {i}, N ≤ i → ε i ≤ ε N := fun hi =>
        one_div_le_one_div_of_le (by positivity) (by simpa using hi)
      refine le_sqrt_of_sq_le ?_
      rcases le_total n k with hnk | hnk
      · rw [dist_eq_norm]
        linarith [hmid hnk, le_ciSup haB k, ha hn, hεm hn, hεm hk]
      · rw [dist_comm, dist_eq_norm]
        linarith [hmid hnk, le_ciSup haB n, ha hk, hεm hn, hεm hk]
    · have := ((tendsto_const_nhds (x := ⨆ n, a n)).sub (tendsto_atTop_ciSup ha haB)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      simpa [ε] using (this.const_mul 4).sqrt
  exact ⟨v, L, hL, fun n u => by linarith [hv n, ciInf_le (hbdd n) u]⟩

/-- The weak equation: the limit of almost minimisers of the truncated energies is critical for
variations whose primitive is a tent function. -/
theorem exists_weak (hc : ∀ a, 0 ≤ c a) :
    ∃ v : Velocity V, ∀ p r q : ℝ, 0 < p → p ≤ r → r ≤ q →
      (q - r) • (prim v r - prim v p) - (r - p) • (prim v q - prim v r) +
        (∫ s in p..q, ((q - r) * (min s r - min s p) - (r - p) * (min s q - min s r)) •
          source c h m s (prim v s)) = 0 := by
  obtain ⟨v, L, hL, hv⟩ := exists_tendsto_almostMinimiser (h := h) (m := m) hc
  refine ⟨L, fun p r q hp hpr hrq => ?_⟩
  set T : ℝ → ℝ := fun s => (q - r) * (min s r - min s p) - (r - p) * (min s q - min s r)
  refine ext_inner_left ℝ fun z => ?_
  set e : Velocity V := (q - r) • (step r z - step p z) - (r - p) • (step q z - step r z)
  have hr0 : 0 < r := hp.trans_le hpr
  have hq0 : 0 < q := hr0.trans_le hrq
  have he : ∀ {s : ℝ}, 0 ≤ s → prim e s = T s • z := fun {s} hs => ext_inner_left ℝ fun y => by
    simp [← inner_step, e, T, inner_sub_right, real_inner_smul_right, inner_step_step hs hp.le,
      inner_step_step hs hr0.le, inner_step_step hs hq0.le]
    ring
  set g : Velocity V → ℝ → ℝ := fun u s =>
    T s * ⟪z, source c h m (max p s) (prim u (max p s))⟫
  have hT : Continuous T := by simp only [T]; fun_prop
  have hg : Continuous (Function.uncurry g) := by
    show Continuous fun w : Velocity V × ℝ =>
      T w.2 * ⟪z, source c h m (max p w.2) (prim w.1 (max p w.2))⟫
    refine Continuous.mul (hT.comp continuous_snd) (Continuous.inner continuous_const ?_)
    exact continuousOn_univ.1 (continuousOn_source
      (continuous_const.max continuous_snd).continuousOn
      (fun w _ => hp.trans_le (le_max_left p w.2)) (continuous_prim_max hp.le).continuousOn)
  set Φ : Velocity V × ℝ → ℝ := fun w =>
    ⟪w.1, e⟫ + w.2 / 2 * ‖e‖ ^ 2 + ∫ s in p..q, g (w.1 + w.2 • e) s
  have hΦ : Continuous Φ := ((continuous_fst.inner continuous_const).add (by fun_prop)).add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg p q).comp
      (by fun_prop))
  have hvar : ∀ t : ℝ, ∀ᶠ n : ℕ in atTop, -(1 / ((n : ℝ) + 1)) ≤ t * Φ (v n, t) := fun t => by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max p⁻¹ q)]
      with n hn
    set P : ℝ := ((n : ℝ) + 1)⁻¹
    set Q : ℝ := (n : ℝ) + 1
    have hP : 0 < P := by positivity
    have hn₁ : P ≤ p := inv_le_of_inv_le₀ hp (by linarith [le_max_left p⁻¹ q])
    have hn₂ : q ≤ Q := by simp only [Q]; linarith [le_max_right p⁻¹ q]
    have hpq := hpr.trans hrq
    have hPQ : P ≤ Q := hn₁.trans (hpq.trans hn₂)
    set D : ℝ → ℝ := fun s =>
      density c h m s (prim (v n + t • e) s) - density c h m s (prim (v n) s)
    have hi : ∀ {p' q' : ℝ}, 0 < p' → p' ≤ q' → IntervalIntegrable D volume p' q' :=
      fun hp' hpq' => (intervalIntegrable_density _ hp' hpq').sub
        (intervalIntegrable_density _ hp' hpq')
    have hout : ∀ s, 0 ≤ s → (s ≤ p ∨ q ≤ s) → D s = 0 := fun s hs hsT => by
      have : T s = 0 := by
        rcases hsT with h1 | h1
        · simp [T, h1, h1.trans hpr, h1.trans hpq]
        · simp [T, h1, hrq.trans h1, hpq.trans h1]; ring
      simp [D, prim_add_smul, he hs, this]
    have hsplit : ∫ s in P..Q, D s = ∫ s in p..q, D s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi hP hn₁)
          (hi hp (hpq.trans hn₂)),
        ← intervalIntegral.integral_add_adjacent_intervals (hi hp hpq) (hi hq0 hn₂),
        intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_,
        intervalIntegral.integral_congr (a := q) (g := fun _ => (0 : ℝ)) fun s hs => ?_]
      · simp
      · rw [uIcc_of_le hn₂] at hs; exact hout s (hq0.le.trans hs.1) (Or.inr hs.1)
      · rw [uIcc_of_le hn₁] at hs; exact hout s (hP.le.trans hs.1) (Or.inl hs.2)
    have hle : ∫ s in p..q, D s ≤ t * ∫ s in p..q, g (v n + t • e) s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hpq (hi hp hpq)
        ((hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable p q |>.const_mul t)
        fun s hs => ?_
      refine (le_of_eq ?_).trans ((density_add_sub_le (h := h) (m := m) hc s (prim (v n) s)
        (t • prim e s)).trans_eq ?_)
      · simp [D, prim_add_smul]
      · simp [g, max_eq_right hs.1, prim_add_smul, he (hp.le.trans hs.1), real_inner_smul_left]
    have h1 := hv n (v n + t • e)
    rw [← hsplit, intervalIntegral.integral_sub (intervalIntegrable_density _ hP hPQ)
      (intervalIntegrable_density _ hP hPQ)] at hle
    simp only [energy, P, Q, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, sq_abs,
      Real.norm_eq_abs, Φ] at *
    linarith
  have hsign : ∀ t : ℝ, 0 ≤ t * Φ (L, t) := fun t => by
    refine le_of_tendsto_of_tendsto ?_ (((hΦ.tendsto _).comp (hL.prodMk_nhds
      tendsto_const_nhds)).const_mul t) (hvar t)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hc0 : Tendsto (fun t => Φ (L, t)) (𝓝 0) (𝓝 (Φ (L, 0))) :=
    (hΦ.comp (continuous_const.prodMk continuous_id)).tendsto 0
  have h0 : Φ (L, 0) = 0 := le_antisymm
    (le_of_tendsto (hc0.mono_left (nhdsWithin_le_nhds (s := Iio 0))) <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact nonpos_of_mul_nonneg_right (hsign t) ht)
    (ge_of_tendsto (hc0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact nonneg_of_mul_nonneg_right (hsign t) ht)
  have hTi : IntervalIntegrable (fun s => T s • source c h m s (prim L s)) volume p q :=
    ((hT.continuousOn.smul
      (continuousOn_source continuousOn_id (fun _ hs => hs) (continuousOn_prim L))).mono
      fun _ hs => hp.trans_le (by simpa [hpr.trans hrq] using hs.1)).intervalIntegrable
  rw [inner_zero_right, ← h0, inner_add_right, ← innerSL_apply_apply ℝ z (∫ s in p..q, _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hTi]
  simp only [Φ, zero_div, zero_mul, add_zero, zero_smul]
  congr 1
  · rw [real_inner_comm e L]
    simp [e, inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      inner_step]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (hpr.trans hrq)] at hs
    simp [g, T, max_eq_right hs.1]

end Hilbert

end Toda

end KapustinWitten
