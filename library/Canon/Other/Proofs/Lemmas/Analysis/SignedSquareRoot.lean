import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth square roots across double zeros

By the lemma of Hadamard a smooth function with a non-degenerate double zero is a square times a
positive smooth function. So a periodic function that is positive apart from one such zero a
period is the square of a smooth function, which changes sign at each zero.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Canon

/-- The segment integrals that occur in the lemma of Hadamard are smooth in the end of the
segment. -/
theorem contDiff_integral_segment (a : ℝ) :
    ∀ (n k : ℕ) {F : ℝ → ℝ}, ContDiff ℝ ∞ F →
      ContDiff ℝ n fun x => ∫ s in (0 : ℝ)..1, s ^ k * F (a + s * (x - a)) := by
  intro n
  induction n with
  | zero =>
    intro k F hF
    simp only [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((continuous_snd.pow k).mul (hF.continuous.comp (by fun_prop))) 0 1
  | succ n ih =>
    intro k F hF
    have hd := contDiff_infty_iff_deriv.1 hF
    have key : ∀ x : ℝ, HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, s ^ k * F (a + s * (x - a)))
        (∫ s in (0 : ℝ)..1, s ^ (k + 1) * deriv F (a + s * (x - a))) x := fun x => by
      have hc : ∀ y : ℝ, Continuous fun s : ℝ => s ^ k * F (a + s * (y - a)) := fun y =>
        (continuous_pow k).mul (hF.continuous.comp (by fun_prop))
      have hc' : Continuous fun p : ℝ × ℝ => p.2 ^ (k + 1) * deriv F (a + p.2 * (p.1 - a)) :=
        (continuous_snd.pow _).mul (hd.2.continuous.comp (by fun_prop))
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := (0 : ℝ))
        (b := 1))).exists_bound_of_continuousOn hc'.continuousOn
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (bound := fun _ => C) (Metric.closedBall_mem_nhds x one_pos)
        (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
        ((hc x).intervalIntegrable 0 1)
        ((hc'.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
        (ae_of_all _ fun s hs y hy => hC (y, s) ⟨hy, uIoc_subset_uIcc hs⟩)
        intervalIntegrable_const (ae_of_all _ fun s _ y _ => ?_)).2
      have h := ((hd.1 _).hasDerivAt.comp y
        ((((hasDerivAt_id y).sub_const a).const_mul s).const_add a)).const_mul (s ^ k)
      exact h.congr_deriv (by simp [pow_succ]; ring)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun x => (key x).differentiableAt, by simp, ?_⟩
    rw [funext fun x => (key x).deriv]
    exact ih (k + 1) hd.2

/-- The lemma of Hadamard: a smooth function is an affine one plus a smooth multiple of the
square of the distance, whose value at the centre is half of the second derivative. -/
theorem exists_eq_add_sq_mul {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ k a = deriv (deriv g) a / 2 ∧
      ∀ x, g x = g a + deriv g a * (x - a) + (x - a) ^ 2 * k x := by
  have hd := contDiff_infty_iff_deriv.1 hg
  have hd' := contDiff_infty_iff_deriv.1 hd.2
  set k : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv g) (a + s * (x - a))
  refine ⟨k, contDiff_infty.2 fun n => ?_, ?_, fun x => ?_⟩
  · have h0 := contDiff_integral_segment a n 0 hd'.2
    have h1 := contDiff_integral_segment a n 1 hd'.2
    have e : k = fun x => (∫ s in (0 : ℝ)..1, s ^ 0 * deriv (deriv g) (a + s * (x - a))) -
        ∫ s in (0 : ℝ)..1, s ^ 1 * deriv (deriv g) (a + s * (x - a)) := funext fun x => by
      have hc : Continuous fun s => deriv (deriv g) (a + s * (x - a)) :=
        hd'.2.continuous.comp (by fun_prop)
      rw [← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s : ℝ =>
          s ^ 0 * deriv (deriv g) (a + s * (x - a))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ =>
          s ^ 1 * deriv (deriv g) (a + s * (x - a))).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun s _ => by simp; ring
    exact e ▸ h0.sub h1
  · simp [k]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _)]
    simp [integral_id]
    ring
  · have hl : ∀ s : ℝ, HasDerivAt (fun s => a + s * (x - a)) (x - a) s := fun s => by
      simpa using ((hasDerivAt_id s).mul_const (x - a)).const_add a
    have hG : ∀ s : ℝ, HasDerivAt
        (fun s => g (a + s * (x - a)) + (1 - s) * (deriv g (a + s * (x - a)) * (x - a)))
        ((x - a) ^ 2 * ((1 - s) * deriv (deriv g) (a + s * (x - a)))) s := fun s => by
      refine (((hd.1 _).hasDerivAt.comp s (hl s)).add (((hasDerivAt_id s).const_sub 1).mul
        (((hd'.1 _).hasDerivAt.comp s (hl s)).mul_const (x - a)))).congr_deriv ?_
      simp; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
      (Continuous.intervalIntegrable (by
        have := hd'.2.continuous
        fun_prop) 0 1)
    rw [intervalIntegral.integral_const_mul] at hint
    simp only [one_mul, sub_self, zero_mul, add_zero, sub_zero] at hint
    rw [show a + (x - a) = x by ring] at hint
    linarith

/-- A periodic function that is positive apart from one non-degenerate zero a period is the
square of a smooth function which changes sign at each zero. -/
theorem exists_signed_sqrt {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g 1)
    {b : ℝ} (hb : g b = 0) (hb' : deriv g b = 0) (hb'' : 0 < deriv (deriv g) b)
    (hpos : ∀ t ∈ Ioo b (b + 1), 0 < g t) :
    ∃ C : ℝ → ℝ, ContDiff ℝ ∞ C ∧ (∀ t, C t ^ 2 = g t) ∧ (∀ t, C (t + 1) = -C t) ∧ C b = 0 ∧
      0 < deriv C b ∧ ∀ t ∈ Ioo b (b + 1), 0 < C t := by
  set σ : ℝ → ℝ := fun t => Real.sin (Real.pi * (t - b))
  set C : ℝ → ℝ := fun t => Real.sign (σ t) * √(g t)
  have hσc : Continuous σ := by fun_prop
  have hσ : ∀ t, σ (t + 1) = -σ t := fun t => by
    simp only [σ]; rw [← Real.sin_add_pi]; congr 1; ring
  have hC1 : ∀ t, C (t + 1) = -C t := fun t => by
    simp only [C, hper t, hσ, Real.sign_neg, neg_mul]
  have hσpos : ∀ t ∈ Ioo b (b + 1), 0 < σ t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [ht.1]))
      (by nlinarith [Real.pi_pos, ht.2])
  have hσneg : ∀ t ∈ Ioo (b - 1) b, σ t < 0 := fun t ht => by
    have := hσpos (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hσ] at this; linarith
  have hnn : ∀ t, 0 ≤ g t := fun t => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico one_pos t b
    rcases hy.1.eq_or_lt with rfl | h
    · exact (e.trans hb).ge
    · exact e ▸ (hpos y ⟨h, hy.2⟩).le
  obtain ⟨k, hk, hk0, hkg⟩ := exists_eq_add_sq_mul hg b
  have hkb : 0 < k b := by rw [hk0]; positivity
  have hloc : C =ᶠ[𝓝 b] fun t => (t - b) * √(k t) := by
    filter_upwards [hk.continuous.continuousAt.eventually_const_lt hkb,
      Ioo_mem_nhds (show b - 1 < b by linarith) (show b < b + 1 by linarith)] with t ht hI
    have e : √(g t) = |t - b| * √(k t) := by
      rw [hkg t, hb, hb', zero_mul, zero_add, zero_add, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq_eq_abs]
    simp only [C, e]
    rcases lt_trichotomy t b with h | h | h
    · rw [Real.sign_of_neg (hσneg t ⟨hI.1, h⟩), abs_of_neg (sub_neg.2 h)]; ring
    · subst h; simp
    · rw [Real.sign_of_pos (hσpos t ⟨h, hI.2⟩), abs_of_pos (sub_pos.2 h)]; ring
  have hsqrt : ContDiffAt ℝ ∞ (fun t => √(k t)) b :=
    hk.contDiffAt.sqrt hkb.ne'
  have hCb : ContDiffAt ℝ ∞ C b :=
    ((contDiffAt_id.sub contDiffAt_const).mul hsqrt).congr_of_eventuallyEq hloc
  have hsign : ∀ (n : ℤ) t, C (t + n) = (-1 : ℝ) ^ n * C t := by
    intro n t
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hC1, ih, zpow_add_one₀ (by norm_num)]; ring
    | pred m ih =>
      push_cast at ih ⊢
      have h := hC1 (t + (-(m : ℝ) - 1))
      rw [show t + (-(m : ℝ) - 1) + 1 = t + -(m : ℝ) by ring, ih] at h
      rw [zpow_sub_one₀ (by norm_num)]
      linarith
  refine ⟨C, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, hC1, by simp [C, σ], ?_,
    fun t ht => ?_⟩
  · set n := ⌊t - b⌋
    have h1 := Int.floor_le (t - b)
    have h2 := Int.lt_floor_add_one (t - b)
    have hs : C = fun s => (-1 : ℝ) ^ n * C (s - n) := funext fun s => by
      rw [← hsign, sub_add_cancel]
    rw [hs]
    suffices h : ContDiffAt ℝ ∞ C (t - n) from
      contDiffAt_const.mul (h.comp t (contDiffAt_id.sub contDiffAt_const))
    rcases (show b ≤ t - n by linarith).eq_or_lt with h | h
    · rwa [← h]
    · have hm : t - n ∈ Ioo b (b + 1) := ⟨h, by linarith⟩
      refine ((hg.contDiffAt.sqrt (hpos _ hm).ne').congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
      simp only [C, Real.sign_of_pos (hσpos s hs), one_mul]
  · rcases eq_or_ne (σ t) 0 with h | h
    · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
      have : t = b + m := by
        have := mul_left_cancel₀ Real.pi_ne_zero (hm.symm.trans (mul_comm _ _))
        linarith
      have hz : g t = 0 := by rw [this, ← hb]; simpa using hper.int_mul m b
      simp [C, hz]
    · simp only [C, mul_pow, Real.sq_sqrt (hnn t)]
      rcases h.lt_or_gt with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
  · rw [hloc.deriv_eq]
    have h := ((hasDerivAt_id b).sub_const b).mul
      (hsqrt.differentiableAt (by simp)).hasDerivAt
    rw [show (fun t => (t - b) * √(k t)) = (fun x => id x - b) * fun t => √(k t) from rfl, h.deriv]
    simp [hkb]
  · simp only [C, Real.sign_of_pos (hσpos t ht), one_mul]
    exact Real.sqrt_pos.2 (hpos t ht)

/-- A smooth path on the unit circle that turns forwards is run by the integral of its speed. -/
theorem exists_turning_angle {C S : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) (hS : ContDiff ℝ ∞ S)
    (hone : ∀ t, C t ^ 2 + S t ^ 2 = 1) {a : ℝ} (ha : C a = 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ θ a = 0 ∧
      (∀ t, deriv θ t = C t * deriv S t - S t * deriv C t) ∧
      ∀ t, C t = Real.cos (θ t) ∧ S t = Real.sin (θ t) := by
  set D : ℝ → ℝ := fun t => C t * deriv S t - S t * deriv C t
  have hD : ContDiff ℝ ∞ D :=
    (hC.mul (contDiff_infty_iff_deriv.1 hS).2).sub (hS.mul (contDiff_infty_iff_deriv.1 hC).2)
  set θ : ℝ → ℝ := fun t => ∫ s in a..t, D s
  have hθ : ∀ t, HasDerivAt θ (D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hD.continuous.intervalIntegrable a t)
      (hD.continuous.stronglyMeasurableAtFilter _ _) hD.continuous.continuousAt
  have hCd := fun t => (hC.differentiable (by simp) t).hasDerivAt
  have hSd := fun t => (hS.differentiable (by simp) t).hasDerivAt
  have horth : ∀ t, C t * deriv C t + S t * deriv S t = 0 := fun t => by
    have h := ((hCd t).fun_pow 2).fun_add ((hSd t).fun_pow 2)
    rw [show (fun y => C y ^ 2 + S y ^ 2) = fun _ => (1 : ℝ) from funext hone] at h
    have := h.unique (hasDerivAt_const t (1 : ℝ))
    push_cast at this
    linarith
  refine ⟨θ, contDiff_infty_iff_deriv.2 ⟨fun t => (hθ t).differentiableAt, ?_⟩,
    intervalIntegral.integral_same, fun t => (hθ t).deriv, fun t => ?_⟩
  · rw [funext fun t => (hθ t).deriv]; exact hD
  set E : ℝ → ℝ := fun t => C t * Real.cos (θ t) + S t * Real.sin (θ t)
  have hE : ∀ t, HasDerivAt E 0 t := fun t => by
    refine (((hCd t).mul (hθ t).cos).add ((hSd t).mul (hθ t).sin)).congr_deriv ?_
    simp only [D]
    linear_combination (-(deriv C t * Real.cos (θ t) + deriv S t * Real.sin (θ t))) * hone t +
      (C t * Real.cos (θ t) + S t * Real.sin (θ t)) * horth t
  have hS0 : S a = 0 := by have := hone a; rw [ha] at this; nlinarith
  have hEt : E t = 1 := by
    rw [is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t a]
    simp [E, θ, ha, hS0]
  simp only [E] at hEt
  have h := hone t
  have h' := Real.sin_sq_add_cos_sq (θ t)
  constructor <;> nlinarith [sq_nonneg (C t - Real.cos (θ t)), sq_nonneg (S t - Real.sin (θ t))]

end Canon

end
