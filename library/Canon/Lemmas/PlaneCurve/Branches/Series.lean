/-
The function of a convergent power series in two variables near the origin.
-/
import Canon.PlaneCurve.Germ
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The function of a convergent series

Near the origin a non-zero convergent series in `x` and `y` is `x ^ a` times a series whose
restriction to the `y`-axis does not vanish identically, and the function of the latter is
continuous, holomorphic in each variable, with a derivative in `y` of the same kind.

## Main results

* `PlaneCurve.exists_eval_eq_pow_mul`.
-/

open MvPowerSeries Metric Filter Topology Set

namespace PlaneCurve

section Array

variable {c : ℕ × ℕ → ℂ} {r C : ℝ}

/-- On the bidisc of half the radius the terms are dominated by a geometric series. -/
theorem norm_term_le (hr : 0 ≤ r) (hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C) {x y : ℂ}
    (hx : ‖x‖ ≤ r / 2) (hy : ‖y‖ ≤ r / 2) (p : ℕ × ℕ) :
    ‖c p * x ^ p.1 * y ^ p.2‖ ≤ C * ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc ‖c p‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2
      ≤ ‖c p‖ * (r / 2) ^ p.1 * (r / 2) ^ p.2 := by gcongr
    _ = ‖c p‖ * r ^ (p.1 + p.2) * ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) := by
        rw [div_eq_mul_one_div r 2, mul_pow, mul_pow, pow_add]
        ring
    _ ≤ C * ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) := by
        gcongr
        exact hc p

theorem summable_geometric_prod (C : ℝ) :
    Summable fun p : ℕ × ℕ => C * ((1 / 2 : ℝ) ^ p.1 * (1 / 2) ^ p.2) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_of_nonneg
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun _ => by positivity) (fun _ => by positivity)).mul_left C

theorem continuousOn_tsum_array (hr : 0 ≤ r) (hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C) :
    ContinuousOn (fun z : ℂ × ℂ => ∑' p : ℕ × ℕ, c p * z.1 ^ p.1 * z.2 ^ p.2)
      (ball 0 (r / 2) ×ˢ ball 0 (r / 2)) :=
  continuousOn_tsum (fun p => by fun_prop) (summable_geometric_prod C) fun p _ hz =>
    norm_term_le hr hc (mem_ball_zero_iff.1 hz.1).le (mem_ball_zero_iff.1 hz.2).le p

theorem differentiableOn_tsum_array_fst (hr : 0 ≤ r)
    (hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C) {y : ℂ} (hy : ‖y‖ ≤ r / 2) :
    DifferentiableOn ℂ (fun x => ∑' p : ℕ × ℕ, c p * x ^ p.1 * y ^ p.2) (ball 0 (r / 2)) :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_geometric_prod C)
    (fun p => by fun_prop) isOpen_ball fun p _ hw =>
      norm_term_le hr hc (mem_ball_zero_iff.1 hw).le hy p

/-- The derived array has a radius of convergence at least half of the old one. -/
theorem norm_derived_le (hr : 0 < r) (hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C)
    (p : ℕ × ℕ) :
    ‖((p.2 : ℂ) + 1) * c (p.1, p.2 + 1)‖ * (r / 2) ^ (p.1 + p.2) ≤ C / r := by
  have h := hc (p.1, p.2 + 1)
  have hk : ((p.2 : ℝ) + 1) ≤ 2 ^ (p.1 + p.2) := by
    have h1 : p.2 + 1 ≤ 2 ^ p.2 := Nat.lt_two_pow_self
    exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ, div_pow,
    le_div_iff₀ hr, ← add_assoc, pow_succ] at *
  calc ((p.2 : ℝ) + 1) * ‖c (p.1, p.2 + 1)‖ * (r ^ (p.1 + p.2) / 2 ^ (p.1 + p.2)) * r
      = (((p.2 : ℝ) + 1) / 2 ^ (p.1 + p.2)) *
          (‖c (p.1, p.2 + 1)‖ * (r ^ (p.1 + p.2) * r)) := by ring
    _ ≤ 1 * C := mul_le_mul ((div_le_one (by positivity)).2 hk) h (by positivity) zero_le_one
    _ = C := one_mul C

theorem hasDerivAt_tsum_array_snd (hr : 0 < r) (hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C)
    {x y : ℂ} (hx : ‖x‖ ≤ r / 2) (hy : ‖y‖ < r / 2) :
    HasDerivAt (fun w => ∑' p : ℕ × ℕ, c p * x ^ p.1 * w ^ p.2)
      (∑' p : ℕ × ℕ, ((p.2 : ℂ) + 1) * c (p.1, p.2 + 1) * x ^ p.1 * y ^ p.2) y := by
  have hb : ∀ (p : ℕ × ℕ) (w : ℂ), w ∈ ball (0 : ℂ) (r / 2) →
      ‖c p * x ^ p.1 * w ^ p.2‖ ≤ C * ((1 / 2) ^ p.1 * (1 / 2) ^ p.2) :=
    fun p w hw => norm_term_le hr.le hc hx (mem_ball_zero_iff.1 hw).le p
  have hy' : y ∈ ball (0 : ℂ) (r / 2) := mem_ball_zero_iff.2 hy
  have hd : DifferentiableOn ℂ (fun w => ∑' p : ℕ × ℕ, c p * x ^ p.1 * w ^ p.2)
      (ball 0 (r / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_geometric_prod C)
      (fun p => by fun_prop) isOpen_ball hb
  have hs := Complex.hasSum_deriv_of_summable_norm (summable_geometric_prod C)
    (fun p => by fun_prop) isOpen_ball hb hy'
  have hinj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + 1) := fun p q h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2
  rw [← hinj.hasSum_iff] at hs
  · refine ((hd.differentiableAt (isOpen_ball.mem_nhds hy')).hasDerivAt).congr_deriv ?_
    rw [← hs.tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [Function.comp_apply]
    rw [deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  · intro p hp
    have : p.2 = 0 := Nat.eq_zero_of_not_pos fun h => hp ⟨(p.1, p.2 - 1), by
      ext <;> simp; omega⟩
    simp [this]

/-- A series in one variable with a non-zero coefficient does not vanish identically. -/
theorem eventually_tsum_array_zero_ne_zero (hr : 0 < r)
    (hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C) (hne : ∃ n, c (0, n) ≠ 0) :
    ∀ᶠ y in 𝓝[≠] (0 : ℂ), ∑' p : ℕ × ℕ, c p * 0 ^ p.1 * y ^ p.2 ≠ 0 := by
  have hsum : ∀ z : ℂ, ‖z‖ < r / 2 →
      HasSum (fun n => z ^ n • c (0, n)) (∑' p : ℕ × ℕ, c p * 0 ^ p.1 * z ^ p.2) := by
    intro z hz
    have hs : Summable fun p : ℕ × ℕ => c p * (0 : ℂ) ^ p.1 * z ^ p.2 :=
      (summable_geometric_prod C).of_norm_bounded
        (norm_term_le hr.le hc (by simp; positivity) hz.le)
    have hinj : Function.Injective fun n : ℕ => ((0 : ℕ), n) := fun a b h => congrArg Prod.snd h
    have h := hs.hasSum
    rw [← hinj.hasSum_iff fun p hp => ?_] at h
    · simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
    · have : p.1 ≠ 0 := fun h0 => hp ⟨p.2, by ext <;> simp [h0]⟩
      simp [this]
  have hp : HasFPowerSeriesAt (fun y => ∑' p : ℕ × ℕ, c p * (0 : ℂ) ^ p.1 * y ^ p.2)
      (FormalMultilinearSeries.ofScalars ℂ fun n => c (0, n)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars] using hsum z (mem_ball_zero_iff.1 hz)
  refine hp.locally_ne_zero fun h => ?_
  obtain ⟨n, hn⟩ := hne
  rw [FormalMultilinearSeries.ofScalars_series_eq_zero, funext_iff] at h
  exact hn (h n)

end Array

/-- The coefficient index `(m, n)` of `x ^ m * y ^ n`. -/
theorem tsum_eq_tsum_nat_prod (F : (Fin 2 →₀ ℕ) → ℂ) :
    ∑' d, F d = ∑' p : ℕ × ℕ, F (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) := by
  let e : ℕ × ℕ ≃ (Fin 2 →₀ ℕ) :=
    { toFun := fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
      invFun := fun d => (d 0, d 1)
      left_inv := fun p => by simp
      right_inv := fun d => Finsupp.ext fun i => by fin_cases i <;> simp }
  exact (e.tsum_eq F).symm

/-- Near the origin a non-zero convergent series is `x ^ a` times a function that is continuous,
holomorphic in each variable with continuous derivative in `y`, and not identically zero on the
`y`-axis. -/
theorem exists_eval_eq_pow_mul {f : convergentSeries} (hf : f ≠ 0) :
    ∃ (a : ℕ) (g g' : ℂ → ℂ → ℂ) (R : ℝ), 0 < R ∧
      ContinuousOn (fun z : ℂ × ℂ => g z.1 z.2) (ball 0 R ×ˢ ball 0 R) ∧
      ContinuousOn (fun z : ℂ × ℂ => g' z.1 z.2) (ball 0 R ×ˢ ball 0 R) ∧
      (∀ y ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (g · y) (ball 0 R)) ∧
      (∀ y ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (g' · y) (ball 0 R)) ∧
      (∀ x ∈ ball (0 : ℂ) R, ∀ y ∈ ball (0 : ℂ) R, HasDerivAt (g x) (g' x y) y) ∧
      (∀ᶠ y in 𝓝[≠] (0 : ℂ), g 0 y ≠ 0) ∧
      (∀ x ∈ ball (0 : ℂ) R, ∀ y ∈ ball (0 : ℂ) R, eval f x y = x ^ a * g x y) ∧
      (a = 0 → g 0 0 = constantCoeff (f : MvPowerSeries (Fin 2) ℂ)) := by
  classical
  obtain ⟨r, hr, C, hC⟩ := f.2
  set c : ℕ × ℕ → ℂ := fun p => coeff (Finsupp.single 0 p.1 + Finsupp.single 1 p.2) f.1 with hc_def
  have hc : ∀ p : ℕ × ℕ, ‖c p‖ * r ^ (p.1 + p.2) ≤ C := fun p => by
    have h := hC (Finsupp.single 0 p.1 + Finsupp.single 1 p.2)
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_of_ne (by decide), add_zero,
      zero_add] at h
    exact h
  have hex : ∃ m, ∃ n, c (m, n) ≠ 0 := by
    by_contra h
    push Not at h
    refine hf (Subtype.ext (MvPowerSeries.ext fun d => ?_))
    have := h (d 0) (d 1)
    have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) :=
      Finsupp.ext fun i => by fin_cases i <;> simp
    rw [hd]
    simpa [c] using this
  set a := Nat.find hex with ha
  set b : ℕ × ℕ → ℂ := fun p => c (p.1 + a, p.2) with hb_def
  have hb : ∀ p : ℕ × ℕ, ‖b p‖ * r ^ (p.1 + p.2) ≤ C / r ^ a := fun p => by
    have h := hc (p.1 + a, p.2)
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add,
      show p.1 + p.2 + a = p.1 + a + p.2 by omega]
    exact h
  have hb' := norm_derived_le hr hb
  refine ⟨a, fun x y => ∑' p : ℕ × ℕ, b p * x ^ p.1 * y ^ p.2,
    fun x y => ∑' p : ℕ × ℕ, ((p.2 : ℂ) + 1) * b (p.1, p.2 + 1) * x ^ p.1 * y ^ p.2,
    r / 4, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_tsum_array hr.le hb).mono
      (prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith)))
  · exact (continuousOn_tsum_array (half_pos hr).le hb').mono
      (by rw [show r / 2 / 2 = r / 4 by ring])
  · intro y hy
    exact (differentiableOn_tsum_array_fst hr.le hb
      (by linarith [mem_ball_zero_iff.1 hy])).mono (ball_subset_ball (by linarith))
  · intro y hy
    exact (differentiableOn_tsum_array_fst (half_pos hr).le hb'
      (by linarith [mem_ball_zero_iff.1 hy])).mono (ball_subset_ball (by linarith))
  · intro x hx y hy
    exact hasDerivAt_tsum_array_snd hr hb (by linarith [mem_ball_zero_iff.1 hx])
      (by linarith [mem_ball_zero_iff.1 hy])
  · exact eventually_tsum_array_zero_ne_zero hr hb (by simpa [b] using Nat.find_spec hex)
  · intro x _ y _
    rw [eval, tsum_eq_tsum_nat_prod, ← tsum_mul_left]
    have hinj : Function.Injective fun p : ℕ × ℕ => (p.1 + a, p.2) := fun p q h => by
      simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
      exact Prod.ext h.1 h.2
    rw [← hinj.tsum_eq (f := fun p : ℕ × ℕ => _) fun p hp => ?_]
    · refine tsum_congr fun p => ?_
      simp [b, c, pow_add]
      ring
    · by_contra hmem
      have hlt : p.1 < a := by
        by_contra hge
        exact hmem ⟨(p.1 - a, p.2), by ext <;> simp; omega⟩
      have h0 : c (p.1, p.2) = 0 := by
        by_contra h
        exact Nat.find_min hex hlt ⟨p.2, h⟩
      simp [c] at h0
      simp [h0] at hp
  · intro ha0
    have h0 : (fun p : ℕ × ℕ => b p * (0 : ℂ) ^ p.1 * (0 : ℂ) ^ p.2) =
        fun p => if p = (0, 0) then b (0, 0) else 0 := by
      funext p
      rcases p with ⟨i, j⟩
      rcases i with _ | i <;> rcases j with _ | j <;> simp
    show ∑' p : ℕ × ℕ, _ = _
    rw [h0, tsum_ite_eq]
    simp [b, c, ha0, coeff_zero_eq_constantCoeff_apply]

end PlaneCurve
