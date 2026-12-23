/-
The radial profile of the model knot solution: a system of Toda type on the half line.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.TodaEnergy
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A system of Toda type on the half line

For vectors `h a` of a Euclidean space `V` and weights `c a ≥ 0`, the force
`todaForce c h q = -∑ (c a * exp (-2 ⟪h a, q⟫)) • h a` is monotone.  Hence a solution of
`q'' = todaForce c h q` on `s > 0` is determined by `q - log s • v₀ → 0` at `0` and by the limit
of its derivative at infinity (`todaProfile_unique`).  Existence (`exists_todaProfile`) is proved
by writing `q = log (sinh s) • v₀ + s • η + W` and minimising a strictly convex energy in the
velocity `W' ∈ L²(0, ∞)`; in the variable `x = exp (-2 s)` the remainder is smooth up to `x = 0`.
-/

open scoped RealInnerProductSpace Topology ContDiff
open Real Set Filter MeasureTheory

namespace KapustinWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι]

/-- The force `-∑ (c a * exp (-2 ⟪h a, q⟫)) • h a` of a system of Toda type. -/
noncomputable def todaForce (c : ι → ℝ) (h : ι → V) (q : V) : V :=
  -∑ a, (c a * exp (-2 * ⟪h a, q⟫)) • h a

variable {c : ι → ℝ} {h : ι → V} {m : ι → ℕ}

theorem inner_sub_todaForce_nonneg (hc : ∀ a, 0 ≤ c a) (q q' : V) :
    0 ≤ ⟪q - q', todaForce c h q - todaForce c h q'⟫ := by
  simp only [todaForce, inner_sub_right, inner_neg_right, inner_sum, real_inner_smul_right,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun a _ => ?_
  have hx : ⟪q - q', h a⟫ = ⟪h a, q⟫ - ⟪h a, q'⟫ := by
    rw [real_inner_comm, inner_sub_right]
  rw [hx]
  rcases le_total ⟪h a, q⟫ ⟪h a, q'⟫ with hle | hle <;>
    nlinarith [mul_nonneg (hc a) (mul_nonneg (sub_nonneg.2 hle)
      (sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonpos_left hle (neg_nonpos.2 zero_le_two)))))]

/-- A solution of the system on `s > 0` is determined by its behaviour at `0` and the limit of its
derivative at infinity. -/
theorem todaProfile_unique (hc : ∀ a, 0 ≤ c a) {v0 u : V} {q₁ q₂ : ℝ → V}
    (hd₁ : ∀ s > 0, DifferentiableAt ℝ q₁ s) (hd₂ : ∀ s > 0, DifferentiableAt ℝ q₂ s)
    (he₁ : ∀ s > 0, HasDerivAt (deriv q₁) (todaForce c h (q₁ s)) s)
    (he₂ : ∀ s > 0, HasDerivAt (deriv q₂) (todaForce c h (q₂ s)) s)
    (h0₁ : Tendsto (fun s => q₁ s - log s • v0) (𝓝[>] 0) (𝓝 0))
    (h0₂ : Tendsto (fun s => q₂ s - log s • v0) (𝓝[>] 0) (𝓝 0))
    (hi₁ : Tendsto (deriv q₁) atTop (𝓝 u)) (hi₂ : Tendsto (deriv q₂) atTop (𝓝 u)) :
    EqOn q₁ q₂ (Ioi 0) := by
  set f : ℝ → V := fun s => q₁ s - q₂ s
  set f' : ℝ → V := fun s => deriv q₁ s - deriv q₂ s
  have hf : ∀ s > 0, HasDerivAt f (f' s) s :=
    fun s hs => (hd₁ s hs).hasDerivAt.sub (hd₂ s hs).hasDerivAt
  set φ : ℝ → ℝ := fun s => ⟪f s, f' s⟫
  set ψ : ℝ → ℝ := fun s => φ s / √(⟪f s, f s⟫ + 1)
  -- `φ = (‖f‖²)'/2`; dividing by `√(‖f‖² + 1)` gives a monotone function bounded by `‖f'‖`.
  have hψ : MonotoneOn ψ (Ioi 0) := by
    have hd : ∀ s ∈ Ioi (0 : ℝ), ∃ d, 0 ≤ d ∧ HasDerivAt ψ d s := fun s hs => by
      have hg := (((hf s hs).inner ℝ (hf s hs)).add_const 1).sqrt
        (by nlinarith [real_inner_self_nonneg (x := f s)])
      have hr : 0 < √(⟪f s, f s⟫ + 1) :=
        sqrt_pos.2 (by nlinarith [real_inner_self_nonneg (x := f s)])
      refine ⟨_, ?_, ((hf s hs).inner ℝ ((he₁ s hs).sub (he₂ s hs))).div hg hr.ne'⟩
      refine div_nonneg ?_ (sq_nonneg _)
      simp only [Pi.sub_apply, show deriv q₁ s - deriv q₂ s = f' s from rfl]
      rw [real_inner_comm (f s) (f' s)]
      field_simp
      rw [sq_sqrt (by nlinarith [real_inner_self_nonneg (x := f s)])]
      nlinarith [inner_sub_todaForce_nonneg (h := h) hc (q₁ s) (q₂ s),
        real_inner_mul_inner_self_le (f s) (f' s), real_inner_self_nonneg (x := f s),
        real_inner_self_nonneg (x := f' s)]
    choose! d hd0 hd using hd
    exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => hd0 s (interior_subset hs)
  have hφ : ∀ s > 0, φ s ≤ 0 := fun s hs => by
    have hlim : Tendsto (fun t => ‖f' t‖) atTop (𝓝 0) := by
      simpa [f'] using (hi₁.sub hi₂).norm
    have h1 : ψ s ≤ 0 := ge_of_tendsto hlim <| (eventually_ge_atTop s).mono fun t hts => by
      refine (hψ hs (lt_of_lt_of_le hs hts) hts).trans ?_
      have hr : ‖f t‖ ≤ √(⟪f t, f t⟫ + 1) := by
        rw [norm_eq_sqrt_real_inner]; exact sqrt_le_sqrt (by linarith)
      rw [div_le_iff₀ (sqrt_pos.2 (by nlinarith [real_inner_self_nonneg (x := f t)]))]
      exact (real_inner_le_norm _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    exact (div_le_iff₀ (sqrt_pos.2 (by nlinarith [real_inner_self_nonneg (x := f s)]))).1 h1
      |>.trans_eq (zero_mul _)
  have hg : AntitoneOn (fun s => ⟪f s, f s⟫) (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun s hs => ((hf s hs).inner ℝ (hf s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hf s (interior_subset hs)).inner ℝ
        (hf s (interior_subset hs))).hasDerivWithinAt)
      fun s hs => by
        have := hφ s (interior_subset hs)
        simp only [φ] at this
        rw [real_inner_comm (f s) (f' s)]; linarith
  intro s hs
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f, sub_sub_sub_cancel_right] using h0₁.sub h0₂
  have : ⟪f s, f s⟫ ≤ 0 := by
    refine ge_of_tendsto (by simpa using h0.inner h0 (𝕜 := ℝ)) ?_
    filter_upwards [Ioc_mem_nhdsGT hs] with t ht using
      (hg ht.1 hs ht.2).trans_eq (real_inner_self_eq_norm_sq _)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm this real_inner_self_nonneg))

namespace Toda

section Hilbert

variable [CompleteSpace V]

/-- The weak equation makes the primitive a solution of `W'' = source c h m s W`. -/
theorem exists_correction (hc : ∀ a, 0 ≤ c a) :
    ∃ (W W' : ℝ → V) (R : ℝ), (∀ s ≥ 0, ∀ r ≥ 0, ‖W s - W r‖ ≤ R * √|s - r|) ∧ W 0 = 0 ∧
      ∀ s > 0, HasDerivAt W (W' s) s ∧ HasDerivAt W' (source c h m s (W s)) s := by
  obtain ⟨v, hv⟩ := exists_weak (h := h) (m := m) hc
  set W := prim v
  set f : ℝ → V := fun s => source c h m s (W s)
  have hf : ContinuousOn f (Ioi 0) :=
    continuousOn_source continuousOn_id (fun _ hs => hs) (continuousOn_prim v)
  set U₁ : ℝ → V := fun s => ∫ t in (1 : ℝ)..s, f t
  have hU₁ : ∀ s > 0, HasDerivAt U₁ (f s) s := fun s hs =>
    intervalIntegral.integral_hasDerivAt_right
    ((hf.mono fun t ht => (lt_min one_pos hs).trans_le ht.1).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hf.continuousAt (Ioi_mem_nhds hs))
  have hU₁c : ContinuousOn U₁ (Ioi 0) := fun s hs => (hU₁ s hs).continuousAt.continuousWithinAt
  set U : ℝ → V := fun s => ∫ t in (1 : ℝ)..s, U₁ t
  have hU : ∀ s > 0, HasDerivAt U (U₁ s) s := fun s hs => intervalIntegral.integral_hasDerivAt_right
    ((hU₁c.mono fun t ht => (lt_min one_pos hs).trans_le ht.1).intervalIntegrable)
    (hU₁c.stronglyMeasurableAtFilter isOpen_Ioi s hs) (hU₁c.continuousAt (Ioi_mem_nhds hs))
  set D : ℝ → V := fun s => W s - U s
  -- the twice integrated right hand side satisfies the weak equation, so `W - U` is affine
  have hD : ∀ {p r q : ℝ}, 0 < p → p ≤ r → r ≤ q →
      (q - r) • (D r - D p) = (r - p) • (D q - D r) := fun {p r q} hp hpr hrq => by
    have hpos : ∀ {a b t : ℝ}, p ≤ a → a ≤ b → t ∈ uIcc a b → 0 < t := fun ha hab ht =>
      hp.trans_le (ha.trans (by simpa [hab] using ht.1))
    have hint : ∀ {a b : ℝ} (k : ℝ → ℝ), Continuous k → p ≤ a → a ≤ b →
        IntervalIntegrable (fun s => k s • f s) volume a b := fun k hk ha hab =>
      (hk.continuousOn.smul (hf.mono fun _ ht => hpos ha hab ht)).intervalIntegrable
    have hT : ∫ s in p..q, ((q - r) * (min s r - min s p) - (r - p) * (min s q - min s r)) • f s =
        -((q - r) • (U r - U p) - (r - p) • (U q - U r)) := by
      set T : ℝ → ℝ := fun s => (q - r) * (min s r - min s p) - (r - p) * (min s q - min s r)
      have hTc : Continuous T := by simp only [T]; fun_prop
      have hc₁ : Continuous fun s : ℝ => (q - r) * (s - p) := by fun_prop
      have hc₂ : Continuous fun s : ℝ => (r - p) * (q - s) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint T hTc le_rfl hpr)
          (hint T hTc hpr hrq),
        intervalIntegral.integral_congr (g := fun s => ((q - r) * (s - p)) • f s) fun s hs => ?_,
        intervalIntegral.integral_congr (a := r) (g := fun s => ((r - p) * (q - s)) • f s)
          fun s hs => ?_,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => (q - r) • ((s - p) • U₁ s - U s)) (fun s hs => ?_)
          (hint _ hc₁ le_rfl hpr),
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => (r - p) • ((q - s) • U₁ s + U s)) (fun s hs => ?_)
          (hint _ hc₂ hpr hrq)]
      · module
      · have h0 := hpos hpr hrq hs
        exact (((((hasDerivAt_id s).const_sub q).smul (hU₁ s h0)).add (hU s h0)).const_smul
          (r - p)).congr_deriv (by simp; module)
      · have h0 := hpos le_rfl hpr hs
        exact (((((hasDerivAt_id s).sub_const p).smul (hU₁ s h0)).sub (hU s h0)).const_smul
          (q - r)).congr_deriv (by simp; module)
      · rw [uIcc_of_le hrq] at hs
        simp only [T, min_eq_left hs.2, min_eq_right hs.1, min_eq_right (hpr.trans hs.1)]
        module
      · rw [uIcc_of_le hpr] at hs
        simp only [T, min_eq_left hs.2, min_eq_right hs.1, min_eq_left (hs.2.trans hrq)]
        module
    have h1 := hv p r q hp hpr hrq
    rw [hT] at h1
    linear_combination (norm := module) h1
  have hlin : ∀ s > 0, W s = U s + (D 1 + (s - 1) • (D 2 - D 1)) := fun s hs => by
    rcases le_total s 1 with h1 | h1
    · linear_combination (norm := (simp only [D]; module)) -hD hs h1 one_le_two
    rcases le_total s 2 with h2 | h2
    · linear_combination (norm := (simp only [D]; module)) hD one_pos h1 h2
    · linear_combination (norm := (simp only [D]; module)) -hD one_pos one_le_two h2
  refine ⟨W, fun s => U₁ s + (D 2 - D 1), ‖v‖, fun s hs r hr => norm_prim_sub_le v hs hr,
    prim_zero_right v, fun s hs => ⟨?_, (hU₁ s hs).add_const _⟩⟩
  exact (((hU s hs).add ((((hasDerivAt_id s).sub_const 1).smul_const (D 2 - D 1)).const_add
    (D 1))).congr_of_eventuallyEq ((eventually_gt_nhds hs).mono hlin)).congr_deriv (by simp)

end Hilbert

/-- A function whose derivative decays exponentially converges at an exponential rate. -/
theorem exists_tendsto_of_norm_deriv_le [CompleteSpace V] {U U' : ℝ → V} {C : ℝ}
    (hd : ∀ s > 0, HasDerivAt U (U' s) s) (hc' : ContinuousOn U' (Ioi 0))
    (hC : ∀ s ≥ 1, ‖U' s‖ ≤ C * exp (-s)) :
    ∃ L, Tendsto U atTop (𝓝 L) ∧ ∀ s ≥ 1, ‖U s - L‖ ≤ C * exp (-s) := by
  have hb : ∀ s ≥ 1, IntegrableOn U' (Ioi s) := fun s hs =>
    ((integrableOn_exp_neg_Ioi s).const_mul C).mono'
      ((hc'.mono (Ioi_subset_Ioi (zero_le_one.trans hs))).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simpa using hC t (hs.trans ht.le))
  have hL := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hd t (one_pos.trans ht)) (hb 1 le_rfl)
  refine ⟨_, hL, fun s hs => ?_⟩
  rw [norm_sub_rev, ← integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hd t (one_pos.trans_le (hs.trans ht))) (hb s hs) hL]
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi s).const_mul C) ?_).trans
    (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa using hC t (hs.trans ht.le)
  · rw [integral_const_mul, integral_exp_neg_Ioi]

/-- The bounds on the right hand side along a correction of growth `√s`. -/
theorem norm_source_le (hc : ∀ a, 0 ≤ c a) (R : ℝ) :
    ∃ C, ∀ s > 0, ∀ y : V, ‖y‖ ≤ R * √s →
      (s ≤ 1 → ‖source c h m s y‖ ≤ C * (√s / s ^ 2)) ∧
      (1 ≤ s → ‖source c h m s y‖ ≤ C * exp (-s)) := by
  set k : ι → ℝ := fun a => 2 * m a + 2 * ‖h a‖ * |R|
  refine ⟨∑ a, c a * ‖h a‖ * ((k a + 32) * exp (k a + k a ^ 2)), fun s hs y hy => ?_⟩
  have hk : ∀ a, 0 ≤ k a := fun a => by positivity
  set E : ι → ℝ := fun a => exp (-2 * m a * s) * exp (-2 * ⟪h a, y⟫)
  have hx : ∀ a, |⟪h a, y⟫| ≤ ‖h a‖ * |R| * √s := fun a => (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right (le_abs_self R)
      (sqrt_nonneg s))) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hnorm : ∀ B : ι → ℝ, (∀ a, |1 - E a| / sinh s ^ 2 ≤ B a) →
      ‖source c h m s y‖ ≤ ∑ a, c a * ‖h a‖ * B a := fun B hB =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq_of_le
      (by rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (hc a) (sq_nonneg _))]; simp only [E]; ring)
      (mul_le_mul_of_nonneg_left (hB a) (mul_nonneg (hc a) (norm_nonneg _))))
  refine ⟨fun hs1 => (hnorm (fun a => (k a + 32) * exp (k a + k a ^ 2) * (√s / s ^ 2))
      fun a => ?_).trans_eq (by rw [Finset.sum_mul]; simp [mul_assoc]),
    fun hs1 => (hnorm (fun a => (k a + 32) * exp (k a + k a ^ 2) * exp (-s))
      fun a => ?_).trans_eq (by rw [Finset.sum_mul]; simp [mul_assoc])⟩
  · set w := -2 * (m a : ℝ) * s + -2 * ⟪h a, y⟫
    have hr : s ≤ √s := by
      nlinarith [sq_sqrt hs.le, sqrt_nonneg s, sqrt_le_sqrt hs1, sqrt_one]
    have hw : |w| ≤ k a * √s := by
      have := mul_le_mul_of_nonneg_left hr (mul_nonneg zero_le_two (Nat.cast_nonneg (m a)))
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (hx a)]
    have hE : |1 - E a| ≤ k a * √s * exp (k a) := by
      have he : exp |w| ≤ exp (k a) := exp_le_exp.2 (hw.trans
        (mul_le_of_le_one_right (hk a) (sqrt_le_one.2 hs1)))
      have h0 : |1 - exp w| ≤ |w| * exp |w| := by
        rcases le_total 0 w with h0 | h0
        · rw [abs_of_nonpos (sub_nonpos.2 (one_le_exp h0)), abs_of_nonneg h0]
          nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-w)) (exp_pos w).le,
            show exp w * exp (-w) = 1 by rw [← exp_add, add_neg_cancel, exp_zero]]
        · rw [abs_of_nonneg (sub_nonneg.2 (exp_le_one_iff.2 h0)), abs_of_nonpos h0]
          nlinarith [add_one_le_exp w, one_le_exp (neg_nonneg.2 h0)]
      rw [show E a = exp w from (exp_add _ _).symm]
      exact h0.trans (mul_le_mul hw he (exp_pos _).le (mul_nonneg (hk a) (sqrt_nonneg s)))
    calc |1 - E a| / sinh s ^ 2 ≤ k a * √s * exp (k a) / s ^ 2 :=
          div_le_div₀ (le_trans (abs_nonneg _) hE) hE (pow_pos hs 2)
            (pow_le_pow_left₀ hs.le (self_le_sinh_iff.2 hs.le) 2)
      _ ≤ _ := by
          rw [mul_right_comm, ← mul_div_assoc']
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (exp_le_exp.2
            (le_add_of_nonneg_right (sq_nonneg _))) (exp_pos _).le (by linarith [hk a]))
            (div_nonneg (sqrt_nonneg s) (sq_nonneg s))
  · have hsinh : exp s / 4 ≤ sinh s := by
      rw [sinh_eq]
      have h2 := add_one_le_exp s
      have h3 : exp (-s) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hs.le)
      linarith
    have hE : |1 - E a| ≤ 2 * exp (s + k a ^ 2) := by
      have h2 : 0 < E a := mul_pos (exp_pos _) (exp_pos _)
      have h3 : E a ≤ exp (s + k a ^ 2) := by
        rw [show E a = exp _ from (exp_add _ _).symm]
        refine exp_le_exp.2 ?_
        nlinarith [abs_le.1 (hx a), sq_sqrt hs.le, sq_nonneg (√s - k a),
          mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (m a)) hs.le) zero_le_two,
          sqrt_nonneg s, mul_nonneg (Nat.cast_nonneg (α := ℝ) (m a)) (sqrt_nonneg s)]
      rw [abs_le]; constructor <;> linarith [one_le_exp (add_nonneg hs.le (sq_nonneg (k a)))]
    calc |1 - E a| / sinh s ^ 2 ≤ 2 * exp (s + k a ^ 2) / (exp s / 4) ^ 2 :=
          div_le_div₀ (le_trans (abs_nonneg _) hE) hE (by positivity)
            (pow_le_pow_left₀ (by positivity) hsinh 2)
      _ = 32 * exp (k a ^ 2) * exp (-s) := by
          rw [exp_add, exp_neg]; field_simp; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hk a]) (exp_le_exp.2
            (le_add_of_nonneg_left (hk a))) (exp_pos _).le (by linarith [hk a])) (exp_pos _).le

/-- The correction vanishes at `0` and converges at infinity, with derivative small there. -/
theorem exists_correction_limits [CompleteSpace V] (hc : ∀ a, 0 ≤ c a) :
    ∃ (W W' : ℝ → V) (L : V),
      (∀ s > 0, HasDerivAt W (W' s) s ∧ HasDerivAt W' (source c h m s (W s)) s) ∧
      Tendsto W (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun s => s • W' s) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto W atTop (𝓝 L) ∧ Tendsto W' atTop (𝓝 0) := by
  obtain ⟨W, W', R, hW, hW0, hd⟩ := exists_correction (h := h) (m := m) hc
  obtain ⟨C, hC⟩ := norm_source_le (h := h) (m := m) hc R
  have hg : ∀ s ≥ 0, ‖W s‖ ≤ R * √s := fun s hs => by
    simpa [hW0, abs_of_nonneg hs] using hW s hs 0 le_rfl
  have hc1 : ContinuousOn W' (Ioi 0) := fun s hs => (hd s hs).2.continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun s => source c h m s (W s)) (Ioi 0) :=
    continuousOn_source continuousOn_id (fun _ hs => hs)
      fun s hs => (hd s hs).1.continuousAt.continuousWithinAt
  obtain ⟨L₁, hL₁, hr₁⟩ := exists_tendsto_of_norm_deriv_le (fun s hs => (hd s hs).2) hc2
    fun s hs => (hC s (one_pos.trans_le hs) _ (hg s (zero_le_one.trans hs))).2 hs
  obtain ⟨M, hM, -⟩ := exists_tendsto_of_norm_deriv_le (U := fun s => W s - s • L₁)
    (fun s hs => (hd s hs).1.sub ((hasDerivAt_id' s).smul_const L₁))
    (hc1.sub continuousOn_const) (by simpa using hr₁)
  have h0 : L₁ = 0 := by
    have h1 : Tendsto (fun s : ℝ => R * (√s)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul R
    have h2 : Tendsto (fun s : ℝ => s⁻¹ • W s) atTop (𝓝 0) := squeeze_zero_norm'
      ((eventually_gt_atTop 0).mono fun s hs => by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs]
        refine (hg s hs.le).trans_eq ?_
        rw [mul_left_comm, ← div_eq_mul_inv, div_sqrt]) h1
    have h3 : Tendsto (fun _ : ℝ => L₁) atTop (𝓝 0) := by
      refine Tendsto.congr' ?_ (by simpa using h2.sub (tendsto_inv_atTop_zero.smul hM))
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [← smul_sub, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    exact tendsto_nhds_unique tendsto_const_nhds h3
  subst h0
  refine ⟨W, W', M, hd, ?_, ?_, by simpa using hM, hL₁⟩
  · refine squeeze_zero_norm' (a := fun s => R * √s) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using hg s (le_of_lt hs)
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (by simp))
  · refine squeeze_zero_norm' (a := fun s => C * √(2 * s) + R * √s) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s ⟨hs, hs'⟩
      have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
        ((hC 1 one_pos (W 1) (hg 1 zero_le_one)).2 le_rfl)) (exp_pos _)
      have hpos : ∀ t ∈ Icc s (2 * s), 0 < t := fun t ht => hs.trans_le ht.1
      have hb : ∀ t ∈ Icc s (2 * s), ‖source c h m t (W t)‖ ≤ C * (√(2 * s) / s ^ 2) :=
        fun t ht => ((hC t (hpos t ht) _ (hg t (hpos t ht).le)).1 (by linarith [ht.2])).trans
          (mul_le_mul_of_nonneg_left (div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt ht.2)
            (pow_pos hs 2) (pow_le_pow_left₀ hs.le ht.1 2)) hC0)
      have h1 : ∀ t ∈ Icc s (2 * s), ‖W' t - W' s‖ ≤ C * (√(2 * s) / s ^ 2) * s := fun t ht => by
        refine ((convex_Icc s (2 * s)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x hx => (hd x (hpos x hx)).2.hasDerivWithinAt) hb
          (left_mem_Icc.2 (by linarith)) ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
      have h2 := (convex_Icc s (2 * s)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => W t - t • W' s) (fun x hx => ((hd x (hpos x hx)).1.sub
          ((hasDerivAt_id' x).smul_const _)).hasDerivWithinAt)
        (fun t ht => by rw [one_smul]; exact h1 t ht) (left_mem_Icc.2 (by linarith))
        (right_mem_Icc.2 (by linarith))
      have h3 := hW (2 * s) (by linarith) s hs.le
      rw [show W (2 * s) - (2 * s) • W' s - (W s - s • W' s) = W (2 * s) - W s - s • W' s by module,
        Real.norm_eq_abs, show 2 * s - s = s by ring, abs_of_pos hs,
        show C * (√(2 * s) / s ^ 2) * s * s = C * √(2 * s) by field_simp] at h2
      rw [show |2 * s - s| = s by rw [show 2 * s - s = s by ring, abs_of_pos hs]] at h3
      linarith [norm_le_norm_add_norm_sub' (s • W' s) (W (2 * s) - W s),
        norm_sub_rev (s • W' s) (W (2 * s) - W s)]
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (by simp))

/-- A continuous `p` with `p' x = ∫ u in 0..1, κ (u * x) (p (u * x))` and smooth `κ` is smooth. -/
theorem contDiffOn_of_hasDerivWithinAt_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : ℝ × E → E} (hκ : ContDiff ℝ ∞ κ) {p : ℝ → E}
    (hp : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt p (∫ u in (0 : ℝ)..1, κ (u * x, p (u * x))) (Ico 0 1) x) :
    ContDiffOn ℝ ∞ p (Ico 0 1) := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n with
  | zero => exact contDiffOn_zero.2 fun x hx => (hp x hx).continuousWithinAt
  | succ n ih =>
    refine Nat.cast_succ (R := WithTop ℕ∞) n ▸ (contDiffOn_succ_iff_derivWithin
      (uniqueDiffOn_Ico 0 1)).2 ⟨fun x hx => (hp x hx).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => (hp x hx).derivWithin (uniqueDiffOn_Ico 0 1 x hx)
    set e := toEuclidean (E := E)
    rw [← e.comp_contDiffOn_iff]
    have hmaps : MapsTo (fun w : ℝ × ℝ => w.2 * w.1) (Ico 0 1 ×ˢ Icc 0 1) (Ico 0 1) := fun w hw =>
      ⟨mul_nonneg hw.2.1 hw.1.1, (mul_le_of_le_one_left hw.1.1 hw.2.2).trans_lt hw.1.2⟩
    have hψ : ContDiffOn ℝ n (fun w : ℝ × ℝ => κ (w.2 * w.1, p (w.2 * w.1)))
        (Ico 0 1 ×ˢ Icc 0 1) :=
      (hκ.of_le (by exact_mod_cast le_top)).comp_contDiffOn ((by fun_prop :
        ContDiff ℝ n fun w : ℝ × ℝ => w.2 * w.1).contDiffOn.prodMk
          (ih.comp (by fun_prop) hmaps))
    refine ContDiffOn.congr (contDiffOn_nat_intervalIntegral_of_convex (convex_Ico 0 1)
      (uniqueDiffOn_Ico 0 1) n (ψ := fun x u => e (κ (u * x, p (u * x))))
      (e.contDiff.comp_contDiffOn hψ)) fun x hx => ?_
    refine (ContinuousLinearMap.intervalIntegral_comp_comm e.toContinuousLinearMap ?_).symm
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hψ.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu => ⟨hx, hu⟩

end Toda

open Toda in
/-- The system has a solution `q s = s • (v₀ + η) + p (exp (-2 s))` with `p` smooth up to `0` and
`q - log s • v₀ → 0`, `s • q' → v₀` at `0`. -/
theorem exists_todaProfile [FiniteDimensional ℝ V] (hc : ∀ a, 0 ≤ c a) {v0 η : V}
    (hv0 : ∀ a, ⟪h a, v0⟫ = 1) (hη : ∀ a, ⟪h a, η⟫ = m a) (hsum : ∑ a, c a • h a = v0) :
    ∃ p : ℝ → V, ContDiffOn ℝ ∞ p (Ico 0 1) ∧
      ∀ q : ℝ → V, (∀ s, q s = s • (v0 + η) + p (exp (-2 * s))) →
        (∀ s > 0, HasDerivAt (deriv q) (todaForce c h (q s)) s) ∧
        Tendsto (fun s => q s - log s • v0) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun s => s • deriv q s) (𝓝[>] 0) (𝓝 v0) := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨W, W', L, hd, hW0, hW'0, hWi, hW'i⟩ := exists_correction_limits (h := h) (m := m) hc
  set u := v0 + η
  set Q : ℝ → V := fun s => log (sinh s) • v0 + s • η + W s
  set Q' : ℝ → V := fun s => (cosh s / sinh s) • v0 + η + W' s
  have hQ : ∀ s > 0, HasDerivAt Q (Q' s) s := fun s hs => by
    refine (((((hasDerivAt_sinh s).log (sinh_pos_iff.2 hs).ne').smul_const v0).add
      ((hasDerivAt_id' s).smul_const η)).add (hd s hs).1).congr_deriv ?_
    simp [Q']
  have hQ' : ∀ s > 0, HasDerivAt Q' (todaForce c h (Q s)) s := fun s hs => by
    have hS := (sinh_pos_iff.2 hs).ne'
    refine (((((hasDerivAt_cosh s).div (hasDerivAt_sinh s) hS).smul_const v0).add_const η).add
      (hd s hs).2).congr_deriv ?_
    have he : ∀ a, exp (-2 * ⟪h a, Q s⟫) =
        exp (-2 * m a * s) * exp (-2 * ⟪h a, W s⟫) / sinh s ^ 2 := fun a => by
      rw [show sinh s ^ 2 = exp (2 * log (sinh s)) by
        rw [two_mul, exp_add, exp_log (sinh_pos_iff.2 hs), sq], ← exp_add, ← exp_sub]
      congr 1
      simp [Q, inner_add_right, real_inner_smul_right, hv0, hη]; ring
    rw [← hsum, Finset.smul_sum, source, todaForce, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, ← add_smul, ← neg_smul, he]
    congr 1
    field_simp
    linear_combination -(c a) * cosh_sq s
  set S : ℝ → ℝ := fun x => -log x / 2
  have hS : ∀ x : ℝ, 0 < x → x < 1 → 0 < S x := fun x h0 h1 => by
    simp only [S]; linarith [log_neg h0 h1]
  set P : ℝ → V := fun x => Q (S x) - S x • u
  set L₀ := L + log (1 / 2) • v0
  set p : ℝ → V := Function.update P 0 L₀
  have hp : ∀ x : ℝ, x ≠ 0 → p x = P x := fun x hx => Function.update_of_ne hx _ _
  have hSlim : Tendsto S (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).atTop_div_const two_pos
  have he0 : Tendsto (fun s : ℝ => exp (-2 * s)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hPlim : Tendsto P (𝓝[>] 0) (𝓝 L₀) := by
    refine Tendsto.comp (g := fun s => Q s - s • u) ?_ hSlim
    have h1 : Tendsto (fun s : ℝ => log ((1 - exp (-2 * s)) / 2)) atTop (𝓝 (log (1 / 2))) :=
      (((he0.const_sub 1).div_const 2).congr' .rfl).log (by norm_num) |>.trans (by simp)
    refine (hWi.add (h1.smul_const v0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have he : (1 - exp (-2 * s)) / 2 = sinh s * exp (-s) := by
      rw [sinh_eq, div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add, add_neg_cancel, exp_zero,
        show -2 * s = -s + -s by ring]
    rw [he, log_mul (sinh_pos_iff.2 hs).ne' (exp_pos _).ne', log_exp]
    simp only [Q, u]; module
  set A : ℝ → V := fun x => (-1 / 2 : ℝ) • (Q' (S x) - u)
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s => cosh s / sinh s) atTop (𝓝 1) := by
      have h2 : Tendsto (fun s : ℝ => (1 + exp (-2 * s)) / (1 - exp (-2 * s))) atTop (𝓝 1) := by
        simpa [Pi.div_def] using (he0.const_add 1).div (he0.const_sub 1) (by norm_num)
      refine h2.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
      have : (1 - exp (-2 * s)) ≠ 0 := (sub_pos.2 (exp_lt_one_iff.2 (by linarith))).ne'
      rw [show exp (-2 * s) = exp (-s) / exp s by rw [← exp_sub]; ring_nf] at this ⊢
      simp only [cosh_eq, sinh_eq]
      field_simp
    simpa [A, Q', u, Function.comp_def] using
      ((((h1.smul_const v0).add_const η).add hW'i).sub_const u).const_smul (-1 / 2 : ℝ)
        |>.comp hSlim
  have hP : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt P (x⁻¹ • A x) x := fun x hx => by
    have h1 : HasDerivAt S (-x⁻¹ / 2) x := ((hasDerivAt_log hx.1.ne').neg).div_const 2
    refine (((hQ _ (hS x hx.1 hx.2)).scomp x h1).sub (h1.smul_const u)).congr_deriv ?_
    simp only [A]; module
  set κ : ℝ × V → V := fun w =>
    (-1 / 4 : ℝ) • ∑ a, (c a * w.1 ^ m a * exp (-2 * ⟪h a, w.2⟫)) • h a
  have hκ : ContDiff ℝ ∞ κ := ContDiff.const_smul _ <| ContDiff.sum fun a _ =>
    ((contDiff_const.mul (contDiff_fst.pow _)).mul
      (contDiff_const.mul (contDiff_const.inner ℝ contDiff_snd)).exp).smul contDiff_const
  have hA : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (κ (x, P x)) x := fun x hx => by
    have hs := hS x hx.1 hx.2
    refine ((((hQ' _ hs).scomp x (((hasDerivAt_log hx.1.ne').neg).div_const 2)).sub_const
      u).const_smul (-1 / 2 : ℝ)).congr_deriv ?_
    simp only [todaForce, κ, smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he : exp (-2 * ⟪h a, Q (S x)⟫) = x * x ^ m a * exp (-2 * ⟪h a, P x⟫) := by
      rw [← pow_succ', ← exp_log (pow_pos hx.1 (m a + 1)), log_pow, ← exp_add]
      congr 1
      simp only [P, u, inner_sub_right, inner_add_right, real_inner_smul_right, hv0, hη, S]
      push_cast; ring
    rw [← neg_smul, he]
    congr 1
    have := hx.1.ne'
    field_simp
    ring
  have hpc : ContinuousOn p (Ico 0 1) := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | h0
    · refine ContinuousWithinAt.mono ?_ Ico_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici]
      simp only [ContinuousWithinAt, p, Function.update_self]
      exact hPlim.congr' (eventually_nhdsWithin_of_forall fun y hy => (hp y (ne_of_gt hy)).symm)
    · exact ((hP x ⟨h0, hx.2⟩).continuousAt.congr
        ((eventually_ne_nhds h0.ne').mono fun y hy => (hp y hy).symm)).continuousWithinAt
  set R : ℝ → V := fun x => ∫ t in (0 : ℝ)..1, κ (t * x, p (t * x))
  have hRc : ContinuousOn R (Ico 0 1) := by
    refine continuousOn_intervalIntegral_of_continuousOn ?_
    have hm : MapsTo (fun w : ℝ × ℝ => w.2 * w.1) (Ico 0 1 ×ˢ Icc 0 1) (Ico 0 1) := fun w hw =>
      ⟨mul_nonneg hw.2.1 hw.1.1, (mul_le_of_le_one_left hw.1.1 hw.2.2).trans_lt hw.1.2⟩
    exact hκ.continuous.comp_continuousOn
      ((by fun_prop : Continuous fun w : ℝ × ℝ => w.2 * w.1).continuousOn.prodMk
        (hpc.comp (by fun_prop) hm))
  have hR : ∀ x ∈ Ioo (0 : ℝ) 1, x⁻¹ • A x = R x := fun x hx => by
    have hi : IntervalIntegrable (fun t => κ (t, p t)) volume 0 x :=
      (hκ.continuous.comp_continuousOn (continuousOn_id.prodMk hpc) |>.mono fun t ht => by
        rw [uIcc_of_le hx.1.le] at ht; exact ⟨ht.1, ht.2.trans_lt hx.2⟩).intervalIntegrable
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := A) hx.1
      (fun t ht => by simpa [hp t ht.1.ne'] using hA t ⟨ht.1, ht.2.trans hx.2⟩) hi hAlim
      ((hA x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at h1
    simp only [R]
    rw [intervalIntegral.integral_comp_mul_right (fun t => κ (t, p t)) hx.1.ne']
    simp [h1]
  have hp1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt p (R x) x := fun x hx => by
    rw [← hR x hx]
    exact (hP x hx).congr_of_eventuallyEq ((eventually_ne_nhds hx.1.ne').mono fun y hy => hp y hy)
  refine ⟨p, contDiffOn_of_hasDerivWithinAt_integral hκ fun x hx => ?_, fun q hq => ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | h0
    · refine (hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 1)
        (fun y hy => (hp1 y hy).differentiableAt.differentiableWithinAt)
        ((hpc 0 hx).mono Ioo_subset_Ico_self) (Ioo_mem_nhdsGT one_pos) ?_).mono Ico_subset_Ici_self
      refine Tendsto.congr' ((eventually_of_mem (Ioo_mem_nhdsGT one_pos)) fun y hy =>
        (hp1 y hy).deriv.symm) ?_
      exact (hRc 0 hx).mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self) |>.mono_left
        (nhdsWithin_Ioo_eq_nhdsGT one_pos).ge
    · exact (hp1 x ⟨h0, hx.2⟩).hasDerivWithinAt
  have hqQ : ∀ s > 0, q s = Q s := fun s _ => by
    rw [hq, hp _ (exp_pos _).ne']
    simp [P, S]
  have hev : ∀ s > 0, q =ᶠ[𝓝 s] Q := fun s hs => (eventually_gt_nhds hs).mono hqQ
  have hdq : ∀ s > 0, deriv q s = Q' s := fun s hs => (hev s hs).deriv_eq.trans (hQ s hs).deriv
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [hqQ s hs]
    exact (hQ' s hs).congr_of_eventuallyEq ((eventually_gt_nhds hs).mono hdq)
  · have h1 : Tendsto (fun s : ℝ => sinh s / s) (𝓝[>] 0) (𝓝 1) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_sinh 0)).mono_left
        (nhdsGT_le_nhdsNE (0 : ℝ))
      simpa [div_eq_inv_mul] using this
    have h2 := (((h1.log one_ne_zero).smul_const v0).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).smul_const η)).add hW0
    simp only [log_one, zero_smul, add_zero, id] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hqQ s hs, log_div (sinh_pos_iff.2 hs).ne' (ne_of_gt hs)]
    simp only [Q]; module
  · have h1 : Tendsto (fun s : ℝ => cosh s * (s / sinh s)) (𝓝[>] 0) (𝓝 1) := by
      have := ((hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_sinh 0)).mono_left
        (nhdsGT_le_nhdsNE (0 : ℝ))).inv₀ (by simp)
      simpa [div_eq_inv_mul, mul_comm] using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_cosh.tendsto 0)).mul this
    have h2 := ((h1.smul_const v0).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).smul_const η)).add hW'0
    simp only [one_smul, zero_smul, add_zero, id] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hdq s hs]
    simp only [Q']; module

end KapustinWitten
