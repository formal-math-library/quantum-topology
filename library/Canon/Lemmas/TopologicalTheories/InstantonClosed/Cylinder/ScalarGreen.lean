/-
The bounded solution of a scalar equation `u' + a u = f` on the line.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar Green operator

For `a ≠ 0` and a bounded continuous `f` the equation `u' + a u = f` has one bounded solution
`green a f`: the convolution with `exp (-a s)` on the half line where it decays.  Several of these
solutions together are bounded by the Euclidean norm of the right hand sides divided by the least
`|a|`, and solutions of the homogeneous equation between two exponential rates vanish.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.green`: the bounded solution.

## Main results

* `FarTopology.InstantonClosed.Cylinder.hasDerivAt_green`: it solves the equation.
* `FarTopology.InstantonClosed.Cylinder.sum_green_sq_le`: the bound for a finite family.
* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_hasDerivAt`: uniqueness.
-/

open MeasureTheory Filter Topology Set Real

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {a μ C : ℝ} {f : ℝ → ℝ}

/-- The solution of `u' + μ u = f` for positive `μ`. -/
def greenPos (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), exp (-μ * s) * f (t - s)

/-- The bounded solution of `u' + a u = f`. -/
def green (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < a then greenPos a f t else -greenPos (-a) (fun s => f (-s)) (-t)

/-- The kernel times a bounded continuous function is integrable. -/
theorem integrableOn_kernel (hμ : 0 < μ) (hf : Continuous f) (hb : ∀ s, |f s| ≤ C) (t : ℝ) :
    IntegrableOn (fun s => exp (-μ * s) * f (t - s)) (Ioi 0) := by
  refine Integrable.mul_bdd (c := C) (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0) ?_ ?_
  · exact (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by simpa using hb (t - s)

/-- The bound of the positive solution. -/
theorem abs_greenPos_le (hμ : 0 < μ) (hb : ∀ s, |f s| ≤ C) (t : ℝ) :
    |greenPos μ f t| ≤ C / μ := by
  have hint : ∫ s in Ioi (0 : ℝ), exp (-μ * s) * C = C / μ := by
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 hμ) 0]
    simp [field]
  rw [← hint, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0).mul_const C) ?_
  refine Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_exp]
  exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le

/-- The positive solution is continuous. -/
theorem continuous_greenPos (hμ : 0 < μ) (hf : Continuous f) (hb : ∀ s, |f s| ≤ C) :
    Continuous (greenPos μ f) := by
  refine continuous_of_dominated (bound := fun s => exp (-μ * s) * C)
    (fun t => (integrableOn_kernel hμ hf hb t).aestronglyMeasurable) (fun t => ?_)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0).mul_const C)
    (Eventually.of_forall fun s => by fun_prop)
  refine Eventually.of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_exp]
  exact mul_le_mul_of_nonneg_left (hb _) (exp_pos _).le

/-- The positive solution as an integral over the past. -/
theorem greenPos_eq (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    greenPos μ f t = exp (-μ * t) * ∫ s in Iic t, exp (μ * s) * f s := by
  have h : ∫ s in Ioi (0 : ℝ), exp (-μ * s) * f (t - s) =
      ∫ s in Iic t, exp (-μ * (t - s)) * f s := by
    have hp := (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
      (MeasurableEquiv.subLeft t).measurableEmbedding (fun s => exp (-μ * (t - s)) * f s) (Iio t)
    rw [integral_Iic_eq_integral_Iio]
    simpa using hp
  rw [greenPos, h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  show _ = exp (-μ * t) * (exp (μ * s) * f s)
  rw [← mul_assoc, ← exp_add]
  congr 2
  ring

/-- The positive solution solves the equation. -/
theorem hasDerivAt_greenPos (hμ : 0 < μ) (hf : Continuous f) (hb : ∀ s, |f s| ≤ C) (t : ℝ) :
    HasDerivAt (greenPos μ f) (f t - μ * greenPos μ f t) t := by
  have hint : ∀ x, IntegrableOn (fun s => exp (μ * s) * f s) (Iic x) := fun x =>
    Integrable.mul_bdd (c := C) (integrableOn_exp_mul_Iic hμ x) hf.aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa using hb s)
  have heq : greenPos μ f = fun x => exp (-μ * x) *
      ((∫ s in Iic (0 : ℝ), exp (μ * s) * f s) + ∫ s in (0 : ℝ)..x, exp (μ * s) * f s) := by
    funext x
    rw [greenPos_eq, ← intervalIntegral.integral_Iic_sub_Iic (hint 0) (hint x), add_sub_cancel]
  have hc : Continuous fun s => exp (μ * s) * f s := by fun_prop
  have h1 := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add
    (∫ s in Iic (0 : ℝ), exp (μ * s) * f s)
  have h2 : HasDerivAt (fun x => exp (-μ * x)) (exp (-μ * t) * (-μ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-μ)).exp
  have h := h2.mul h1
  rw [heq]
  refine h.congr_deriv ?_
  have : exp (-μ * t) * exp (μ * t) = 1 := by rw [← exp_add]; simp
  linear_combination (f t) * this

/-- The bound of the solution. -/
theorem abs_green_le (ha : a ≠ 0) (hb : ∀ s, |f s| ≤ C) (t : ℝ) : |green a f t| ≤ C / |a| := by
  rcases ha.lt_or_gt with h | h
  · rw [green, if_neg h.not_gt, abs_neg, abs_of_neg h]
    exact abs_greenPos_le (neg_pos.2 h) (fun s => hb (-s)) _
  · rw [green, if_pos h, abs_of_pos h]
    exact abs_greenPos_le h hb t

/-- The solution is continuous. -/
theorem continuous_green (ha : a ≠ 0) (hf : Continuous f) (hb : ∀ s, |f s| ≤ C) :
    Continuous (green a f) := by
  rcases ha.lt_or_gt with h | h
  · have h' := continuous_greenPos (neg_pos.2 h) (hf.comp continuous_neg) fun s => hb (-s)
    rw [show green a f = fun t => -greenPos (-a) (fun s => f (-s)) (-t) from
      funext fun t => if_neg h.not_gt]
    exact (h'.comp continuous_neg).neg
  · rw [show green a f = greenPos a f from funext fun t => if_pos h]
    exact continuous_greenPos h hf hb

/-- **The solution solves the equation.** -/
theorem hasDerivAt_green (ha : a ≠ 0) (hf : Continuous f) (hb : ∀ s, |f s| ≤ C) (t : ℝ) :
    HasDerivAt (green a f) (f t - a * green a f t) t := by
  rcases ha.lt_or_gt with h | h
  · have h' := hasDerivAt_greenPos (neg_pos.2 h) (hf.comp continuous_neg) (fun s => hb (-s)) (-t)
    have h'' := (h'.scomp t (hasDerivAt_neg t)).neg
    rw [show green a f = fun t => -greenPos (-a) (fun s => f (-s)) (-t) from
      funext fun t => if_neg h.not_gt]
    simpa [Function.comp_def, Pi.neg_def] using h''
  · rw [show green a f = greenPos a f from funext fun t => if_pos h]
    exact hasDerivAt_greenPos h hf hb t

/-- A solution of the homogeneous equation bounded by exponentials whose rates do not enclose
`a` vanishes. -/
theorem eq_zero_of_hasDerivAt {u : ℝ → ℝ} {η ε : ℝ}
    (hu : ∀ t, HasDerivAt u (-a * u t) t) (ha : a < min η ε ∨ max η ε < a)
    (hb : ∀ t, |u t| ≤ C * (exp (-η * t) + exp (-ε * t))) : u = 0 := by
  have hconst : ∀ t, exp (a * t) * u t = u 0 := fun t => by
    have hd : ∀ x, HasDerivAt (fun x => exp (a * x) * u x) 0 x := fun x => by
      have h2 : HasDerivAt (fun x => exp (a * x)) (exp (a * x) * a) x := by
        simpa using ((hasDerivAt_id x).const_mul a).exp
      exact (h2.mul (hu x)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
    simpa using this
  have hle : ∀ t, |u 0| ≤ C * (exp ((a - η) * t) + exp ((a - ε) * t)) := fun t => by
    rw [← hconst t, abs_mul, abs_exp]
    refine (mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le).trans_eq ?_
    rw [sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, ← neg_mul, ← neg_mul]
    ring
  have hlim : |u 0| ≤ 0 := by
    rcases ha with h | h
    · have h1 : ∀ r, a < r → Tendsto (fun t => exp ((a - r) * t)) atTop (𝓝 0) := fun r hr =>
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hr))
      have ht := ((h1 η (h.trans_le (min_le_left _ _))).add
        (h1 ε (h.trans_le (min_le_right _ _)))).const_mul C
      rw [add_zero, mul_zero] at ht
      exact ge_of_tendsto' ht hle
    · have h1 : ∀ r, r < a → Tendsto (fun t => exp ((a - r) * t)) atBot (𝓝 0) := fun r hr =>
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (sub_pos.2 hr))
      have ht := ((h1 η ((le_max_left _ _).trans_lt h)).add
        (h1 ε ((le_max_right _ _).trans_lt h))).const_mul C
      rw [add_zero, mul_zero] at ht
      exact ge_of_tendsto' ht hle
  funext t
  have h0 : u 0 = 0 := abs_nonpos_iff.1 hlim
  simpa [h0, (exp_pos (a * t)).ne'] using hconst t

/-- Positive solutions of several equations together. -/
theorem sum_greenPos_sq_le {ι : Type*} (F : Finset ι) {lam : ι → ℝ} {g : ι → ℝ → ℝ}
    (hμ : 0 < μ) (hlam : ∀ k ∈ F, μ ≤ lam k) (hg : ∀ k ∈ F, Continuous (g k)) (hC : 0 ≤ C)
    (hb : ∀ s, ∑ k ∈ F, g k s ^ 2 ≤ C ^ 2) (t : ℝ) :
    ∑ k ∈ F, greenPos (lam k) (g k) t ^ 2 ≤ (C / μ) ^ 2 := by
  set c := fun k => greenPos (lam k) (g k) t with hc
  set r := √(∑ k ∈ F, c k ^ 2) with hr
  have hone : ∀ k ∈ F, ∀ s, |g k s| ≤ C := fun k hk s =>
    abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun j => g j s ^ 2) (fun j _ => sq_nonneg _)
      hk).trans (hb s)) hC
  have hint : ∀ k ∈ F, Integrable (fun s => c k * (exp (-lam k * s) * g k (t - s)))
      (volume.restrict (Ioi 0)) := fun k hk =>
    (integrableOn_kernel (hμ.trans_le (hlam k hk)) (hg k hk) (hone k hk) t).const_mul _
  have h1 : ∑ k ∈ F, c k ^ 2 = ∫ s in Ioi (0 : ℝ),
      ∑ k ∈ F, c k * (exp (-lam k * s) * g k (t - s)) := by
    rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, sq]
    rfl
  have h2 : ∀ s ∈ Ioi (0 : ℝ), ‖∑ k ∈ F, c k * (exp (-lam k * s) * g k (t - s))‖ ≤
      exp (-μ * s) * (r * C) := fun s hs => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk =>
      show ‖c k * (exp (-lam k * s) * g k (t - s))‖ ≤
          exp (-μ * s) * (|c k| * |g k (t - s)|) from ?_).trans ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_exp, mul_left_comm]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (hlam k hk)) (le_of_lt hs)
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      refine (Real.sum_mul_le_sqrt_mul_sqrt F (fun k => |c k|) fun k => |g k (t - s)|).trans ?_
      simp only [sq_abs]
      exact mul_le_mul_of_nonneg_left (sqrt_le_iff.2 ⟨hC, hb _⟩) (sqrt_nonneg _)
  have h3 : ∑ k ∈ F, c k ^ 2 ≤ r * C / μ := by
    rw [h1]
    refine (le_abs_self _).trans ?_
    have hint' : ∫ s in Ioi (0 : ℝ), exp (-μ * s) * (r * C) = r * C / μ := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 hμ) 0]
      simp [field]
    rw [← hint', ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0).mul_const _) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono h2
  have hrr : r ^ 2 = ∑ k ∈ F, c k ^ 2 :=
    sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
  rw [← hrr] at h3
  rcases eq_or_ne r 0 with h | h
  · show ∑ k ∈ F, c k ^ 2 ≤ _
    rw [← hrr, h, zero_pow two_ne_zero]
    positivity
  · have hr0 : 0 < r := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm h)
    have : r ≤ C / μ := by
      rw [sq, mul_div_assoc] at h3
      exact le_of_mul_le_mul_left h3 hr0
    show ∑ k ∈ F, c k ^ 2 ≤ _
    rw [← hrr]
    exact pow_le_pow_left₀ hr0.le this 2

/-- **Solutions of several equations together.** -/
theorem sum_green_sq_le {ι : Type*} (F : Finset ι) {lam : ι → ℝ} {g : ι → ℝ → ℝ}
    (hμ : 0 < μ) (hlam : ∀ k ∈ F, μ ≤ |lam k|) (hg : ∀ k ∈ F, Continuous (g k)) (hC : 0 ≤ C)
    (hb : ∀ s, ∑ k ∈ F, g k s ^ 2 ≤ C ^ 2) (t : ℝ) :
    ∑ k ∈ F, green (lam k) (g k) t ^ 2 ≤ (2 * C / μ) ^ 2 := by
  classical
  have hsub : ∀ (G : Finset ι), G ⊆ F → ∀ s, ∑ k ∈ G, g k s ^ 2 ≤ C ^ 2 := fun G hG s =>
    (Finset.sum_le_sum_of_subset_of_nonneg hG fun k _ _ => sq_nonneg _).trans (hb s)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun k => 0 < lam k)]
  have hp : ∑ k ∈ F.filter (fun k => 0 < lam k), green (lam k) (g k) t ^ 2 ≤ (C / μ) ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk => by rw [green, if_pos (Finset.mem_filter.1 hk).2]]
    refine sum_greenPos_sq_le _ hμ (fun k hk => ?_)
      (fun k hk => hg k (Finset.mem_of_mem_filter k hk))
      hC (hsub _ (Finset.filter_subset _ _)) t
    have h := hlam k (Finset.mem_of_mem_filter k hk)
    rwa [abs_of_pos (Finset.mem_filter.1 hk).2] at h
  have hn : ∑ k ∈ F.filter (fun k => ¬ 0 < lam k), green (lam k) (g k) t ^ 2 ≤ (C / μ) ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk => by rw [green, if_neg (Finset.mem_filter.1 hk).2, neg_sq]]
    refine sum_greenPos_sq_le _ hμ (fun k hk => ?_)
      (fun k hk => (hg k (Finset.mem_of_mem_filter k hk)).comp continuous_neg) hC
      (fun s => hsub _ (Finset.filter_subset _ _) (-s)) (-t)
    have h := hlam k (Finset.mem_of_mem_filter k hk)
    rwa [abs_of_nonpos (not_lt.1 (Finset.mem_filter.1 hk).2)] at h
  refine (add_le_add hp hn).trans ?_
  rw [show (2 * C / μ) ^ 2 = 4 * (C / μ) ^ 2 by ring]
  nlinarith [sq_nonneg (C / μ)]

end FarTopology.InstantonClosed.Cylinder
