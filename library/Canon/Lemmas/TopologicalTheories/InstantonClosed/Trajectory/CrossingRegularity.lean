/-
Interior regularity of a diagonal first order system across a time.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Regularity across a time

Let `u` be a path in a Hilbert space with a basis, continuous off one time, whose coefficients
`c` are continuous across it and satisfy `c' = λ c + g` off it, with `u` and `g` square
integrable.  A cut-off makes `∫ (c' - λ c)²` equal to `∫ c'² + λ² c²`, so `u'` and `D u` are
square integrable inside, uniformly in the coefficients.  If moreover the increments of `g` are
bounded by those of `u`, the same applied to difference quotients makes `u` continuously
differentiable across the time, with a derivative Hölder of order one half.

## Main results

* `FarTopology.InstantonClosed.IsCrossingSolution.exists_energy_bound`: the interior bound.
* `FarTopology.InstantonClosed.IsCrossingSolution.exists_increment_bound`: increments.
* `FarTopology.InstantonClosed.IsCrossingSolution.exists_hasDerivAt`: differentiability across
  the time.
-/

open Set MeasureTheory Filter Function
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- The square of an integral over an interval is at most its length times that of the square. -/
theorem sq_intervalIntegral_le {p : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hp : IntervalIntegrable p volume s t)
    (hp2 : IntervalIntegrable (fun x => p x ^ 2) volume s t) :
    (∫ x in s..t, p x) ^ 2 ≤ (t - s) * ∫ x in s..t, p x ^ 2 := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  set m := (∫ x in s..t, p x) / (t - s) with hm
  have h0 : 0 ≤ ∫ x in s..t, (p x ^ 2 - 2 * m * p x + m ^ 2) :=
    intervalIntegral.integral_nonneg hst fun x _ => by nlinarith [sq_nonneg (p x - m)]
  rw [intervalIntegral.integral_add (hp2.sub (hp.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hp2 (hp.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h0
  have ht : (∫ x in s..t, p x) = m * (t - s) := by rw [hm, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
  rw [ht] at h0 ⊢
  nlinarith [mul_nonneg (sub_pos.2 hlt).le h0]

/-- A function continuous off a countable subset of an interval with an integrable square is
integrable there. -/
theorem intervalIntegrable_of_sq {f : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Ioo a b \ S))
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hf2 ⊢
  have hm : AEStronglyMeasurable f (volume.restrict (Ioo a b)) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (hS.measure_zero volume))]
    exact hf.aestronglyMeasurable (measurableSet_Ioo.diff hS.measurableSet)
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hm (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]

/-- A smooth cut-off of an interval. -/
theorem exists_cutoff_Icc {a₀ a₁ b₁ b₀ : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ η a₀ = 0 ∧ η b₀ = 0 ∧ (∀ t ∈ Icc a₁ b₁, η t = 1) ∧
      ∀ t, |η t| ≤ 1 := by
  refine ⟨fun t => Real.smoothTransition ((t - a₀) / (a₁ - a₀)) *
    Real.smoothTransition ((b₀ - t) / (b₀ - b₁)), ?_, ?_, ?_, fun t ht => ?_, fun t => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · simp [Real.smoothTransition.zero]
  · simp [Real.smoothTransition.zero]
  · show Real.smoothTransition ((t - a₀) / (a₁ - a₀)) * _ = 1
    rw [Real.smoothTransition.one_of_one_le (x := (t - a₀) / (a₁ - a₀))
        ((one_le_div (sub_pos.2 ha)).2 (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le (x := (b₀ - t) / (b₀ - b₁))
        ((one_le_div (sub_pos.2 hb)).2 (by linarith [ht.2])), one_mul]
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

/-- **The identity of the cut-off coefficient**: with `c' = l c + f` and `η` vanishing at both
ends, `∫ (ηc)'² + (l η c)² = ∫ (η f + η' c)²`. -/
theorem integral_cutoff_sq_eq {l a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {c f η : ℝ → ℝ} {S : Set ℝ}
    (hS : S.Countable) (hc : ContinuousOn c (Icc a₀ b₀))
    (hd : ∀ t ∈ Ioo a₀ b₀ \ S, HasDerivAt c (l * c t + f t) t)
    (hf : ContinuousOn f (Ioo a₀ b₀ \ S))
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume a₀ b₀) (hη : ContDiff ℝ 1 η)
    (ha : η a₀ = 0) (hb : η b₀ = 0) :
    ∫ t in a₀..b₀, ((deriv η t * c t + η t * (l * c t + f t)) ^ 2 + (l * (η t * c t)) ^ 2) =
      ∫ t in a₀..b₀, (η t * f t + deriv η t * c t) ^ 2 := by
  have hfi := intervalIntegrable_of_sq hS hab hf hf2
  have hη' : ContinuousOn (deriv η) (uIcc a₀ b₀) := (hη.continuous_deriv le_rfl).continuousOn
  have hηc : ContinuousOn η (uIcc a₀ b₀) := hη.continuous.continuousOn
  have hcu : ContinuousOn c (uIcc a₀ b₀) := by rwa [uIcc_of_le hab]
  set q' : ℝ → ℝ := fun t => 2 * (η t * c t) * (deriv η t * c t + η t * (l * c t + f t)) with hq'
  have hqi : IntervalIntegrable q' volume a₀ b₀ :=
    ((((hη'.mul hcu).intervalIntegrable).add (IntervalIntegrable.continuousOn_mul
      ((((continuousOn_const.mul hcu).intervalIntegrable).add hfi)) hηc))).continuousOn_mul
        (continuousOn_const.mul (hηc.mul hcu))
  have h0 : ∫ t in a₀..b₀, q' t = 0 := by
    rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun t => (η t * c t) ^ 2) q' hab hS
      (((hη.continuous.continuousOn).mul hc).pow 2) (fun t ht => ?_) hqi]
    · simp [ha, hb]
    · convert (((hη.differentiable (by simp)).differentiableAt.hasDerivAt).mul (hd t ht)).pow 2
        using 1
      any_goals rfl
      show 2 * (η t * c t) * _ = _
      simp
  have hR : IntervalIntegrable (fun t => (η t * f t + deriv η t * c t) ^ 2) volume a₀ b₀ := by
    have h1 := hf2.continuousOn_mul (hηc.pow 2)
    have h2 := hfi.continuousOn_mul ((continuousOn_const (c := (2 : ℝ))).mul
      (hηc.mul (hη'.mul hcu)))
    have h3 := ((hη'.mul hcu).pow 2).intervalIntegrable (μ := volume)
    refine ((h1.add h2).add h3).congr fun t _ => ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  rw [intervalIntegral.integral_congr (g := fun t =>
    (η t * f t + deriv η t * c t) ^ 2 + l * q' t) fun t _ => by simp only [hq']; ring,
    intervalIntegral.integral_add hR (hqi.const_mul l), intervalIntegral.integral_const_mul, h0,
    mul_zero, add_zero]

/-- **The interior bound of one coefficient**, with a constant independent of `l`. -/
theorem exists_interior_sq_bound {a₀ a₁ b₁ b₀ : ℝ} (ha : a₀ < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < b₀) :
    ∃ C, 0 ≤ C ∧ ∀ (l : ℝ) (c f : ℝ → ℝ) (S : Set ℝ), S.Countable → ContinuousOn c (Icc a₀ b₀) →
      (∀ t ∈ Ioo a₀ b₀ \ S, HasDerivAt c (l * c t + f t) t) →
      ContinuousOn f (Ioo a₀ b₀ \ S) →
      IntervalIntegrable (fun x => f x ^ 2) volume a₀ b₀ →
        IntervalIntegrable (fun t => (l * c t + f t) ^ 2 + (l * c t) ^ 2) volume a₀ b₀ ∧
        ∫ t in a₁..b₁, ((l * c t + f t) ^ 2 + (l * c t) ^ 2) ≤
          C * ∫ t in a₀..b₀, (f t ^ 2 + c t ^ 2) := by
  obtain ⟨η, hη, ηa, ηb, η1, ηle⟩ := exists_cutoff_Icc ha hb
  have hη' := hη.continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a₀ b₀) hη'.continuousOn
  have hab : a₀ ≤ b₀ := by linarith
  refine ⟨max 2 (2 * K ^ 2), by positivity, fun l c f S hS hc hd hf hf2 => ?_⟩
  have hfi := intervalIntegrable_of_sq hS hab hf hf2
  have hcu : ContinuousOn c (uIcc a₀ b₀) := by rwa [uIcc_of_le hab]
  have hlc : ContinuousOn (fun t => l * c t) (uIcc a₀ b₀) := continuousOn_const.mul hcu
  have hP : IntervalIntegrable (fun t => (l * c t + f t) ^ 2 + (l * c t) ^ 2) volume a₀ b₀ := by
    refine (((hlc.pow 2).intervalIntegrable.const_mul 2).add hf2 |>.add
      (hfi.continuousOn_mul (continuousOn_const.mul hlc (f := fun _ => (2 : ℝ))))).congr
      fun t _ => ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  refine ⟨hP, ?_⟩
  have hL : IntervalIntegrable (fun t =>
      (deriv η t * c t + η t * (l * c t + f t)) ^ 2 + (l * (η t * c t)) ^ 2) volume a₀ b₀ := by
    have hη'' := hη'.continuousOn (s := uIcc a₀ b₀)
    have hηu := hη.continuous.continuousOn (s := uIcc a₀ b₀)
    refine ((((hη''.mul hcu).pow 2).intervalIntegrable).add
      (hP.continuousOn_mul (hηu.pow 2)) |>.add ((hfi.add hlc.intervalIntegrable).continuousOn_mul
        ((continuousOn_const (c := (2 : ℝ))).mul ((hη''.mul hcu).mul hηu)))).congr fun t _ => ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    ring
  calc ∫ t in a₁..b₁, ((l * c t + f t) ^ 2 + (l * c t) ^ 2)
      = ∫ t in a₁..b₁,
          ((deriv η t * c t + η t * (l * c t + f t)) ^ 2 + (l * (η t * c t)) ^ 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hnull : ∀ᵐ t : ℝ ∂volume, t ≠ b₁ := Measure.ae_ne volume b₁
        filter_upwards [hnull] with t htb ht
        rw [uIoc_of_le h₁] at ht
        have hev : η =ᶠ[𝓝 t] fun _ => 1 :=
          Filter.eventually_of_mem (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb)) η1
        rw [hev.deriv_eq, deriv_const, η1 t (Ioc_subset_Icc_self ht)]
        ring
    _ ≤ ∫ t in a₀..b₀,
          ((deriv η t * c t + η t * (l * c t + f t)) ^ 2 + (l * (η t * c t)) ^ 2) :=
        intervalIntegral.integral_mono_interval ha.le h₁ hb.le
          (ae_of_all _ fun t => by positivity) hL
    _ = ∫ t in a₀..b₀, (η t * f t + deriv η t * c t) ^ 2 :=
        integral_cutoff_sq_eq hab hS hc hd hf hf2 hη ηa ηb
    _ ≤ ∫ t in a₀..b₀, max 2 (2 * K ^ 2) * (f t ^ 2 + c t ^ 2) := by
        refine intervalIntegral.integral_mono_on hab ?_
          ((hf2.add (hcu.pow 2).intervalIntegrable).const_mul _) fun t ht => ?_
        · refine ((hf2.continuousOn_mul ((hη.continuous.continuousOn).pow 2)).add
            (hfi.continuousOn_mul ((continuousOn_const (c := (2 : ℝ))).mul
              ((hη.continuous.continuousOn (s := uIcc a₀ b₀)).mul
                ((hη'.continuousOn).mul hcu)))) |>.add
            (((hη'.continuousOn (s := uIcc a₀ b₀)).mul hcu).pow 2).intervalIntegrable).congr
            fun t _ => ?_
          simp only [Pi.pow_apply, Pi.mul_apply]
          ring
        · have h1 : η t ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ηle t)
          have h2 : deriv η t ^ 2 ≤ K ^ 2 := by
            rw [← sq_abs, ← Real.norm_eq_abs]; exact pow_le_pow_left₀ (norm_nonneg _) (hK t ht) 2
          calc (η t * f t + deriv η t * c t) ^ 2
              ≤ 2 * (η t ^ 2 * f t ^ 2) + 2 * (deriv η t ^ 2 * c t ^ 2) := by
                nlinarith [sq_nonneg (η t * f t - deriv η t * c t)]
            _ ≤ 2 * (1 * f t ^ 2) + 2 * (K ^ 2 * c t ^ 2) := by gcongr
            _ ≤ max 2 (2 * K ^ 2) * f t ^ 2 + max 2 (2 * K ^ 2) * c t ^ 2 := by
                rw [one_mul, ← mul_assoc]
                gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
            _ = _ := by ring
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- **The increments of a function with a square integrable derivative.** -/
theorem integral_increment_sq_le {c p : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable)
    {a₀ a₁ b₁ b₀ h : ℝ} (ha : a₀ + |h| ≤ a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ + |h| ≤ b₀)
    (hc : ContinuousOn c (Icc a₀ b₀)) (hd : ∀ t ∈ Ioo a₀ b₀ \ S, HasDerivAt c (p t) t)
    (hp : IntervalIntegrable p volume a₀ b₀)
    (hp2 : IntervalIntegrable (fun t => p t ^ 2) volume a₀ b₀) :
    ∫ t in a₁..b₁, (c (t + h) - c t) ^ 2 ≤ h ^ 2 * ∫ t in a₀..b₀, p t ^ 2 := by
  have hh := abs_nonneg h
  have hab : a₀ ≤ b₀ := by linarith
  set G : ℝ → ℝ := fun t => ∫ x in a₀..t, p x ^ 2
  have hG : ContinuousOn G (Icc a₀ b₀) := by
    have := intervalIntegral.continuousOn_primitive_interval' hp2 left_mem_uIcc
    rwa [uIcc_of_le hab] at this
  have hsub : ∀ {s t}, s ∈ Icc a₀ b₀ → t ∈ Icc a₀ b₀ → uIcc s t ⊆ uIcc a₀ b₀ := fun hs ht => by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hs ht
  have hGd : ∀ {s t}, s ∈ Icc a₀ b₀ → t ∈ Icc a₀ b₀ → ∫ x in s..t, p x ^ 2 = G t - G s :=
    fun {s t} hs ht => (intervalIntegral.integral_interval_sub_left
      (hp2.mono_set (hsub ⟨le_rfl, hab⟩ ht)) (hp2.mono_set (hsub ⟨le_rfl, hab⟩ hs))).symm
  have key : ∀ {s t}, s ∈ Icc a₀ b₀ → t ∈ Icc a₀ b₀ → s ≤ t →
      (c t - c s) ^ 2 ≤ (t - s) * (G t - G s) := fun {s t} hs ht hst => by
    have hI : Icc s t ⊆ Icc a₀ b₀ := Icc_subset_Icc hs.1 ht.2
    rw [← hGd hs ht, ← integral_eq_of_hasDerivAt_off_countable_of_le c p hst hS (hc.mono hI)
      (fun x hx => hd x ⟨Ioo_subset_Ioo hs.1 ht.2 hx.1, hx.2⟩) (hp.mono_set (hsub hs ht))]
    exact sq_intervalIntegral_le hst (hp.mono_set (hsub hs ht)) (hp2.mono_set (hsub hs ht))
  have hG0 : ∀ x ∈ Icc a₀ b₀, 0 ≤ G x ∧ G x ≤ G b₀ := fun x hx => by
    refine ⟨intervalIntegral.integral_nonneg hx.1 fun y _ => sq_nonneg _, ?_⟩
    have := intervalIntegral.integral_nonneg (f := fun y => p y ^ 2) (μ := volume) hx.2
      fun y _ => sq_nonneg _
    rw [hGd hx ⟨hab, le_rfl⟩] at this
    linarith
  have hmem : ∀ t ∈ Icc a₁ b₁, t ∈ Icc a₀ b₀ ∧ t + h ∈ Icc a₀ b₀ := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1, neg_abs_le h], by linarith [ht.2, le_abs_self h]⟩⟩
  have hshift : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc a₀ b₀) →
      ContinuousOn (fun t => φ (t + h)) (Icc a₁ b₁) := fun hφ =>
    hφ.comp (continuousOn_id.add continuousOn_const) fun t ht => (hmem t ht).2
  have hGi : ContinuousOn G (Icc a₁ b₁) := hG.mono fun t ht => (hmem t ht).1
  calc ∫ t in a₁..b₁, (c (t + h) - c t) ^ 2
      ≤ ∫ t in a₁..b₁, h * (G (t + h) - G t) := by
        refine intervalIntegral.integral_mono_on h₁ ?_ ?_ fun t ht => ?_
        · exact (((hshift hc).sub (hc.mono fun t ht => (hmem t ht).1)).pow 2
            |>.intervalIntegrable_of_Icc h₁)
        · exact (continuousOn_const.mul ((hshift hG).sub hGi)).intervalIntegrable_of_Icc h₁
        · rcases le_total 0 h with h0 | h0
          · simpa using key (hmem t ht).1 (hmem t ht).2 (by linarith)
          · have := key (hmem t ht).2 (hmem t ht).1 (by linarith)
            rw [← neg_sq, neg_sub]
            linarith
    _ = h * ((∫ t in a₁ + h..b₁ + h, G t) - ∫ t in a₁..b₁, G t) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          ((hshift hG).intervalIntegrable_of_Icc h₁) (hGi.intervalIntegrable_of_Icc h₁),
          intervalIntegral.integral_comp_add_right G h]
    _ = h * ((∫ t in b₁..b₁ + h, G t) - ∫ t in a₁..a₁ + h, G t) := by
        have hi : ∀ {s t}, s ∈ Icc a₀ b₀ → t ∈ Icc a₀ b₀ → IntervalIntegrable G volume s t :=
          fun hs ht => (hG.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
        have h1 := hmem a₁ ⟨le_rfl, h₁⟩
        have h2 := hmem b₁ ⟨h₁, le_rfl⟩
        rw [← intervalIntegral.integral_interval_sub_interval_comm' (hi h1.2 h2.2) (hi h1.1 h2.1)
          (hi h1.2 h1.1)]
    _ ≤ h ^ 2 * G b₀ := by
        have hbd : ∀ {x}, x ∈ Icc a₁ b₁ → ‖∫ t in x..x + h, G t‖ ≤ G b₀ * |h| ∧
            0 ≤ h * ∫ t in x..x + h, G t := fun {x} hx => by
          obtain ⟨h1, h2⟩ := hmem x hx
          refine ⟨(intervalIntegral.norm_integral_le_of_norm_le_const (C := G b₀) fun t ht => ?_).trans_eq
            (by simp), ?_⟩
          · have ht' := hG0 t (uIcc_subset_Icc h1 h2 (uIoc_subset_uIcc ht))
            rw [Real.norm_eq_abs, abs_of_nonneg ht'.1]
            exact ht'.2
          · rcases le_total 0 h with h0 | h0
            · exact mul_nonneg h0 (intervalIntegral.integral_nonneg (by linarith) fun t ht =>
                (hG0 t ⟨h1.1.trans ht.1, ht.2.trans h2.2⟩).1)
            · rw [intervalIntegral.integral_symm]
              exact mul_nonneg_of_nonpos_of_nonpos h0 (neg_nonpos.2
                (intervalIntegral.integral_nonneg (by linarith) fun t ht =>
                  (hG0 t ⟨h2.1.trans ht.1, ht.2.trans h1.2⟩).1))
        have e1 := (hbd (x := a₁) ⟨le_rfl, h₁⟩).2
        have e2 : h * ∫ t in b₁..b₁ + h, G t ≤ |h| * (G b₀ * |h|) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbd ⟨h₁, le_rfl⟩).1 hh
        rw [← sq_abs h]
        nlinarith [e1, e2]

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {u g : ℝ → H} {a c t₀ : ℝ}

/-- The integrals of finite partial sums of the squared coefficients tend to that of the squared
norm. -/
theorem tendsto_intervalIntegral_finset [Countable ι] {φ : ℝ → H} {s t : ℝ} (hst : s ≤ t)
    (hm : ∀ k, AEStronglyMeasurable (fun x => ⟪b k, φ x⟫) (volume.restrict (Ioc s t)))
    (hφ : IntervalIntegrable (fun x => ‖φ x‖ ^ 2) volume s t) :
    Tendsto (fun F : Finset ι => ∫ x in s..t, ∑ k ∈ F, ⟪b k, φ x⟫ ^ 2) atTop
      (𝓝 (∫ x in s..t, ‖φ x‖ ^ 2)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖φ x‖ ^ 2) (Eventually.of_forall fun F => ?_) (Eventually.of_forall fun F =>
      ae_of_all _ fun x _ => ?_) hφ (ae_of_all _ fun x _ => ?_)
  · rw [uIoc_of_le hst]
    exact Finset.aestronglyMeasurable_fun_sum F fun k _ => (hm k).pow 2
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    simpa [Real.norm_eq_abs, sq_abs] using b.orthonormal.sum_inner_products_le (φ x) (s := F)
  · have h := b.hasSum_inner_mul_inner (φ x) (φ x)
    simp only [real_inner_comm (b _) (φ x), ← sq, real_inner_self_eq_norm_sq] at h
    exact h

/-- A bound on all finite partial sums of the squared coefficients bounds the integral of the
squared norm. -/
theorem intervalIntegral_norm_sq_le [Countable ι] {φ : ℝ → H} {s t : ℝ} (hst : s ≤ t) {M : ℝ}
    (hm : ∀ k, AEStronglyMeasurable (fun x => ⟪b k, φ x⟫) (volume.restrict (Ioc s t)))
    (hφ : IntervalIntegrable (fun x => ‖φ x‖ ^ 2) volume s t)
    (hM : ∀ F : Finset ι, ∫ x in s..t, ∑ k ∈ F, ⟪b k, φ x⟫ ^ 2 ≤ M) :
    ∫ x in s..t, ‖φ x‖ ^ 2 ≤ M := by
  refine le_of_tendsto (tendsto_intervalIntegral_finset hst hm hφ) (Eventually.of_forall hM)

/-- Partial sums of squared coefficients are at most the squared norm. -/
theorem sum_sq_coeff_le (F : Finset ι) (x : H) : ∑ k ∈ F, ⟪b k, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using b.orthonormal.sum_inner_products_le x (s := F)

/-- A path in `H` continuous off a time, whose coefficients are continuous across it and
solve `c' = λ c + g` off it, with square integrable path and right hand side. -/
structure IsCrossingSolution (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (u g : ℝ → H)
    (a c t₀ : ℝ) : Prop where
  /-- The path is continuous off the time. -/
  continuousOn : ContinuousOn u (Ioo a c \ {t₀})
  /-- The right hand side is continuous off the time. -/
  continuousOn_rhs : ContinuousOn g (Ioo a c \ {t₀})
  /-- The coefficients are continuous. -/
  continuousOn_coeff : ∀ k, ContinuousOn (fun t => ⟪b k, u t⟫) (Ioo a c)
  /-- They solve the equation off the time. -/
  hasDerivAt_coeff : ∀ k, ∀ t ∈ Ioo a c, t ≠ t₀ →
    HasDerivAt (fun s => ⟪b k, u s⟫) (lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) t
  /-- The path is square integrable. -/
  integrable : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a c
  /-- The right hand side is square integrable. -/
  integrable_rhs : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a c

namespace IsCrossingSolution

variable (hs : IsCrossingSolution b lam u g a c t₀)

include hs in
/-- A coefficient of the right hand side has an integrable square on each inner interval. -/
theorem intervalIntegrable_coeff_sq (k : ι) {s t : ℝ} (has : a < s) (hst : s ≤ t) (htc : t < c) :
    IntervalIntegrable (fun x => ⟪b k, g x⟫ ^ 2) volume s t := by
  have h := hs.integrable_rhs.mono_set (c := s) (d := t) (by
    rw [uIcc_of_le hst, uIcc_of_le (by linarith)]; exact Icc_subset_Icc has.le htc.le)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst] at h ⊢
  have hm : AEStronglyMeasurable (fun x => ⟪b k, g x⟫) (volume.restrict (Ioc s t)) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton t₀))]
    exact (((innerSL ℝ (b k)).continuous.comp_continuousOn hs.continuousOn_rhs).mono fun x hx =>
      ⟨⟨has.trans hx.1.1, hx.1.2.trans_lt htc⟩, hx.2⟩).aestronglyMeasurable
        (measurableSet_Ioc.diff (measurableSet_singleton _))
  refine h.mono' (hm.pow 2) (ae_of_all _ fun x => ?_)
  simpa using sum_sq_coeff_le (b := b) {k} (g x)

include hs in
/-- **The interior bound**: `u'` and `D u` are square integrable inside, uniformly in the
coefficients. -/
theorem exists_energy_bound {a₁ b₁ : ℝ} (ha : a < a₁) (h₁ : a₁ ≤ b₁) (hb : b₁ < c) :
    ∃ C, ∀ F : Finset ι,
      (∀ k, IntervalIntegrable (fun t => (lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) ^ 2 +
        (lam k * ⟪b k, u t⟫) ^ 2) volume a₁ b₁) ∧
      ∫ t in a₁..b₁, ∑ k ∈ F, ((lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) ^ 2 +
        (lam k * ⟪b k, u t⟫) ^ 2) ≤ C := by
  set a₀ := (a + a₁) / 2 with ha₀
  set b₀ := (b₁ + c) / 2 with hb₀
  have hA : a < a₀ ∧ a₀ < a₁ := ⟨by linarith, by linarith⟩
  have hB : b₁ < b₀ ∧ b₀ < c := ⟨by linarith, by linarith⟩
  have h00 : a₀ ≤ b₀ := by linarith
  obtain ⟨C, hC, hbd⟩ := exists_interior_sq_bound hA.2 h₁ hB.1
  have hI : Icc a₀ b₀ ⊆ Ioo a c := fun x hx => ⟨hA.1.trans_le hx.1, hx.2.trans_lt hB.2⟩
  have hmode := fun k => hbd (lam k) (fun t => ⟪b k, u t⟫) (fun t => ⟪b k, g t⟫) {t₀}
    (countable_singleton _) ((hs.continuousOn_coeff k).mono hI)
    (fun t ht => hs.hasDerivAt_coeff k t (hI (Ioo_subset_Icc_self ht.1)) ht.2)
    (((innerSL ℝ (b k)).continuous.comp_continuousOn hs.continuousOn_rhs).mono fun x hx =>
      ⟨hI (Ioo_subset_Icc_self hx.1), hx.2⟩)
    (hs.intervalIntegrable_coeff_sq k hA.1 h00 hB.2)
  have hsub : uIcc a₁ b₁ ⊆ uIcc a₀ b₀ := by
    rw [uIcc_of_le h₁, uIcc_of_le h00]; exact Icc_subset_Icc hA.2.le hB.1.le
  have hsub' : uIcc a₀ b₀ ⊆ uIcc a c := by
    rw [uIcc_of_le h00, uIcc_of_le (by linarith : a ≤ c)]; exact Icc_subset_Icc hA.1.le hB.2.le
  refine ⟨C * ((∫ t in a₀..b₀, ‖g t‖ ^ 2) + ∫ t in a₀..b₀, ‖u t‖ ^ 2), fun F =>
    ⟨fun k => (hmode k).1.mono_set hsub, ?_⟩⟩
  rw [intervalIntegral.integral_finsetSum fun k _ => (hmode k).1.mono_set hsub]
  have hsq : ∀ k, IntervalIntegrable (fun t => ⟪b k, g t⟫ ^ 2 + ⟪b k, u t⟫ ^ 2) volume a₀ b₀ :=
    fun k => (hs.intervalIntegrable_coeff_sq k hA.1 h00 hB.2).add
      ((((hs.continuousOn_coeff k).mono hI).pow 2).intervalIntegrable_of_Icc h00)
  refine (Finset.sum_le_sum fun k _ => (hmode k).2).trans ?_
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => hsq k,
    ← intervalIntegral.integral_add (hs.integrable_rhs.mono_set hsub')
      (hs.integrable.mono_set hsub')]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on h00
    ((IntervalIntegrable.sum F fun k _ => hsq k).congr fun t _ => by simp)
    ((hs.integrable_rhs.mono_set hsub').add (hs.integrable.mono_set hsub')) fun t _ => ?_) hC
  rw [Finset.sum_add_distrib]
  exact add_le_add (sum_sq_coeff_le F _) (sum_sq_coeff_le F _)

omit [InnerProductSpace ℝ H] in
/-- The squared norm of an increment is integrable. -/
theorem intervalIntegrable_norm_sub_sq {u : ℝ → H} {a c t₀ a₁ b₁ h : ℝ}
    (hu : ContinuousOn u (Ioo a c \ {t₀}))
    (hi : IntervalIntegrable (fun t => ‖u t‖ ^ 2) volume a c) (ha : a < a₁) (h₁ : a₁ ≤ b₁)
    (hb : b₁ < c) (hmem : ∀ t ∈ Icc a₁ b₁, t + h ∈ Ioo a c) :
    IntervalIntegrable (fun t => ‖u (t + h) - u t‖ ^ 2) volume a₁ b₁ := by
  have h1 := (hi.comp_add_right h).mono_set (c := a₁) (d := b₁) (by
    rw [uIcc_of_le h₁, uIcc_of_le (by linarith)]
    exact fun t ht => ⟨by linarith [(hmem t ht).1], by linarith [(hmem t ht).2]⟩)
  have h2 := hi.mono_set (c := a₁) (d := b₁) (by
    rw [uIcc_of_le h₁, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha.le hb.le)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₁] at h1 h2 ⊢
  have hm : AEStronglyMeasurable (fun t => u (t + h) - u t) (volume.restrict (Ioc a₁ b₁)) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self
      ((Set.toFinite {t₀, t₀ - h}).measure_zero volume))]
    refine ContinuousOn.aestronglyMeasurable ?_
      (measurableSet_Ioc.diff (Set.toFinite {t₀, t₀ - h}).measurableSet)
    refine (hu.comp (continuousOn_id.add continuousOn_const) fun t ht =>
      ⟨hmem t (Ioc_subset_Icc_self ht.1), fun e => ht.2 (Or.inr (?_ : t = t₀ - h))⟩).sub
      (hu.mono fun t ht => ⟨⟨ha.trans ht.1.1, ht.1.2.trans_lt hb⟩, fun e => ht.2 (Or.inl e)⟩)
    exact eq_sub_of_add_eq (mem_singleton_iff.1 e)
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' (hm.norm.pow 2) (ae_of_all _ fun t => ?_)
  have h3 := norm_sub_le (u (t + h)) (u t)
  simp only [Real.norm_eq_abs, abs_pow, abs_norm, Pi.add_apply]
  nlinarith [norm_nonneg (u (t + h) - u t), sq_nonneg (‖u (t + h)‖ - ‖u t‖)]

include hs in
/-- **The increments of the path** are of the order of the step in the mean square. -/
theorem exists_increment_bound [Countable ι] {a₁ b₁ : ℝ} (ha : a < a₁) (h₁ : a₁ ≤ b₁)
    (hb : b₁ < c) : ∃ C δ, 0 < δ ∧ ∀ h, |h| < δ →
      ∫ t in a₁..b₁, ‖u (t + h) - u t‖ ^ 2 ≤ C * h ^ 2 := by
  set a₀ := (a + a₁) / 2 with ha₀
  set b₀ := (b₁ + c) / 2 with hb₀
  have hA : a < a₀ ∧ a₀ < a₁ := ⟨by linarith, by linarith⟩
  have hB : b₁ < b₀ ∧ b₀ < c := ⟨by linarith, by linarith⟩
  have h00 : a₀ ≤ b₀ := by linarith
  obtain ⟨C, hC⟩ := hs.exists_energy_bound hA.1 h00 hB.2
  refine ⟨C, min (a₁ - a₀) (b₀ - b₁), lt_min (by linarith) (by linarith), fun h hh => ?_⟩
  have hh' := lt_min_iff.1 hh
  have hI : Icc a₀ b₀ ⊆ Ioo a c := fun x hx => ⟨hA.1.trans_le hx.1, hx.2.trans_lt hB.2⟩
  have hmem : ∀ t ∈ Icc a₁ b₁, t ∈ Icc a₀ b₀ ∧ t + h ∈ Icc a₀ b₀ := fun t ht =>
    ⟨⟨by linarith [ht.1, hA.2], by linarith [ht.2, hB.1]⟩,
      ⟨by linarith [ht.1, neg_abs_le h, hh'.1], by linarith [ht.2, le_abs_self h, hh'.2]⟩⟩
  have hcoef : ∀ k, ContinuousOn (fun t => ⟪b k, u (t + h) - u t⟫) (Icc a₁ b₁) := fun k => by
    simp only [inner_sub_right]
    exact (((hs.continuousOn_coeff k).mono hI).comp
      (continuousOn_id.add continuousOn_const) fun t ht => (hmem t ht).2).sub
        ((hs.continuousOn_coeff k).mono fun t ht => hI (hmem t ht).1)
  refine intervalIntegral_norm_sq_le (b := b) h₁ (fun k =>
    ((hcoef k).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_ fun F => ?_
  · exact intervalIntegrable_norm_sub_sq hs.continuousOn hs.integrable ha h₁ hb
      (fun t ht => hI (hmem t ht).2)
  · rw [intervalIntegral.integral_finsetSum (f := fun k t => ⟪b k, u (t + h) - u t⟫ ^ 2)
      fun k _ => ((hcoef k).pow 2).intervalIntegrable_of_Icc h₁]
    simp only [inner_sub_right]
    have hp2 : ∀ k, IntervalIntegrable (fun t => (lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) ^ 2) volume
        a₀ b₀ := fun k => by
      have hlin : ContinuousOn (fun t => lam k * ⟪b k, u t⟫) (uIcc a₀ b₀) := by
        rw [uIcc_of_le h00]; exact continuousOn_const.mul ((hs.continuousOn_coeff k).mono hI)
      refine (((hC ∅).1 k).sub (hlin.pow 2).intervalIntegrable).congr fun t _ => ?_
      simp
    calc ∑ k ∈ F, ∫ t in a₁..b₁, (⟪b k, u (t + h)⟫ - ⟪b k, u t⟫) ^ 2
        ≤ ∑ k ∈ F, h ^ 2 * ∫ t in a₀..b₀, (lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hgi := intervalIntegrable_of_sq (countable_singleton t₀) h00
            (((innerSL ℝ (b k)).continuous.comp_continuousOn hs.continuousOn_rhs).mono fun x hx =>
              ⟨hI (Ioo_subset_Icc_self hx.1), hx.2⟩)
            (hs.intervalIntegrable_coeff_sq k hA.1 h00 hB.2)
          have hlin : ContinuousOn (fun t => lam k * ⟪b k, u t⟫) (uIcc a₀ b₀) := by
            rw [uIcc_of_le h00]; exact continuousOn_const.mul ((hs.continuousOn_coeff k).mono hI)
          exact integral_increment_sq_le (countable_singleton t₀) (by linarith [hh'.1]) h₁
            (by linarith [hh'.2]) ((hs.continuousOn_coeff k).mono hI)
            (fun t ht => hs.hasDerivAt_coeff k t (hI (Ioo_subset_Icc_self ht.1)) ht.2)
            (hlin.intervalIntegrable.add hgi) (hp2 k)
      _ = h ^ 2 * ∫ t in a₀..b₀, ∑ k ∈ F, (lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) ^ 2 := by
          rw [intervalIntegral.integral_finsetSum fun k _ => hp2 k, Finset.mul_sum]
      _ ≤ h ^ 2 * C := by
          refine mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_on h00
            ((IntervalIntegrable.sum F fun k _ => hp2 k).congr fun t _ => by simp)
            ((IntervalIntegrable.sum F fun k _ => (hC F).1 k).congr fun t _ => by simp)
            fun t _ => ?_).trans (hC F).2) (sq_nonneg h)
          exact Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (sq_nonneg _)
      _ = C * h ^ 2 := mul_comm _ _

include hs in
/-- **Regularity across the time**: if the increments of the right hand side are bounded by
those of the path, the path is continuously differentiable across the time, with a derivative
Hölder of order one half and square integrable `D u'`. -/
theorem exists_hasDerivAt [Countable ι] [CompleteSpace H] {a₁ a' b' b₁ : ℝ} (ha : a < a₁)
    (ha' : a₁ < a') (hat : a' < t₀) (htb : t₀ < b') (hb' : b' < b₁) (hb : b₁ < c)
    (hq : ∃ C M δ, 0 < δ ∧ ∀ h, |h| < δ → ∫ t in a₁..b₁, ‖g (t + h) - g t‖ ^ 2 ≤
      C * (∫ t in a₁..b₁, ‖u (t + h) - u t‖ ^ 2) + M * h ^ 2) :
    ∃ (w : ℝ → H) (C : ℝ),
      (∀ t ∈ Ioo a' b', HasDerivAt u (w t) t) ∧
      (∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ‖w t - w s‖ ^ 2 ≤ C * |t - s|) ∧
      (∀ k, ∀ t ∈ Icc a' b', t ≠ t₀ → ⟪b k, w t⟫ = lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫) ∧
      ∀ F : Finset ι, ∫ t in a'..b', ∑ k ∈ F, (lam k * ⟪b k, w t⟫) ^ 2 ≤ C := by
  classical
  obtain ⟨Cq, M, δq, hδq, hqb⟩ := hq
  obtain ⟨Cu, δu, hδu, hub⟩ := hs.exists_increment_bound ha (by linarith) hb
  set a₂ := (a₁ + a') / 2 with ha₂
  set b₂ := (b' + b₁) / 2 with hb₂
  have hA : a₁ < a₂ ∧ a₂ < a' := ⟨by linarith, by linarith⟩
  have hB : b' < b₂ ∧ b₂ < b₁ := ⟨by linarith, by linarith⟩
  have h22 : a₂ ≤ b₂ := by linarith
  have hab' : a' ≤ b' := by linarith
  obtain ⟨K, hK, hbd⟩ := exists_interior_sq_bound hA.2 hab' hB.1
  set δ := min (min δq δu) (min (a₁ - a) (c - b₁)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδq hδu) (lt_min (by linarith) (by linarith))
  set Q := K * (|Cq| * |Cu| + |M| + |Cu|)
  have hQ : 0 ≤ Q := by positivity
  set p : ι → ℝ → ℝ := fun k t => lam k * ⟪b k, u t⟫ + ⟪b k, g t⟫ with hp
  set y : ι → ℝ → ℝ → ℝ := fun k h t => (⟪b k, u (t + h)⟫ - ⟪b k, u t⟫) / h with hy
  have hstep : ∀ h, |h| < δ →
      ∀ t ∈ Icc a₁ b₁, t ∈ Ioo a c ∧ t + h ∈ Ioo a c := fun h hh t ht => by
    have := (lt_min_iff.1 (lt_min_iff.1 hh).2)
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [ht.1, neg_abs_le h], by linarith [ht.2, le_abs_self h]⟩⟩
  have hI₂ : Icc a₂ b₂ ⊆ Icc a₁ b₁ := Icc_subset_Icc hA.1.le hB.2.le
  have hI' : Icc a' b' ⊆ Icc a₂ b₂ := Icc_subset_Icc hA.2.le hB.1.le
  have hyc : ∀ k h, |h| < δ → h ≠ 0 → ContinuousOn (y k h) (Icc a₂ b₂) := fun k h hh h0 =>
    ((((hs.continuousOn_coeff k).comp (continuousOn_id.add continuousOn_const)
      fun t ht => (hstep h hh t (hI₂ ht)).2)).sub ((hs.continuousOn_coeff k).mono
        fun t ht => (hstep h hh t (hI₂ ht)).1)).div_const h
  -- the bounds on the difference quotients
  have hyb : ∀ h, |h| < δ → h ≠ 0 → ∀ F : Finset ι,
      (∫ t in a'..b', ∑ k ∈ F, (lam k * y k h t) ^ 2) ≤ Q ∧
      (∫ t in a'..b', ∑ k ∈ F, y k h t ^ 2) ≤ |Cu| ∧
      ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ∑ k ∈ F, (y k h t - y k h s) ^ 2 ≤ Q * |t - s| := by
    intro h hh h0 F
    obtain ⟨hh1, -⟩ := lt_min_iff.1 hh
    obtain ⟨hhq, hhu⟩ := lt_min_iff.1 hh1
    set r : ι → ℝ → ℝ := fun k t => (⟪b k, g (t + h)⟫ - ⟪b k, g t⟫) / h with hr
    set S : Set ℝ := {t₀, t₀ - h}
    have hSc : S.Countable := (Set.toFinite S).countable
    have hS : ∀ t ∉ S, t ≠ t₀ ∧ t + h ≠ t₀ := fun t ht =>
      ⟨fun e => ht (Or.inl e), fun e => ht (Or.inr (eq_sub_of_add_eq e))⟩
    have h11 : a₁ ≤ b₁ := by linarith
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero h0
    have hu2 := intervalIntegrable_norm_sub_sq hs.continuousOn
      hs.integrable ha h11 hb fun t ht => (hstep h hh t ht).2
    have hg2 := intervalIntegrable_norm_sub_sq hs.continuousOn_rhs
      hs.integrable_rhs ha h11 hb fun t ht => (hstep h hh t ht).2
    have hsub : uIcc a₂ b₂ ⊆ uIcc a₁ b₁ := by rwa [uIcc_of_le h22, uIcc_of_le h11]
    have hsub' : uIcc a' b' ⊆ uIcc a₂ b₂ := by rwa [uIcc_of_le h22, uIcc_of_le hab']
    have hyu : ∀ k t, y k h t = ⟪b k, u (t + h) - u t⟫ / h := fun k t => by
      simp [hy, inner_sub_right]
    have hrg : ∀ k t, r k t = ⟪b k, g (t + h) - g t⟫ / h := fun k t => by
      simp [hr, inner_sub_right]
    have hyd : ∀ k, ∀ t ∈ Ioo a₂ b₂ \ S,
        HasDerivAt (y k h) (lam k * y k h t + r k t) t := fun k t ht => by
      obtain ⟨h1, h2⟩ := hstep h hh t (hI₂ (Ioo_subset_Icc_self ht.1))
      have d1 := (hs.hasDerivAt_coeff k (t + h) h2 (hS t ht.2).2).comp_add_const t h
      refine ((d1.sub (hs.hasDerivAt_coeff k t h1 (hS t ht.2).1)).div_const h).congr_deriv ?_
      simp only [hy, hr]
      ring
    have hrc : ∀ k, ContinuousOn (r k) (Ioo a₂ b₂ \ S) := fun k => by
      have hgk := (innerSL ℝ (b k)).continuous.comp_continuousOn hs.continuousOn_rhs
      exact ((hgk.comp (continuousOn_id.add continuousOn_const) fun t ht =>
        ⟨(hstep h hh t (hI₂ (Ioo_subset_Icc_self ht.1))).2, (hS t ht.2).2⟩).sub (hgk.mono
          fun t ht => ⟨(hstep h hh t (hI₂ (Ioo_subset_Icc_self ht.1))).1,
            (hS t ht.2).1⟩)).div_const h
    have hr2 : ∀ k, IntervalIntegrable (fun t => r k t ^ 2) volume a₂ b₂ := fun k => by
      have h1 := (hg2.mono_set hsub).mul_const (h ^ 2)⁻¹
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h22] at h1 ⊢
      have hm : AEStronglyMeasurable (r k) (volume.restrict (Ioo a₂ b₂)) := by
        rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (hSc.measure_zero volume))]
        exact (hrc k).aestronglyMeasurable (measurableSet_Ioo.diff hSc.measurableSet)
      refine h1.mono' (hm.pow 2) (ae_of_all _ fun t => ?_)
      have h3 := sum_sq_coeff_le (b := b) {k} (g (t + h) - g t)
      rw [Finset.sum_singleton] at h3
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hrg, div_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hh2.le)
    have hm := fun k => hbd (lam k) (y k h) (r k) S hSc (hyc k h hh h0) (hyd k) (hrc k) (hr2 k)
    have hy2 : ∀ k, IntervalIntegrable (fun t => y k h t ^ 2) volume a₂ b₂ := fun k =>
      ((hyc k h hh h0).pow 2).intervalIntegrable_of_Icc h22
    have hub' : ∫ t in a₁..b₁, ‖u (t + h) - u t‖ ^ 2 ≤ |Cu| * h ^ 2 :=
      (hub h hhu).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hh2.le)
    have hgb : ∫ t in a₁..b₁, ‖g (t + h) - g t‖ ^ 2 ≤ (|Cq| * |Cu| + |M|) * h ^ 2 := by
      refine (hqb h hhq).trans ?_
      have h1 : Cq * (∫ t in a₁..b₁, ‖u (t + h) - u t‖ ^ 2) ≤ |Cq| * (|Cu| * h ^ 2) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _)
          (intervalIntegral.integral_nonneg h11 fun t _ => sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hub' (abs_nonneg _))
      nlinarith [le_abs_self M]
    have hbig : ∀ {φ : ℝ → H} {z : ι → ℝ → ℝ} {N : ℝ} {s t : ℝ}, a₁ ≤ s → s ≤ t → t ≤ b₁ →
        (∀ k x, z k x = ⟪b k, φ x⟫ / h) →
        (∀ k, IntervalIntegrable (fun x => z k x ^ 2) volume s t) →
        IntervalIntegrable (fun x => ‖φ x‖ ^ 2) volume a₁ b₁ →
        ∫ x in a₁..b₁, ‖φ x‖ ^ 2 ≤ N * h ^ 2 →
          ∫ x in s..t, ∑ k ∈ F, z k x ^ 2 ≤ N := by
      intro φ z N s t h1 hst h2 hz hzi hφ hN
      have hφ' : IntervalIntegrable (fun x => ‖φ x‖ ^ 2) volume s t := hφ.mono_set (by
        rw [uIcc_of_le hst, uIcc_of_le h11]; exact Icc_subset_Icc h1 h2)
      calc ∫ x in s..t, ∑ k ∈ F, z k x ^ 2 ≤ ∫ x in s..t, (h ^ 2)⁻¹ * ‖φ x‖ ^ 2 := by
            refine intervalIntegral.integral_mono_on hst
              ((IntervalIntegrable.sum F fun k _ => hzi k).congr fun x _ => by simp)
              (hφ'.const_mul _) fun x _ => ?_
            simp only [hz, div_pow, ← Finset.sum_div]
            rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (sum_sq_coeff_le F _) (inv_nonneg.2 hh2.le)
        _ = (h ^ 2)⁻¹ * ∫ x in s..t, ‖φ x‖ ^ 2 := intervalIntegral.integral_const_mul _ _
        _ ≤ (h ^ 2)⁻¹ * (N * h ^ 2) := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ hN) (inv_nonneg.2 hh2.le)
            exact intervalIntegral.integral_mono_interval h1 hst h2
              (ae_of_all _ fun x => sq_nonneg _) hφ
        _ = N := by field_simp
    have hY : ∀ {s t : ℝ}, a₂ ≤ s → s ≤ t → t ≤ b₂ → ∫ x in s..t, ∑ k ∈ F, y k h x ^ 2 ≤ |Cu| :=
      fun {s t} h1 hst h2 => hbig (φ := fun x => u (x + h) - u x) (hA.1.le.trans h1) hst
        (h2.trans hB.2.le) hyu
        (fun k => (hy2 k).mono_set (by
          rw [uIcc_of_le hst, uIcc_of_le h22]; exact Icc_subset_Icc h1 h2)) hu2 hub'
    have hR : ∫ x in a₂..b₂, ∑ k ∈ F, r k x ^ 2 ≤ |Cq| * |Cu| + |M| :=
      hbig (φ := fun x => g (x + h) - g x) hA.1.le h22 hB.2.le hrg hr2 hg2 hgb
    set e : ι → ℝ → ℝ := fun k t => (lam k * y k h t + r k t) ^ 2 + (lam k * y k h t) ^ 2
    have hei : ∀ k, IntervalIntegrable (e k) volume a' b' := fun k => (hm k).1.mono_set hsub'
    have htot : ∑ k ∈ F, ∫ t in a'..b', e k t ≤ Q := by
      refine (Finset.sum_le_sum fun k _ => (hm k).2).trans ?_
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ => (hr2 k).add (hy2 k)]
      simp only [Finset.sum_add_distrib]
      rw [intervalIntegral.integral_add
        ((IntervalIntegrable.sum F fun k _ => hr2 k).congr fun t _ => by simp)
        ((IntervalIntegrable.sum F fun k _ => hy2 k).congr fun t _ => by simp)]
      exact mul_le_mul_of_nonneg_left (add_le_add hR (hY le_rfl h22 le_rfl)) hK
    refine ⟨?_, hY hA.2.le hab' hB.1.le, ?_⟩
    · refine le_trans ?_ htot
      rw [← intervalIntegral.integral_finsetSum fun k _ => hei k]
      refine intervalIntegral.integral_mono_on hab' ?_
        ((IntervalIntegrable.sum F fun k _ => hei k).congr fun t _ => by simp) fun t _ =>
          Finset.sum_le_sum fun k _ => le_add_of_nonneg_left (sq_nonneg _)
      exact (continuousOn_finsetSum F fun k _ => ((continuousOn_const (c := lam k)).mul
        ((hyc k h hh h0).mono hI')).pow 2).intervalIntegrable_of_Icc hab'
    · suffices hwlog : ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', s ≤ t →
          ∑ k ∈ F, (y k h t - y k h s) ^ 2 ≤ Q * (t - s) by
        intro s hs' t ht
        rcases le_total s t with hst | hst
        · rw [abs_of_nonneg (sub_nonneg.2 hst)]
          exact hwlog s hs' t ht hst
        · rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hwlog t ht s hs' hst)
          ring
      intro s hs' t ht hst
      have hst' : uIcc s t ⊆ uIcc a' b' := by
        rw [uIcc_of_le hst, uIcc_of_le hab']; exact Icc_subset_Icc hs'.1 ht.2
      calc ∑ k ∈ F, (y k h t - y k h s) ^ 2
          ≤ ∑ k ∈ F, (t - s) * ∫ x in a'..b', e k x := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hp1 : IntervalIntegrable (fun x => lam k * y k h x + r k x) volume a₂ b₂ :=
              ((continuousOn_const.mul (hyc k h hh h0)).intervalIntegrable_of_Icc h22).add
                (intervalIntegrable_of_sq hSc h22 (hrc k) (hr2 k))
            have hp2 : IntervalIntegrable (fun x => (lam k * y k h x + r k x) ^ 2) volume a₂ b₂ :=
              ((hm k).1.sub (((continuousOn_const (c := lam k)).mul
                (hyc k h hh h0)).pow 2 |>.intervalIntegrable_of_Icc h22)).congr fun x _ => by simp
            rw [← integral_eq_of_hasDerivAt_off_countable_of_le (y k h) _ hst hSc
              ((hyc k h hh h0).mono ((Icc_subset_Icc hs'.1 ht.2).trans hI'))
              (fun x hx => hyd k x
                ⟨⟨by linarith [hs'.1, hx.1.1, hA.2], by linarith [ht.2, hx.1.2, hB.1]⟩, hx.2⟩)
              (hp1.mono_set (hst'.trans hsub'))]
            refine (sq_intervalIntegral_le hst (hp1.mono_set (hst'.trans hsub'))
              (hp2.mono_set (hst'.trans hsub'))).trans
              (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst))
            refine (intervalIntegral.integral_mono_on hst (hp2.mono_set (hst'.trans hsub'))
              ((hei k).mono_set hst') fun x _ => le_add_of_nonneg_right (sq_nonneg _)).trans ?_
            exact intervalIntegral.integral_mono_interval hs'.1 hst ht.2
              (ae_of_all _ fun x => by positivity) (hei k)
        _ ≤ Q * (t - s) := by
            rw [← Finset.mul_sum, mul_comm Q]
            exact mul_le_mul_of_nonneg_left htot (sub_nonneg.2 hst)
  have hlim : ∀ k, ∀ t ∈ Icc a' b', t ≠ t₀ →
      Tendsto (fun h => y k h t) (𝓝[≠] 0) (𝓝 (p k t)) := fun k t ht ht0 => by
    have hd := hasDerivAt_iff_tendsto_slope_zero.1 (hs.hasDerivAt_coeff k t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht0)
    simpa [hy, hp, div_eq_inv_mul] using hd
  set P := 2 * |Cu| / (b' - a') + 2 * Q * (b' - a') with hP
  have hysup : ∀ h, |h| < δ → h ≠ 0 → ∀ F : Finset ι, ∀ t ∈ Icc a' b',
      ∑ k ∈ F, y k h t ^ 2 ≤ P := by
    intro h hh h0 F t ht
    obtain ⟨-, h2, h3⟩ := hyb h hh h0 F
    have hi : IntervalIntegrable (fun s => ∑ k ∈ F, y k h s ^ 2) volume a' b' :=
      (continuousOn_finsetSum F fun k _ => ((hyc k h hh h0).mono
        (Icc_subset_Icc hA.2.le hB.1.le)).pow 2).intervalIntegrable_of_Icc hab'
    have h4 : (b' - a') * ∑ k ∈ F, y k h t ^ 2 ≤
        ∫ s in a'..b', (2 * (∑ k ∈ F, y k h s ^ 2) + 2 * Q * (b' - a')) := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on hab' intervalIntegrable_const
        ((hi.const_mul 2).add intervalIntegrable_const) fun s hs' => ?_
      have h5 : |t - s| ≤ b' - a' := abs_le.2 ⟨by linarith [ht.1, hs'.2], by linarith [ht.2, hs'.1]⟩
      have h6 : ∑ k ∈ F, y k h t ^ 2 ≤
          ∑ k ∈ F, (2 * y k h s ^ 2 + 2 * (y k h t - y k h s) ^ 2) :=
        Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (y k h t - 2 * y k h s)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6
      linarith [h3 s hs' t ht, mul_le_mul_of_nonneg_left h5 hQ]
    rw [intervalIntegral.integral_add (hi.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h4
    have hpos : 0 < b' - a' := by linarith
    rw [hP, ← mul_le_mul_iff_right₀ hpos, mul_add, mul_div_cancel₀ _ hpos.ne']
    linarith
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < δ ∧ h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hδ0)] with h h0 hh
    exact ⟨by simpa [Real.dist_eq] using hh, h0⟩
  set J := Icc a' b' \ {t₀}
  have hpsup : ∀ F : Finset ι, ∀ t ∈ J, ∑ k ∈ F, p k t ^ 2 ≤ P := fun F t ht =>
    le_of_tendsto (tendsto_finsetSum F fun k _ => (hlim k t ht.1 ht.2).pow 2)
      (hsmall.mono fun h hh => hysup h hh.1 hh.2 F t ht.1)
  have hphold : ∀ F : Finset ι, ∀ s ∈ J, ∀ t ∈ J,
      ∑ k ∈ F, (p k t - p k s) ^ 2 ≤ Q * |t - s| := fun F s hs' t ht =>
    le_of_tendsto (tendsto_finsetSum F fun k _ =>
        ((hlim k t ht.1 ht.2).sub (hlim k s hs'.1 hs'.2)).pow 2)
      (hsmall.mono fun h hh => (hyb h hh.1 hh.2 F).2.2 s hs'.1 t ht.1)
  -- the derivative off the time
  have hex : ∀ t ∈ J, ∃ w : H, ∀ k, ⟪b k, w⟫ = p k t := fun t ht => by
    refine ⟨b.repr.symm ⟨fun k => p k t, memℓp_gen' (C := P) fun F => ?_⟩, fun k => ?_⟩
    · simpa [Real.norm_eq_abs, sq_abs] using hpsup F t ht
    · rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  choose w₀ hw₀ using hex
  set W : ℝ → H := fun t => if ht : t ∈ J then w₀ t ht else 0
  have hW : ∀ k, ∀ t ∈ J, ⟪b k, W t⟫ = p k t := fun k t ht => by simp [W, ht, hw₀ t ht k]
  have hWh : ∀ s ∈ J, ∀ t ∈ J, ‖W t - W s‖ ^ 2 ≤ Q * |t - s| := fun s hs' t ht => by
    have h := b.hasSum_inner_mul_inner (W t - W s) (W t - W s)
    simp only [real_inner_comm (b _) (W t - W s), ← sq, real_inner_self_eq_norm_sq] at h
    refine le_of_tendsto h (Eventually.of_forall fun F => ?_)
    simpa [inner_sub_right, hW _ t ht, hW _ s hs'] using hphold F s hs' t ht
  have hne : (𝓝[J] t₀).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    refine closure_mono (show Ioc t₀ b' \ {t₀} ⊆ J from fun x hx =>
      ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩) ?_
    rw [sdiff_singleton_eq_self left_notMem_Ioc, closure_Ioc htb.ne]
    exact left_mem_Icc.2 htb.le
  obtain ⟨L, hL⟩ : ∃ L, Tendsto W (𝓝[J] t₀) (𝓝 L) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    refine ⟨W '' (J ∩ Metric.ball t₀ (ε ^ 2 / (4 * (Q + 1)))), image_mem_map (inter_mem
      self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)))),
      ?_⟩
    rintro _ ⟨s, ⟨hsJ, hsb⟩, rfl⟩ _ ⟨t, ⟨htJ, htb'⟩, rfl⟩
    rw [dist_eq_norm]
    have h1 : |s - t| < ε ^ 2 / (2 * (Q + 1)) := by
      rw [Metric.mem_ball, Real.dist_eq] at hsb htb'
      have h2 : ε ^ 2 / (2 * (Q + 1)) = ε ^ 2 / (4 * (Q + 1)) + ε ^ 2 / (4 * (Q + 1)) := by
        field_simp; ring
      rw [abs_sub_comm t] at *
      rw [h2]
      linarith [abs_sub_le s t₀ t, abs_sub_comm t₀ t]
    rw [lt_div_iff₀ (by positivity)] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [hWh t htJ s hsJ, abs_nonneg (s - t)])
  set w := update W t₀ L with hw
  have hwJ : ∀ t ∈ J, w t = W t := fun t ht => update_of_ne ht.2 _ _
  have hwh : ∀ s ∈ Icc a' b', ∀ t ∈ Icc a' b', ‖w t - w s‖ ^ 2 ≤ Q * |t - s| := by
    have hlimit : ∀ s ∈ J, ‖L - W s‖ ^ 2 ≤ Q * |t₀ - s| := fun s hs' =>
      le_of_tendsto_of_tendsto ((hL.sub_const (W s)).norm.pow 2)
        (((tendsto_id.sub_const s).abs).const_mul Q |>.mono_left nhdsWithin_le_nhds)
        (eventually_of_mem self_mem_nhdsWithin fun t ht => hWh s hs' t ht)
    intro s hs' t ht
    rcases eq_or_ne s t₀ with hs0 | hs0 <;> rcases eq_or_ne t t₀ with ht0 | ht0
    · simp [hs0, ht0]
    · rw [hs0, hwJ t ⟨ht, ht0⟩, hw, update_self, norm_sub_rev, abs_sub_comm]
      exact hlimit t ⟨ht, ht0⟩
    · rw [ht0, hwJ s ⟨hs', hs0⟩, hw, update_self]
      exact hlimit s ⟨hs', hs0⟩
    · rw [hwJ t ⟨ht, ht0⟩, hwJ s ⟨hs', hs0⟩]
      exact hWh s ⟨hs', hs0⟩ t ⟨ht, ht0⟩
  have hwc : ContinuousOn w (Icc a' b') := fun t ht => by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
      (eventually_of_mem self_mem_nhdsWithin fun s hs' => ?_)
      (g := fun s => Real.sqrt (Q * |s - t|)) ?_
    · exact Real.le_sqrt_of_sq_le (hwh t ht s hs')
    · have h : Continuous fun s => Real.sqrt (Q * |s - t|) := by fun_prop
      simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds
  have hu : ∀ t ∈ Icc a' b', u t = u a' + ∫ s in a'..t, w s := fun t ht => by
    refine b.repr.injective (lp.ext (funext fun k => ?_))
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_add_right]
    have hI : Icc a' t ⊆ Icc a' b' := Icc_subset_Icc le_rfl ht.2
    have hwi : IntervalIntegrable w volume a' t := (hwc.mono hI).intervalIntegrable_of_Icc ht.1
    have hwk : IntervalIntegrable (fun s => ⟪b k, w s⟫) volume a' t :=
      ((innerSL ℝ (b k)).continuous.comp_continuousOn (hwc.mono hI)).intervalIntegrable_of_Icc ht.1
    rw [show ⟪b k, ∫ s in a'..t, w s⟫ = ∫ s in a'..t, ⟪b k, w s⟫ from
      ((innerSL ℝ (b k)).intervalIntegral_comp_comm hwi).symm,
      integral_eq_of_hasDerivAt_off_countable_of_le (fun s => ⟪b k, u s⟫) _ ht.1
        (countable_singleton t₀) ((hs.continuousOn_coeff k).mono fun s hs' =>
          ⟨by linarith [hs'.1], by linarith [hs'.2, ht.2]⟩)
        (fun s hs' => ?_) hwk]
    · ring
    · have hsJ : s ∈ J := ⟨hI (Ioo_subset_Icc_self hs'.1), hs'.2⟩
      rw [hwJ s hsJ, hW k s hsJ]
      exact hs.hasDerivAt_coeff k s ⟨by linarith [hsJ.1.1], by linarith [hsJ.1.2]⟩ hsJ.2
  refine ⟨w, Q, fun t ht => ?_, hwh, fun k t ht ht0 => ?_, fun F => ?_⟩
  · have hn : Icc a' b' ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hd := intervalIntegral.integral_hasDerivAt_right
      ((hwc.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      (hwc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono
        (le_of_eq (nhdsWithin_eq_nhds.2 hn).symm))
      (hwc.continuousAt hn)
    exact (hd.const_add (u a')).congr_of_eventuallyEq (eventually_of_mem hn hu)
  · rw [hwJ t ⟨ht, ht0⟩]
    exact hW k t ⟨ht, ht0⟩
  · have hae : ∀ᵐ t : ℝ ∂volume, t ≠ t₀ := Measure.ae_ne volume t₀
    refine le_of_tendsto (f := fun h => ∫ t in a'..b', ∑ k ∈ F, (lam k * y k h t) ^ 2)
      (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (∑ k ∈ F, lam k ^ 2) * P) ?_ ?_ intervalIntegrable_const ?_)
      (hsmall.mono fun h hh => (hyb h hh.1 hh.2 F).1)
    · refine hsmall.mono fun h hh => ?_
      rw [uIoc_of_le hab']
      exact ((continuousOn_finsetSum F fun k _ => ((continuousOn_const (c := lam k)).mul
        ((hyc k h hh.1 hh.2).mono hI')).pow 2).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
    · refine hsmall.mono fun h hh => ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le hab'] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _),
        Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      simpa using hysup h hh.1 hh.2 {k} t (Ioc_subset_Icc_self ht)
    · filter_upwards [hae] with t ht0 ht
      rw [uIoc_of_le hab'] at ht
      have htJ : t ∈ J := ⟨Ioc_subset_Icc_self ht, ht0⟩
      refine tendsto_finsetSum F fun k _ => ?_
      rw [hwJ t htJ, hW k t htJ]
      exact ((hlim k t htJ.1 ht0).const_mul (lam k)).pow 2

end IsCrossingSolution

end FarTopology.InstantonClosed
