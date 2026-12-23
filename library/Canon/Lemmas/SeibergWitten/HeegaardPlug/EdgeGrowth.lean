/-
Nearly convex functions on an interval, from one end to the middle.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nearly convex functions near the end of an interval

We consider two nonnegative functions `m` and `x` on an interval. The second derivative of `m` is at
least a function `k`, up to multiples of `m` and `x`, and `k` controls the derivative of `x`. Near
the end of a short interval both are controlled by the value of `m` at the end and by their
integrals farther inside, and the difference of `m` from this value is at most a multiple of the
distance.

## Main results

* `SeibergWitten.HeegaardPlug.IsNearlyConvexAt`: the conditions.
* `SeibergWitten.HeegaardPlug.exists_forall_le_of_isNearlyConvexAt`: the estimate.
-/

open MeasureTheory Set

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- At the time `t` the second derivative `m₂` of `m` is at least `k`, up to multiples of `m` and
`x` and up to `η`. If `k` is small, then so is the derivative `x₁` of `x`. -/
structure IsNearlyConvexAt (C η : ℝ) (m m₁ m₂ x x₁ k : ℝ → ℝ) (t : ℝ) : Prop where
  hasDerivAt : HasDerivAt m (m₁ t) t
  hasDerivAt_deriv : HasDerivAt m₁ (m₂ t) t
  hasDerivAt_snd : HasDerivAt x (x₁ t) t
  nonneg : 0 ≤ m t
  nonneg_snd : 0 ≤ x t
  nonneg_bound : 0 ≤ k t
  bound_le : k t ≤ m₂ t + C * (m t + x t) + η
  neg_mul_le (τ : ℝ) : -(τ * x₁ t) ≤ x t / 2 + C * τ ^ 2 * (k t + (m t + x t))

/-- A continuous function is equal to its mean somewhere. -/
private theorem exists_mul_eq_integral {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) : ∃ t ∈ Icc a b, (b - a) * g t = ∫ t in a..b, g t := by
  obtain ⟨t, ht, h⟩ := exists_eq_interval_average hab.ne (by rwa [uIcc_of_le hab.le])
  rw [uIoo_of_le hab.le] at ht
  refine ⟨t, Ioo_subset_Icc_self ht, ?_⟩
  rw [h, interval_average_eq_div, mul_div_cancel₀ _ (sub_pos.2 hab).ne']

/-- The small terms of the estimate. -/
private theorem le_of_small {C R N M η Z A : ℝ} (hC : 1 ≤ C) (hR : 0 < R) (hCR : 8 * (C * R) ≤ 1)
    (hN : 0 ≤ N) (hM : 0 ≤ M) (hη : 0 ≤ η) (hZ : 0 ≤ Z) (hA : A = 16 * N / R ^ 2 + C * (Z + N) + η)
    (h : Z ≤ R * M + R ^ 2 * A +
      2 * (8 * N + C * R * (R * A) + C * R * M + C * R ^ 2 * ((C + 1) * (Z + N) + η))) :
    Z ≤ (16 / R ^ 2 + 200 * C ^ 2) * (N + M + η) ∧
      A ≤ (16 / R ^ 2 + 200 * C ^ 2) * (N + M + η) := by
  have hR1 : R ≤ 1 / 8 := by nlinarith
  have hP0 : 0 ≤ C * R := by positivity
  have h1 : R ^ 2 * A = 16 * N + C * R * R * (Z + N) + R * R * η := by
    rw [hA]
    field_simp
  have h2 : C * R * (R * A) = 16 * (C * N) + C * R * (C * R) * (Z + N) + C * R * R * η := by
    rw [show C * R * (R * A) = C * (R ^ 2 * A) by ring, h1]
    ring
  have h3 : C * R ^ 2 * ((C + 1) * (Z + N) + η) =
      (C * R * (C * R) + C * R * R) * (Z + N) + C * R * R * η := by
    ring
  have h4 : C * R * R ≤ 1 / 64 := by nlinarith
  have h5 : C * R * (C * R) ≤ 1 / 64 := by nlinarith
  have h6 : R * R ≤ 1 / 64 := by nlinarith
  have h7 : C * R * R * (Z + N) ≤ 1 / 64 * (Z + N) := by gcongr
  have h8 : C * R * (C * R) * (Z + N) ≤ 1 / 64 * (Z + N) := by gcongr
  have h9 : C * R * R * η ≤ 1 / 64 * η := by gcongr
  have h10 : R * R * η ≤ 1 / 64 * η := by gcongr
  have h11 : R * M ≤ 1 / 8 * M := by gcongr
  have h12 : C * R * M ≤ 1 / 8 * M := by
    gcongr
    linarith
  have h13 : N ≤ C * N := le_mul_of_one_le_left hN hC
  have h14 : Z ≤ 80 * (C * N) + M + η := by
    rw [h1, h2, h3] at h
    linarith
  have h15 : Z ≤ 80 * C * (N + M + η) := by
    have h15 : M ≤ C * M := le_mul_of_one_le_left hM hC
    have h16 : η ≤ C * η := le_mul_of_one_le_left hη hC
    linarith
  have hS : 0 ≤ N + M + η := by positivity
  have h16 : 0 ≤ 16 / R ^ 2 * (N + M + η) := by positivity
  have h17 : C ≤ C ^ 2 := by nlinarith
  have h18 : C * (N + M + η) ≤ C ^ 2 * (N + M + η) := by gcongr
  have h19 : N + M + η ≤ C * (N + M + η) := le_mul_of_one_le_left hS hC
  have h20 : C * Z ≤ C * (80 * C * (N + M + η)) := by gcongr
  have h21 : 16 * N / R ^ 2 ≤ 16 / R ^ 2 * (N + M + η) := by
    rw [mul_div_right_comm]
    gcongr
    linarith
  constructor
  · linarith
  · have h22 : C * N ≤ C * (N + M + η) := by
      gcongr
      linarith
    rw [hA]
    linarith

/-- **Nearly convex functions near the end of a short interval.** -/
theorem exists_forall_le_of_isNearlyConvexAt {C R : ℝ} (hC : 1 ≤ C) (hR : 0 < R)
    (hCR : 8 * (C * R) ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ N η : ℝ) (m m₁ m₂ x x₁ k : ℝ → ℝ), 0 ≤ μ → μ ≤ R / 8 → 0 ≤ η →
      (∀ t ∈ Icc μ (3 * R / 4), IsNearlyConvexAt C η m m₁ m₂ x x₁ k t) →
      ∫ t in R / 8..3 * R / 4, (m t + x t) ≤ N →
      (∀ t ∈ Icc μ (R / 8), m t ≤ m μ + (t - μ) * (K * (N + m μ + η))) ∧
        ∫ t in μ..R / 8, (m t + x t) ≤ K * (N + m μ + η) := by
  refine ⟨16 / R ^ 2 + 200 * C ^ 2, by positivity, ?_⟩
  intro μ N η m m₁ m₂ x x₁ k hμ hμR hη H hN
  have hR1 : R ≤ 1 / 8 := by nlinarith
  set g : ℝ → ℝ := fun t => m t + x t
  have hmc : ContinuousOn m (Icc μ (3 * R / 4)) := fun t ht =>
    (H t ht).hasDerivAt.continuousAt.continuousWithinAt
  have hm₁c : ContinuousOn m₁ (Icc μ (3 * R / 4)) := fun t ht =>
    (H t ht).hasDerivAt_deriv.continuousAt.continuousWithinAt
  have hxc : ContinuousOn x (Icc μ (3 * R / 4)) := fun t ht =>
    (H t ht).hasDerivAt_snd.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc μ (3 * R / 4)) := hmc.add hxc
  have hg0 (t : ℝ) (ht : t ∈ Icc μ (3 * R / 4)) : 0 ≤ g t :=
    add_nonneg (H t ht).nonneg (H t ht).nonneg_snd
  have hJ {t : ℝ} (ht : t ∈ Icc μ (3 * R / 4)) : m t ≤ g t ∧ x t ≤ g t :=
    ⟨le_add_of_nonneg_right (H t ht).nonneg_snd, le_add_of_nonneg_left (H t ht).nonneg⟩
  -- integrals over parts of the interval
  have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc μ (3 * R / 4))) {a b : ℝ} (ha : μ ≤ a)
      (hab : a ≤ b) (hb : b ≤ 3 * R / 4) : IntervalIntegrable f volume a b :=
    (hf.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hI0 {f : ℝ → ℝ} (hf : ∀ t ∈ Icc μ (3 * R / 4), 0 ≤ f t) {a b : ℝ} (ha : μ ≤ a) (hab : a ≤ b)
      (hb : b ≤ 3 * R / 4) : 0 ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_nonneg hab fun t ht => hf t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hI {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc μ (3 * R / 4)))
      (hf : ∀ t ∈ Icc μ (3 * R / 4), 0 ≤ f t) {a b a' b' : ℝ} (ha : μ ≤ a) (haa : a ≤ a')
      (hab : a' ≤ b') (hbb : b' ≤ b) (hb : b ≤ 3 * R / 4) :
      ∫ t in a'..b', f t ≤ ∫ t in a..b, f t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint hfc ha haa (by linarith))
      (hint hfc (ha.trans haa) hab (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint hfc ha (haa.trans hab) (by linarith)) (hint hfc (by linarith) hbb hb)
    have h3 := hI0 hf ha haa (by linarith)
    have h4 := hI0 hf (ha.trans (haa.trans hab)) hbb hb
    linarith
  set Z : ℝ := ∫ t in μ..R / 8, g t
  have hZ0 : 0 ≤ Z := hI0 hg0 le_rfl hμR (by linarith)
  have hN0 : 0 ≤ N := (hI0 hg0 hμR (by linarith) le_rfl).trans hN
  have hZN : ∫ t in μ..3 * R / 4, g t ≤ Z + N := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint hgc le_rfl hμR (by linarith))
      (hint hgc hμR (by linarith) le_rfl)]
    linarith
  -- the functions are small somewhere, and the slope of the first one is small
  obtain ⟨t₂, ht₂, h₂⟩ := exists_mul_eq_integral (g := g) (a := R / 2) (b := 3 * R / 4)
    (by linarith) (hgc.mono (Icc_subset_Icc_left (by linarith)))
  obtain ⟨t₁, ht₁, h₁⟩ := exists_mul_eq_integral (g := g) (a := R / 8) (b := R / 4) (by linarith)
    (hgc.mono (Icc_subset_Icc hμR (by linarith)))
  have hg₂ : g t₂ * R ≤ 4 * N := by
    have := hI hgc hg0 hμR (a := R / 8) (a' := R / 2) (b' := 3 * R / 4) (b := 3 * R / 4)
      (by linarith) (by linarith) le_rfl le_rfl
    linarith
  have hg₁ : g t₁ * R ≤ 8 * N := by
    have := hI hgc hg0 hμR (a := R / 8) (a' := R / 8) (b' := R / 4) (b := 3 * R / 4) le_rfl
      (by linarith) (by linarith) le_rfl
    linarith
  have hμt₁ : μ ≤ t₁ := hμR.trans ht₁.1
  have ht₁R : t₁ ≤ 3 * R / 4 := by linarith [ht₁.2]
  obtain ⟨c, hc, hcm⟩ := exists_hasDerivAt_eq_slope m m₁ (a := R / 4) (b := t₂)
    (by linarith [ht₂.1]) (hmc.mono (Icc_subset_Icc (by linarith) ht₂.2))
    fun t ht => (H t ⟨by linarith [ht.1], by linarith [ht.2, ht₂.2]⟩).hasDerivAt
  have hc' : m₁ c ≤ 16 * N / R ^ 2 := by
    have h1 := (H (R / 4) ⟨by linarith, by linarith⟩).nonneg
    have h2 := (hJ (t := t₂) ⟨by linarith [ht₂.1], ht₂.2⟩).1
    rw [hcm, div_le_div_iff₀ (by linarith [ht₂.1]) (by positivity)]
    have h3 : (m t₂ - m (R / 4)) * R ≤ 4 * N := by nlinarith
    have h4 : R / 4 ≤ t₂ - R / 4 := by linarith [ht₂.1]
    nlinarith
  obtain ⟨A, hA⟩ : ∃ A, A = 16 * N / R ^ 2 + C * (Z + N) + η := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hm₁ (t : ℝ) (ht : t ∈ Icc μ (R / 4)) : m₁ t ≤ A := by
    have h1 : Icc t c ⊆ Icc μ (3 * R / 4) := Icc_subset_Icc ht.1 (by linarith [hc.2, ht₂.2])
    have h2 : t ≤ c := ht.2.trans hc.1.le
    have h3 : c ≤ 3 * R / 4 := hc.2.le.trans ht₂.2
    have h4 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := m₁) (g' := m₂)
      (φ := fun t => -(C * g t + η)) h2 (hm₁c.mono h1)
      (fun s hs => (H s (h1 (Ioo_subset_Icc_self hs))).hasDerivAt_deriv.hasDerivWithinAt)
      (((continuousOn_const.mul (hgc.mono h1)).add continuousOn_const).neg.integrableOn_Icc)
      fun s hs => by
        have := H s (h1 (Ioo_subset_Icc_self hs))
        linarith [this.nonneg_bound, this.bound_le]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add
      ((hint hgc ht.1 h2 h3).const_mul C) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h4
    have h5 := (hI hgc hg0 le_rfl ht.1 h2 h3 le_rfl).trans hZN
    have h6 : C * ∫ t in t..c, g t ≤ C * (Z + N) := by gcongr
    have h7 : (c - t) * η ≤ η := mul_le_of_le_one_left hη (by linarith [ht.1])
    linarith
  have hm (t : ℝ) (ht : t ∈ Icc μ (R / 4)) : m t ≤ m μ + (t - μ) * A := by
    have h1 : Icc μ t ⊆ Icc μ (3 * R / 4) := Icc_subset_Icc_right (by linarith [ht.2])
    have h4 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := m) (g' := m₁)
      (φ := fun _ => A) ht.1 (hmc.mono h1)
      (fun s hs => (H s (h1 (Ioo_subset_Icc_self hs))).hasDerivAt.hasDerivWithinAt)
      continuousOn_const.integrableOn_Icc fun s hs => hm₁ s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h4
    linarith
  -- the second function is small in the mean
  have ht₁' : Icc μ t₁ ⊆ Icc μ (3 * R / 4) := Icc_subset_Icc_right ht₁R
  have hgi := hint hgc le_rfl hμt₁ ht₁R
  have h₃ := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (g := fun t => (t - μ) * x t + C * R * ((t - μ) * m₁ t - m t))
    (g' := fun t => x t + (t - μ) * x₁ t + C * R * ((t - μ) * m₂ t))
    (φ := fun t => 1 / 2 * x t - C * R ^ 2 * ((C + 1) * g t + η)) hμt₁
    (((continuousOn_id.sub continuousOn_const).mul (hxc.mono ht₁')).add (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).mul (hm₁c.mono ht₁')).sub (hmc.mono ht₁'))))
    (fun t ht => by
      have h1 := H t (ht₁' (Ioo_subset_Icc_self ht))
      have h2 : HasDerivAt (fun s => s - μ) 1 t := (hasDerivAt_id' t).sub_const μ
      exact (((h2.fun_mul h1.hasDerivAt_snd).fun_add (((h2.fun_mul h1.hasDerivAt_deriv).fun_sub
        h1.hasDerivAt).const_mul (C * R))).congr_deriv (by ring)).hasDerivWithinAt)
    ((continuousOn_const.mul (hxc.mono ht₁')).sub (continuousOn_const.mul
      ((continuousOn_const.mul (hgc.mono ht₁')).add continuousOn_const))).integrableOn_Icc
    fun t ht => by
      have h1 := H t (ht₁' (Ioo_subset_Icc_self ht))
      have h2 := hg0 t (ht₁' (Ioo_subset_Icc_self ht))
      have h3 := h1.bound_le
      have h4 : -((t - μ) * x₁ t) ≤ x t / 2 + C * (t - μ) ^ 2 * (k t + g t) := h1.neg_mul_le (t - μ)
      have h5 : 0 ≤ t - μ := sub_nonneg.2 ht.1.le
      have h6 : t - μ ≤ R := by linarith [ht.2, ht₁.2]
      have h7 : C * (t - μ) ^ 2 * (k t + g t) ≤ C * R * (t - μ) * (k t + g t) := by
        have h7 : 0 ≤ k t + g t := add_nonneg h1.nonneg_bound h2
        have h8 : C * (t - μ) ^ 2 ≤ C * R * (t - μ) := by
          rw [sq, ← mul_assoc, mul_right_comm]
          gcongr
        gcongr
      have h8 : C * R * (t - μ) * (k t + g t) ≤
          C * R * (t - μ) * (m₂ t + ((C + 1) * g t + η)) := by
        have h8 : k t + g t ≤ m₂ t + ((C + 1) * g t + η) := by linarith
        gcongr
      have h9 : C * R * (t - μ) * ((C + 1) * g t + η) ≤ C * R ^ 2 * ((C + 1) * g t + η) := by
        have h9 : C * R * (t - μ) ≤ C * R ^ 2 := by
          rw [sq, ← mul_assoc]
          gcongr
        gcongr
      linarith
  rw [intervalIntegral.integral_sub ((hint hxc le_rfl hμt₁ ht₁R).const_mul (1 / 2))
    ((hgi.const_mul (C + 1)).add (intervalIntegrable_const (c := η)) |>.const_mul (C * R ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hgi.const_mul (C + 1)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h₃
  have h₅ : ∫ t in μ..R / 8, x t ≤ ∫ t in μ..t₁, x t :=
    hI hxc (fun t ht => (H t ht).nonneg_snd) le_rfl le_rfl hμR ht₁.1 ht₁R
  have h₆ : ∫ t in μ..t₁, g t ≤ Z + N := (hI hgc hg0 le_rfl le_rfl hμt₁ ht₁R le_rfl).trans hZN
  have hmμ := (H μ ⟨le_rfl, by linarith⟩).nonneg
  have h₇ : ∫ t in μ..R / 8, m t ≤ R * m μ + R ^ 2 * A := by
    have h1 : ∫ t in μ..R / 8, m t ≤ ∫ t in μ..R / 8, (m μ + R * A) := by
      refine intervalIntegral.integral_mono_on hμR (hint hmc le_rfl hμR (by linarith))
        intervalIntegrable_const fun t ht => (hm t ⟨ht.1, ht.2.trans (by linarith)⟩).trans ?_
      have : t - μ ≤ R := by linarith [ht.2]
      gcongr
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (R / 8 - μ) * (m μ + R * A) ≤ R * (m μ + R * A) := by
      have : R / 8 - μ ≤ R := by linarith
      gcongr
    linarith
  have h₈ : Z = (∫ t in μ..R / 8, m t) + ∫ t in μ..R / 8, x t :=
    intervalIntegral.integral_add (hint hmc le_rfl hμR (by linarith))
      (hint hxc le_rfl hμR (by linarith))
  -- all is bounded by the right side and a small part of the integral
  have ht₁μ : t₁ - μ ≤ R := by linarith [ht₁.2]
  have e1 : (t₁ - μ) * x t₁ ≤ 8 * N := by
    have h1 := (hJ (t := t₁) ⟨hμt₁, ht₁R⟩).2
    have h2 := (H t₁ ⟨hμt₁, ht₁R⟩).nonneg_snd
    calc (t₁ - μ) * x t₁ ≤ R * g t₁ := by gcongr
      _ ≤ 8 * N := by linarith
  have e2 : (t₁ - μ) * m₁ t₁ - m t₁ ≤ R * A := by
    have h1 := (H t₁ ⟨hμt₁, ht₁R⟩).nonneg
    have h2 : (t₁ - μ) * m₁ t₁ ≤ R * A :=
      (mul_le_mul_of_nonneg_left (hm₁ t₁ ⟨hμt₁, ht₁.2⟩) (sub_nonneg.2 hμt₁)).trans
        (mul_le_mul_of_nonneg_right ht₁μ hA0)
    linarith
  have e3 : (C + 1) * (∫ t in μ..t₁, g t) + (t₁ - μ) * η ≤ (C + 1) * (Z + N) + η := by
    have h3 : (t₁ - μ) * η ≤ η := mul_le_of_le_one_left hη (by linarith)
    have h4 : (C + 1) * (∫ t in μ..t₁, g t) ≤ (C + 1) * (Z + N) := by gcongr
    linarith
  have e4 : C * R * ((t₁ - μ) * m₁ t₁ - m t₁) ≤ C * R * (R * A) := by gcongr
  have e5 : C * R ^ 2 * ((C + 1) * (∫ t in μ..t₁, g t) + (t₁ - μ) * η) ≤
      C * R ^ 2 * ((C + 1) * (Z + N) + η) := by gcongr
  have e6 : Z ≤ R * m μ + R ^ 2 * A +
      2 * (8 * N + C * R * (R * A) + C * R * m μ + C * R ^ 2 * ((C + 1) * (Z + N) + η)) := by
    simp only [sub_self, zero_mul, zero_sub, mul_neg, zero_add] at h₃
    linarith
  obtain ⟨h₉, h₁₀⟩ := le_of_small hC hR hCR hN0 hmμ hη hZ0 hA e6
  refine ⟨fun t ht => (hm t ⟨ht.1, ht.2.trans (by linarith)⟩).trans ?_, h₉⟩
  have : 0 ≤ t - μ := sub_nonneg.2 ht.1
  gcongr

end SeibergWitten.HeegaardPlug
