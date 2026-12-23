/-
The integrals of the first forms of the topological recursion over short paths.
-/
import Canon.Lemmas.FurtherTheory.FinitePart.Series
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.BasePointLimit
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.OneOneForm

/-!
# The first forms over short paths from a ramification point

The first coefficient of the series of Borot and Eynard is made of the integrals of `ω^0_3` and
`ω^1_1`.  Over a short path from a ramification point `o` they grow like the inverse of the integral
of `(v - v(o)) du`.

## Main results

* `RefinedNotions.TopologicalRecursion.tendsto_action_mul`: the polar forms over a short path.
* `RefinedNotions.TopologicalRecursion.tendsto_action_mul_oneOne`: the form `ω^1_1`.
* `RefinedNotions.TopologicalRecursion.coeff_one_finitePartSeries_eq`: the first coefficient of the
  series of integrals, through the finite parts of the polar forms.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin FurtherTheory MeasureTheory PowerSeries
open Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff Real

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {x ℓ : X → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ}

section Path

variable {d : ℕ} {S : SpectralCurve x ℓ A B d}

/-- The number `u'' v'` at a ramification point. -/
def slopeProduct (S : SpectralCurve x ℓ A B d) (a : X) : ℂ :=
  deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a

/-- The finite part of the integral of a polar form over a path that starts at another ramification
point tends to zero with the length of the path. -/
theorem tendsto_polarForm_zero (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) {b : X} (hb : b ∈ S.ramification)
    (hb0 : b ≠ γ 0) {k : ℕ} {c : ℂ}
    (hc : HasFinitePart z (formAlong (polarForm S.bergman b k) γ) c) :
    Tendsto (fun s => c - ∫ t in s..1, formAlong (polarForm S.bergman b k) γ t) (𝓝[>] 0) (𝓝 0) := by
  have h2 : IntervalIntegrable (formAlong (polarForm S.bergman b k) γ) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (continuousOn_formAlong hγ fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    refine analyticAt_polarForm S.isNormalised (fun h => ?_) k
    obtain h3 | h3 := eq_or_lt_of_le ht.1
    · exact hb0 (by rw [← h, ← h3])
    · exact h1 t ⟨h3, ht.2⟩ (h ▸ hb)
  have h3 := (tendsto_integral h2).const_sub c
  have h4 := sub_eq_zero.2 (hc.unique (hasFinitePart_of_intervalIntegrable hc.1 h2))
  rwa [h4] at h3

/-- **One path from a ramification point `a`.**  The integral of `(v - v(a)) du` becomes small.  Its
product with the cube of the finite part of the first polar form at `a` tends to `-u'' v' / 3`, and
so does its product with the finite part of the third one. -/
theorem tendsto_action_mul (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (ha : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hv : IsLogBranch ℓ γ v)
    {c : (X → ℂ) → ℂ} (hc : ∀ φ ∈ polarForms S, HasFinitePart z (formAlong φ γ) (c φ)) :
    let P (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t
    let J (b : X) (k : ℕ) (s : ℝ) : ℂ :=
      c (polarForm S.bergman b k) - ∫ t in s..1, formAlong (polarForm S.bergman b k) γ t
    Tendsto P (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s => P s * J (γ 0) 0 s ^ 3) (𝓝[>] 0) (𝓝 (-(slopeProduct S (γ 0) / 3))) ∧
      Tendsto (fun s => P s * J (γ 0) 2 s) (𝓝[>] 0) (𝓝 (-(slopeProduct S (γ 0) / 3))) ∧
      (∀ k < 2, Tendsto (fun s => P s * J (γ 0) k s) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ b ∈ S.ramification, b ≠ γ 0 → ∀ k, Tendsto (J b k) (𝓝[>] 0) (𝓝 0) := by
  intro P J
  have h0 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ≠ γ 0 := fun s hs h => h1 s hs (h ▸ ha)
  have hw := tendsto_chart hγ (by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs using h0 s hs)
  set w : ℝ → ℂ := fun s => chartAt ℂ (γ 0) (γ s) - chartAt ℂ (γ 0) (γ 0) with hwdef
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have := (hw.mono_right nhdsWithin_le_nhds).sub_const (chartAt ℂ (γ 0) (γ 0))
    rwa [sub_self] at this
  have hwne : ∀ᶠ s in 𝓝[>] 0, w s ≠ 0 := by
    filter_upwards [hw.eventually self_mem_nhdsWithin] with s (hs : _ ≠ _)
    exact sub_ne_zero.2 hs
  have hP : Tendsto (fun s => P s / w s ^ 3) (𝓝[>] 0) (𝓝 (slopeProduct S (γ 0) / 3)) :=
    tendsto_action_div hγ ha h0 hv
  have hJ : ∀ k, Tendsto (fun s => w s ^ (k + 1) * J (γ 0) k s) (𝓝[>] 0) (𝓝 (-1)) := fun k =>
    tendsto_pow_mul_polarForm S.isNormalised hγ h0 k _
  refine ⟨?_, ?_, ?_, fun k hk => ?_, fun b hb hb0 k =>
    tendsto_polarForm_zero hγ h1 hb hb0 (hc _ ⟨b, hb, k, rfl⟩)⟩
  · have h2 := hP.mul (hw0.pow 3)
    rw [zero_pow three_ne_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hwne] with s hs
    field_simp
  · have h2 := hP.mul ((hJ 0).pow 3)
    rw [show slopeProduct S (γ 0) / 3 * (-1) ^ 3 = -(slopeProduct S (γ 0) / 3) by ring] at h2
    refine h2.congr' ?_
    filter_upwards [hwne] with s hs
    field_simp
    ring
  · have h2 := hP.mul (hJ 2)
    rw [mul_neg_one] at h2
    refine h2.congr' ?_
    filter_upwards [hwne] with s hs
    field_simp
  · have h2 := (hP.mul (hJ k)).mul (hw0.pow (2 - k))
    rw [zero_pow (by omega), mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hwne] with s hs
    have h3 : w s ^ 3 = w s ^ (k + 1) * w s ^ (2 - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h3]
    field_simp

/-- The integral of the form `ω^1_1` over a short path contributes `-1 / 72`. -/
theorem tendsto_action_mul_oneOne (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (ha : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hv : IsLogBranch ℓ γ v)
    {c : (X → ℂ) → ℂ} (hc : ∀ φ ∈ polarForms S, HasFinitePart z (formAlong φ γ) (c φ))
    {κ : X → ℕ → ℂ} (hκ : κ (γ 0) 2 = 1 / (24 * slopeProduct S (γ 0)))
    (h0 : slopeProduct S (γ 0) ≠ 0) :
    Tendsto (fun s => (∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t) *
      ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3, κ a k * (c (polarForm S.bergman a k) -
        ∫ t in s..1, formAlong (polarForm S.bergman a k) γ t)) (𝓝[>] 0) (𝓝 (-(1 / 72))) := by
  classical
  obtain ⟨h2, -, h3, h4, h5⟩ := tendsto_action_mul hγ ha h1 hv hc
  have h6 : ∀ a ∈ S.ramification, ∀ k ∈ Finset.range 3, Tendsto (fun s => κ a k *
      ((∫ t in (0 : ℝ)..s, (v t - v 0) * formAlong S.du γ t) * (c (polarForm S.bergman a k) -
        ∫ t in s..1, formAlong (polarForm S.bergman a k) γ t))) (𝓝[>] 0)
          (𝓝 (if a = γ 0 then if k = 2 then -(1 / 72) else 0 else 0)) := fun a ha' k hk => by
    by_cases hab : a = γ 0
    · subst hab
      rw [if_pos rfl]
      by_cases hk2 : k = 2
      · subst hk2
        have h7 := h3.const_mul (κ (γ 0) 2)
        have h8 : κ (γ 0) 2 * -(slopeProduct S (γ 0) / 3) = -(1 / 72) := by
          rw [hκ]
          field_simp
          norm_num
        rw [if_pos rfl]
        rwa [h8] at h7
      · rw [if_neg hk2]
        have h7 := (h4 k (by have := Finset.mem_range.1 hk; omega)).const_mul (κ (γ 0) k)
        rwa [mul_zero] at h7
    · rw [if_neg hab]
      have h7 := (h2.mul (h5 a ha' hab k)).const_mul (κ a k)
      rwa [mul_zero, mul_zero] at h7
  have h7 := tendsto_finsetSum _ fun a ha' => tendsto_finsetSum _ (h6 a ha')
  have h8 : ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3,
      (if a = γ 0 then if k = 2 then (-(1 / 72) : ℂ) else 0 else 0) = -(1 / 72) := by
    rw [Finset.sum_eq_single (γ 0) (fun a _ h => by simp [h]) fun h => (h ha).elim]
    simp
  rw [h8] at h7
  refine h7.congr fun s => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end Path

section Coefficient

variable {S : SpectralCurve x ℓ A B}

/-- The first coefficient of the series of integrals over a chain, through the finite parts of the
polar forms. -/
theorem coeff_one_finitePartSeries_eq (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0) {κ : X → ℕ → ℂ}
    (hκ : ∀ p ∉ S.ramification, S.form 1 1 (fun _ => p) =
      ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3, κ a k * polarForm S.bergman a k p)
    {ι : Type*} [Fintype ι] (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (w : ι → ℂ) {γ : ι → ℝ → X}
    (h1 : ∀ j, ∀ s ∈ Ioc (0 : ℝ) 1, γ j s ∉ S.ramification) {J : ι → (X → ℂ) → ℂ}
    (hJ : ∀ j, ∀ φ ∈ polarForms S, HasFinitePart z (formAlong φ (γ j)) (J j φ)) :
    coeff 1 (finitePartSeries S z w γ) = (∑ a ∈ S.ramification, (slopeProduct S a)⁻¹ *
      (∑ j, w j * J j (polarForm S.bergman a 0)) ^ 3) / 6 +
        ∑ j, w j * ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3,
          κ a k * J j (polarForm S.bergman a k) := by
  have h0 : ∀ a : X, polarForm S.bergman a 0 = fun p => S.bergman p a := fun a => funext fun p =>
    (taylorCoeff_zero _ _).trans (chartCoeff_self _ _)
  have h2 : ∀ q : Fin 3 → X, (∀ i, ∃ j, q i ∈ γ j '' Ioc 0 1) → S.form 0 3 q =
      ∑ a : S.ramification, (slopeProduct S a)⁻¹ * ∏ i, S.bergman (q i) a := fun q hq => by
    rw [SpectralCurve.form_zero_three hv fun i => ?_, ← Finset.sum_coe_sort]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_three, div_eq_inv_mul]
      rfl
    · obtain ⟨j, t, ht, h⟩ := hq i
      exact h ▸ h1 j t ht
  have h3 := sum_iteratedFinitePart (A := S.ramification) (φ := fun a p => S.bergman p a) (w := w)
    hz h2 (c := fun a j => J j (polarForm S.bergman a 0)) fun a j => by
      have h4 := hJ j _ ⟨a, a.2, 0, rfl⟩
      rwa [h0] at h4 ⊢
  rw [coeff_one_finitePartSeries, h3, Finset.sum_coe_sort S.ramification fun a =>
    (slopeProduct S a)⁻¹ * (∑ j, w j * J j (polarForm S.bergman a 0)) ^ 3]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) ?_)
  have h4 := hasFinitePart_sum (A := S.ramification × Fin 3) (fun a => κ a.1 a.2) hz
    fun a => hJ j _ ⟨a.1, a.1.2, a.2, rfl⟩
  have h5 : ∀ f : X → ℕ → ℂ, ∑ a : S.ramification × Fin 3, f a.1 a.2 =
      ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3, f a k := fun f => by
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort S.ramification fun a =>
      ∑ k ∈ Finset.range 3, f a k]
    exact Finset.sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (f a) 3
  refine (h4.congr fun t ht => ?_).finitePart_eq.trans
    (h5 fun a k => κ a k * J j (polarForm S.bergman a k))
  refine (h5 fun a k => κ a k * formAlong (polarForm S.bergman a k) (γ j) t).trans ?_
  show _ = S.form 1 1 (fun _ => γ j t) * velocity (γ j) t
  rw [hκ _ (h1 j t ht), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

end Coefficient

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The integral of a form over a short path. -/
theorem tendsto_integralAlong_comp_mul {η : X → ℂ}
    (h : IntervalIntegrable (formAlong η γ) volume 0 1) :
    Tendsto (fun s : ℝ => integralAlong η fun t => γ (s * t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_integral h).const_sub (∫ t in (0 : ℝ)..1, formAlong η γ t)
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have h2 : integralAlong η (fun t => γ (s * t)) = ∫ t in (0 : ℝ)..s, formAlong η γ t := by
    have h3 := intervalIntegral.smul_integral_comp_mul_left (f := formAlong η γ) (a := 0) (b := 1) s
    rw [mul_zero, mul_one] at h3
    rw [← h3]
    refine (intervalIntegral.integral_congr fun t _ => formAlong_comp_mul η γ s t).trans ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  have h3 : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (formAlong η γ) volume a b := fun a ha b hb => h.mono_set (by
      rw [uIcc_of_le zero_le_one]
      exact ordConnected_Icc.uIcc_subset ha hb)
  rw [h2, ← intervalIntegral.integral_add_adjacent_intervals
    (h3 0 (left_mem_Icc.2 zero_le_one) s ⟨hs.1.le, hs.2⟩)
    (h3 s ⟨hs.1.le, hs.2⟩ 1 (right_mem_Icc.2 zero_le_one)), add_sub_cancel_right]

end RefinedNotions.TopologicalRecursion

end
