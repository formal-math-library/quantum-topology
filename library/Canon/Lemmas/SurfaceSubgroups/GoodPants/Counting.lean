import Canon.Lemmas.Hyperbolic.FrameFlow.Periodisation
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Volume
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counting elements of a lattice with a smoothing kernel

Let `ρ` be a bump near the identity of `SL(2, ℂ)` whose correlations with its translates under a
discrete group `Γ` are close to a constant `c`. A sum of a function `Φ` over `g₀⁻¹ Γ g₁` is then
close to `c` times its integral, with an error given by the oscillation of `Φ` under small
two-sided translations and the number of group elements involved; that number is bounded by a
volume.

## Main results

* `Hyperbolic.GoodPants.abs_tsum_sub_le`: the counting estimate.
* `Hyperbolic.GoodPants.exists_ncard_le`: the number of group elements in a set is bounded by the
  volume of a neighbourhood.
-/

open Matrix MatrixGroups MeasureTheory Set Topology
open scoped Pointwise

noncomputable section

namespace Hyperbolic.GoodPants

variable {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] (μ : Measure SL(2, ℂ))
  [μ.IsHaarMeasure]

/-- The smoothed value of `Φ` at `δ`, written as an average over small translations. -/
theorem smoothed_sub_mul_le {ρ Φ : SL(2, ℂ) → ℝ} {U S : Set SL(2, ℂ)} {e M : ℝ} {δ : SL(2, ℂ)}
    (hρc : Continuous ρ) (hρs : HasCompactSupport ρ) (hρU : Function.support ρ ⊆ U)
    (hUinv : ∀ x ∈ U, x⁻¹ ∈ U) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x ∂μ = 1)
    (hΦm : Measurable Φ) (hS : IsCompact S) (hΦS : Function.support Φ ⊆ S)
    (hM : ∀ g, |Φ g| ≤ M) (hosc : ∀ x ∈ U, ∀ y ∈ U, |Φ (x * δ * y) - Φ δ| ≤ e) :
    Integrable (fun g => Φ g * ∫ x, ρ (g⁻¹ * x * δ) * ρ x ∂μ) μ ∧
      |(∫ g, Φ g * ∫ x, ρ (g⁻¹ * x * δ) * ρ x ∂μ ∂μ) - Φ δ| ≤ e := by
  have := FrameFlow.locallyCompactSpace_G
  have := FrameFlow.secondCountableTopology_G
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure μ
  have := isInvInvariant_of_isHaarMeasure μ
  obtain ⟨B, hB⟩ := hρc.bounded_above_of_compact_support hρs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  set F : SL(2, ℂ) × SL(2, ℂ) → ℝ := fun p => Φ p.1 * (ρ (p.1⁻¹ * p.2 * δ) * ρ p.2)
  have hFm : Measurable F := (hΦm.comp measurable_fst).mul
    ((hρc.comp (by fun_prop)).measurable.mul (hρc.comp (by fun_prop)).measurable)
  have hFsupp : Function.support F ⊆ S ×ˢ tsupport ρ := fun p hp => by
    simp only [F, Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨hΦS hp.1, subset_tsupport _ hp.2.2⟩
  have hFi : Integrable F (μ.prod μ) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S ×ˢ tsupport ρ) ?_
      fun p hp => Function.notMem_support.1 fun h => hp (hFsupp h)
    refine Measure.integrableOn_of_bounded (M := M * (B * B)) ?_ hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hS.measure_lt_top.ne hρs.measure_lt_top.ne
    · simp only [F, norm_mul, Real.norm_eq_abs]
      gcongr
      · exact hM _
      · exact hB _
      · exact hB _
  have hleft : Integrable (fun g => Φ g * ∫ x, ρ (g⁻¹ * x * δ) * ρ x ∂μ) μ :=
    hFi.integral_prod_left.congr (Filter.Eventually.of_forall fun g => by
      exact integral_const_mul (Φ g) fun x => ρ (g⁻¹ * x * δ) * ρ x)
  refine ⟨hleft, ?_⟩
  have hswap : ∫ g, Φ g * ∫ x, ρ (g⁻¹ * x * δ) * ρ x ∂μ ∂μ = ∫ x, ∫ g, F (g, x) ∂μ ∂μ := by
    rw [← integral_integral_swap hFi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => (integral_const_mul _ _).symm)
  have hsub : ∀ x, ∫ g, F (g, x) ∂μ = ρ x * ∫ y, Φ (x * δ * y) * ρ y⁻¹ ∂μ := fun x => by
    rw [← integral_mul_left_eq_self _ (x * δ), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [F, show (x * δ * y)⁻¹ * x * δ = y⁻¹ by group]
    ring
  have hρint : Integrable ρ μ := hρc.integrable_of_hasCompactSupport hρs
  have hρinv : Integrable (fun y => ρ y⁻¹) μ :=
    (hρc.comp continuous_inv).integrable_of_hasCompactSupport
      (hρs.comp_homeomorph (Homeomorph.inv _))
  have hρinv1 : ∫ y, ρ y⁻¹ ∂μ = 1 := by rw [integral_inv_eq_self, hρ1]
  have hinner : ∀ x ∈ U, |(∫ y, Φ (x * δ * y) * ρ y⁻¹ ∂μ) - Φ δ| ≤ e := by
    intro x hx
    have hint : Integrable (fun y => Φ (x * δ * y) * ρ y⁻¹) μ :=
      hρinv.bdd_mul (hΦm.comp (measurable_const_mul _)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hM _)
    rw [show Φ δ = ∫ y, Φ δ * ρ y⁻¹ ∂μ by rw [integral_const_mul, hρinv1, mul_one],
      ← integral_sub hint (hρinv.const_mul _)]
    calc |∫ y, Φ (x * δ * y) * ρ y⁻¹ - Φ δ * ρ y⁻¹ ∂μ|
        ≤ ∫ y, |Φ (x * δ * y) * ρ y⁻¹ - Φ δ * ρ y⁻¹| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, e * ρ y⁻¹ ∂μ := by
          refine integral_mono (hint.sub (hρinv.const_mul _)).abs (hρinv.const_mul _) fun y => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (hρ0 _)]
          rcases eq_or_ne (ρ y⁻¹) 0 with h | h
          · simp [h]
          · refine mul_le_mul_of_nonneg_right (hosc x hx y ?_) (hρ0 _)
            simpa using hUinv _ (hρU h)
      _ = e := by rw [integral_const_mul, hρinv1, mul_one]
  have hout : Integrable (fun x => ρ x * ∫ y, Φ (x * δ * y) * ρ y⁻¹ ∂μ) μ :=
    hFi.integral_prod_right.congr (Filter.Eventually.of_forall hsub)
  rw [hswap, integral_congr_ae (Filter.Eventually.of_forall hsub),
    show Φ δ = ∫ x, ρ x * Φ δ ∂μ by rw [integral_mul_const, hρ1, one_mul],
    ← integral_sub hout (hρint.mul_const _)]
  calc |∫ x, ρ x * (∫ y, Φ (x * δ * y) * ρ y⁻¹ ∂μ) - ρ x * Φ δ ∂μ|
      ≤ ∫ x, |ρ x * (∫ y, Φ (x * δ * y) * ρ y⁻¹ ∂μ) - ρ x * Φ δ| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, ρ x * e ∂μ := by
        refine integral_mono (hout.sub (hρint.mul_const _)).abs (hρint.mul_const _) fun x => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hρ0 _)]
        rcases eq_or_ne (ρ x) 0 with h | h
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hinner x (hρU h)) (hρ0 _)
    _ = e := by rw [integral_mul_const, hρ1, one_mul]

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- The set of group elements with `g₀⁻¹ γ g₁` in a compact set is finite. -/
theorem finite_translate_mem {K : Set SL(2, ℂ)} (hK : IsCompact K) (g₀ g₁ : SL(2, ℂ)) :
    {γ : Γ | g₀⁻¹ * γ * g₁ ∈ K}.Finite := by
  refine (FrameFlow.finite_setOf_mem Γ
    ((hK.image (continuous_const_mul g₀)).image (continuous_mul_const g₁⁻¹))).subset ?_
  intro γ hγ
  exact ⟨g₀ * (g₀⁻¹ * γ * g₁), ⟨_, hγ, rfl⟩, by group⟩

/-- **The counting estimate.** If the correlations of the bump `ρ` are within `E` of `c` on the
support of `Φ`, and `Φ` oscillates by at most `e` under small two-sided translations, then the sum
of `Φ` over `g₀⁻¹ Γ g₁` differs from `c ∫ Φ` by at most `e` for each element involved and `E ∫ |Φ|`. -/
theorem abs_tsum_sub_le {ρ Φ : SL(2, ℂ) → ℝ} {U S S' : Set SL(2, ℂ)} {e E M c : ℝ}
    {g₀ g₁ : SL(2, ℂ)}
    (hρc : Continuous ρ) (hρs : HasCompactSupport ρ) (hρU : Function.support ρ ⊆ U)
    (hU1 : (1 : SL(2, ℂ)) ∈ U) (hUinv : ∀ x ∈ U, x⁻¹ ∈ U) (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρ1 : ∫ x, ρ x ∂μ = 1)
    (hΦm : Measurable Φ) (hS : IsCompact S) (hΦS : Function.support Φ ⊆ S)
    (hM : ∀ g, |Φ g| ≤ M) (hS' : IsCompact S')
    (hmove : ∀ x ∈ U, ∀ y ∈ U, ∀ δ, Φ (x * δ * y) ≠ 0 → δ ∈ S')
    (hosc : ∀ x ∈ U, ∀ y ∈ U, ∀ δ ∈ S', |Φ (x * δ * y) - Φ δ| ≤ e)
    (hcorr : ∀ g, Φ g ≠ 0 →
      |(∑' γ : Γ, ∫ h, ρ (g⁻¹ * h * γ * g₁) * ρ (h * g₀) ∂μ) - c| ≤ E) :
    |(∑' γ : Γ, Φ (g₀⁻¹ * γ * g₁)) - c * ∫ g, Φ g ∂μ| ≤
      e * {γ : Γ | g₀⁻¹ * γ * g₁ ∈ S'}.ncard + E * ∫ g, |Φ g| ∂μ := by
  have := FrameFlow.isMulRightInvariant_of_isHaarMeasure μ
  have hfin := finite_translate_mem (Γ := Γ) hS' g₀ g₁
  set F := hfin.toFinset
  set corr : Γ → SL(2, ℂ) → ℝ := fun γ g =>
    ∫ x, ρ (g⁻¹ * x * (g₀⁻¹ * γ * g₁)) * ρ x ∂μ
  have hcorr' : ∀ γ g, ∫ h, ρ (g⁻¹ * h * (γ : Γ) * g₁) * ρ (h * g₀) ∂μ = corr γ g := fun γ g => by
    rw [← integral_mul_right_eq_self _ g₀⁻¹]
    simp only [corr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [show g⁻¹ * (x * g₀⁻¹) * γ * g₁ = g⁻¹ * x * (g₀⁻¹ * γ * g₁) by group,
      show x * g₀⁻¹ * g₀ = x by group]
  have hzero : ∀ γ ∉ F, ∀ g, Φ g ≠ 0 → corr γ g = 0 := fun γ hγ g hg => by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    rcases eq_or_ne (ρ x) 0 with h | h
    · simp [h]
    rcases eq_or_ne (ρ (g⁻¹ * x * (g₀⁻¹ * γ * g₁))) 0 with h' | h'
    · simp [h']
    refine absurd (hfin.mem_toFinset.2
      (hmove x (hρU h) _ (hUinv _ (hρU h')) (g₀⁻¹ * γ * g₁) ?_)) hγ
    rwa [show x * (g₀⁻¹ * γ * g₁) * (g⁻¹ * x * (g₀⁻¹ * γ * g₁))⁻¹ = g by group]
  have hsum : ∀ g, Φ g * (∑' γ : Γ, ∫ h, ρ (g⁻¹ * h * γ * g₁) * ρ (h * g₀) ∂μ) =
      ∑ γ ∈ F, Φ g * corr γ g := fun g => by
    rcases eq_or_ne (Φ g) 0 with h | h
    · simp [h]
    · rw [tsum_congr fun γ => hcorr' γ g, tsum_eq_sum fun γ hγ => hzero γ hγ g h, Finset.mul_sum]
  have hΦsum : ∑' γ : Γ, Φ (g₀⁻¹ * γ * g₁) = ∑ γ ∈ F, Φ (g₀⁻¹ * γ * g₁) :=
    tsum_eq_sum fun γ hγ => by_contra fun h => hγ (hfin.mem_toFinset.2
      (hmove 1 hU1 1 hU1 _ (by simpa using h)))
  have hloc : ∀ γ ∈ F, Integrable (fun g => Φ g * corr γ g) μ ∧
      |(∫ g, Φ g * corr γ g ∂μ) - Φ (g₀⁻¹ * γ * g₁)| ≤ e := fun γ hγ =>
    smoothed_sub_mul_le μ hρc hρs hρU hUinv hρ0 hρ1 hΦm hS hΦS hM
      fun x hx y hy => hosc x hx y hy _ (hfin.mem_toFinset.1 hγ)
  have hΦi : Integrable Φ μ :=
    IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S)
      (Measure.integrableOn_of_bounded (M := M) hS.measure_lt_top.ne hΦm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun g => hM g))
      fun g hg => Function.notMem_support.1 fun h => hg (hΦS h)
  set T : SL(2, ℂ) → ℝ := fun g => ∑ γ ∈ F, Φ g * corr γ g with hT
  have hTi : Integrable T μ := integrable_finsetSum _ fun γ hγ => (hloc γ hγ).1
  have h1 : |(∫ g, T g ∂μ) - ∑ γ ∈ F, Φ (g₀⁻¹ * γ * g₁)| ≤
      e * {γ : Γ | g₀⁻¹ * γ * g₁ ∈ S'}.ncard := by
    rw [hT, integral_finsetSum _ fun γ hγ => (hloc γ hγ).1, ← Finset.sum_sub_distrib,
      ncard_eq_toFinset_card _ hfin]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun γ hγ => (hloc γ hγ).2).trans ?_)
    rw [nsmul_eq_mul, mul_comm]
  have h2 : |(∫ g, T g ∂μ) - c * ∫ g, Φ g ∂μ| ≤ E * ∫ g, |Φ g| ∂μ := by
    rw [← integral_const_mul, ← integral_sub hTi (hΦi.const_mul _), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hTi.sub (hΦi.const_mul _)).abs (hΦi.abs.const_mul _) fun g => ?_)
    show |T g - c * Φ g| ≤ E * |Φ g|
    rw [show T g = _ from (hsum g).symm, mul_comm c, ← mul_sub, abs_mul, mul_comm E]
    rcases eq_or_ne (Φ g) 0 with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hcorr g h) (abs_nonneg _)
  rw [hΦsum]
  calc |(∑ γ ∈ F, Φ (g₀⁻¹ * γ * g₁)) - c * ∫ g, Φ g ∂μ|
      ≤ |(∑ γ ∈ F, Φ (g₀⁻¹ * γ * g₁)) - ∫ g, T g ∂μ| + |(∫ g, T g ∂μ) - c * ∫ g, Φ g ∂μ| :=
        abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm]; exact add_le_add h1 h2

/-- The number of elements of `g₀⁻¹ Γ g₁` in a set is bounded by a multiple of the volume of a
neighbourhood of it, uniformly for `g₁` in a compact set. -/
theorem exists_ncard_le {K V : Set SL(2, ℂ)} (hK : IsCompact K) (hV : IsCompact V)
    (hV1 : V ∈ 𝓝 (1 : SL(2, ℂ))) :
    ∃ A : ℝ, ∀ S' : Set SL(2, ℂ), IsCompact S' → ∀ g₀, ∀ g₁ ∈ K,
      ({γ : Γ | g₀⁻¹ * γ * g₁ ∈ S'}.ncard : ℝ) ≤ A * μ.real (S' * V) := by
  have := FrameFlow.locallyCompactSpace_G
  have hC : IsCompact (V⁻¹ * K⁻¹) := hV.inv.mul hK.inv
  obtain ⟨N, hN⟩ := FrameFlow.exists_ncard_mul_mem_le Γ hC
  have hVpos : 0 < μ.real V :=
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ hV1).ne' hV.measure_lt_top.ne
  refine ⟨N / μ.real V, fun S' hS' g₀ g₁ hg₁ => ?_⟩
  have hfin := finite_translate_mem (Γ := Γ) hS' g₀ g₁
  set F := hfin.toFinset
  have hW : IsCompact (S' * V) := hS'.mul hV
  have hmeas : ∀ a : SL(2, ℂ), MeasurableSet ((fun x => a * x) '' V) := fun a =>
    (hV.image (continuous_const_mul a)).measurableSet
  have hfin' : ∀ a : SL(2, ℂ), μ ((fun x => a * x) '' V) ≠ ⊤ := fun a =>
    (hV.image (continuous_const_mul a)).measure_lt_top.ne
  have hvol : ∀ a : SL(2, ℂ), μ.real ((fun x => a * x) '' V) = μ.real V := fun a => by
    rw [image_mul_left, Measure.real, Measure.real, measure_preimage_mul]
  have hi : ∀ γ ∈ F, Integrable
      (((fun x => g₀⁻¹ * (γ : SL(2, ℂ)) * g₁ * x) '' V).indicator fun _ => (1 : ℝ)) μ :=
    fun γ _ => (integrable_indicator_iff (hmeas _)).2
      (integrableOn_const (hfin' _))
  have hle : ∀ x, ∑ γ ∈ F, ((fun y => g₀⁻¹ * (γ : SL(2, ℂ)) * g₁ * y) '' V).indicator
      (fun _ => (1 : ℝ)) x ≤ (S' * V).indicator (fun _ => (N : ℝ)) x := by
    intro x
    classical
    simp only [indicator_apply, Finset.sum_boole]
    by_cases hx : x ∈ S' * V
    · rw [if_pos hx, Nat.cast_le]
      refine le_trans ?_ (hN (x⁻¹ * g₀⁻¹))
      rw [← ncard_coe_finset]
      refine ncard_le_ncard (fun γ hγ => ?_) (FrameFlow.finite_setOf_mul_mem Γ hC _)
      obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hγ)).2
      refine ⟨y⁻¹, inv_mem_inv.2 hy, g₁⁻¹, inv_mem_inv.2 hg₁, ?_⟩
      rw [← hxy]; group
    · rw [if_neg hx]
      refine le_of_eq (Nat.cast_eq_zero.2 ?_)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro γ hγ ⟨y, hy, rfl⟩
      exact hx ⟨_, hfin.mem_toFinset.1 hγ, y, hy, rfl⟩
  have hint : Integrable ((S' * V).indicator fun _ => (N : ℝ)) μ :=
    (integrable_indicator_iff hW.measurableSet).2 (integrableOn_const hW.measure_lt_top.ne)
  have h := integral_mono (integrable_finsetSum _ hi) hint hle
  simp only [integral_finsetSum _ hi, integral_indicator_const, hmeas, hW.measurableSet,
    hvol, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, mul_one] at h
  rw [ncard_eq_toFinset_card _ hfin, div_mul_eq_mul_div, le_div_iff₀ hVpos]
  linarith

end Hyperbolic.GoodPants
