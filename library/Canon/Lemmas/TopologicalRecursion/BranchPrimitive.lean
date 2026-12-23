/-
The integrals of the topological recursion from a branchpoint, with their constants.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Basic
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.FinitePart

/-!
# The one-forms of the recursion from a branchpoint

The one-forms of the topological recursion have at every branchpoint a primitive with the constant
zero.  It gives the finite part of the integral in the coordinate `√(u - u(o))`, and the ordinary
integral of a form without a pole at the branchpoint.

## Main results

* `TopologicalRecursion.exists_hasBranchIntegral_evenForm`: the one-forms of the recursion.
* `TopologicalRecursion.hasBranchIntegral_integralAlong`: forms without a pole at the branchpoint.
-/

noncomputable section

namespace TopologicalRecursion

open Filter Set EynardOrantin FurtherTheory MeasureTheory Symmetry Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g d : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B d) (i : S.ramification × ℕ)

/-- A one-form of the recursion has a primitive at a ramification point that is, in the square root
coordinate, a multiple of an odd power up to something that tends to `0`. -/
theorem exists_oddPrimitive_evenForm (b : S.ramification) :
    ∃ (F : ℂ → ℂ) (k : ℂ), (∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) b.1 b.1),
        HasDerivAt F (chartCoeff (evenForm S i) b w) w) ∧
      Tendsto (fun w => F w + F (S.conj b w)) (𝓝[≠] (extChartAt 𝓘(ℂ) b.1 b.1)) (𝓝 0) ∧
        Tendsto (fun ζ => F (rootParam S b ζ) + k * (ζ ^ (2 * i.2 + 1))⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  classical
  obtain ⟨ρ, E, hE⟩ := exists_isRegularPart S i.1 b
  obtain ⟨H, hH, h1, -⟩ := exists_valueDiff_eq_sub (hE.analyticAt (2 * i.2))
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = if i.1 = b then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨φ, hφ, hφ0, hφ1, h2, h3⟩ := exists_localInverse (analyticAt_rootParam S b)
    (deriv_rootParam_zero S b ▸ one_ne_zero)
  rw [rootParam_zero] at hφ hφ0 hφ1 h3
  set c := extChartAt 𝓘(ℂ) b.1 b.1
  have hφt : Tendsto φ (𝓝[≠] c) (𝓝[≠] 0) := by
    have := hφ.differentiableAt.hasDerivAt.tendsto_nhdsNE
      (by rw [hφ1, deriv_rootParam_zero, inv_one]; exact one_ne_zero)
    rwa [hφ0] at this
  have hφ2 : Tendsto φ (𝓝[≠] c) (𝓝 0) := hφt.mono_right nhdsWithin_le_nhds
  have hφ3 : Tendsto (fun w => -φ w) (𝓝[≠] c) (𝓝 0) := by simpa using hφ2.neg
  have hH0 : Tendsto (fun ζ => H ζ - H 0) (𝓝 0) (𝓝 0) := by
    simpa using hH.continuousAt.tendsto.sub_const (H 0)
  refine ⟨fun w => -k * (φ w ^ (2 * i.2 + 1))⁻¹ + (H (φ w) - H 0), k, ?_, ?_, ?_⟩
  · filter_upwards [hφt.eventually (hE.eventually_evenForm i.2), hφ2.eventually h1,
      hφt self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hφ.eventually_analyticAt,
      hφ2.eventually hH.eventually_analyticAt, mem_nhdsWithin_of_mem_nhds h3.eventually_nhds,
      hφ2.eventually (analyticAt_rootParam S b).eventually_analyticAt]
      with w e1 e2 (e3 : φ w ≠ 0) e4 e5 e6 e7
    have h4 := (e7.differentiableAt.hasDerivAt.comp w e4.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id w).congr_of_eventuallyEq e6)
    have h5 := (((hasDerivAt_pow (2 * i.2 + 1) (φ w)).fun_inv (pow_ne_zero _ e3)).const_mul
      (-k)).fun_add (e5.differentiableAt.hasDerivAt.sub_const (H 0))
    refine (h5.comp w e4.differentiableAt.hasDerivAt).congr_deriv ?_
    rw [← mul_one (chartCoeff _ _ _), ← h4, ← mul_assoc]
    refine congrArg (· * _) ?_
    rw [rootCoeff, e6.self_of_nhds] at e1
    rw [e1, e2]
    refine congrArg (· + _) ?_
    rw [hk]
    split_ifs
    · push_cast
      field_simp
      ring
    · simp
  · have h5 := (hH0.comp hφ2).add (hH0.comp hφ3)
    rw [add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [hφ2.eventually (eventually_conj_rootParam S b), mem_nhdsWithin_of_mem_nhds h3,
      hφ3.eventually h2] with w e1 e2 e3
    rw [e2] at e1
    rw [e1, e3, Odd.neg_pow ⟨i.2, rfl⟩, inv_neg, Function.comp_apply, Function.comp_apply]
    ring
  · refine (hH0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with ζ e1
    rw [e1]
    ring

variable {S} {γ : ℝ → X} {z : ℝ → ℂ}

/-- **The integral of a one-form of the recursion from a ramification point** is the finite part in
the coordinate `√(u - u(o))`. -/
theorem exists_hasBranchIntegral_evenForm (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1)) {κ : ℂ} (hκ : κ ≠ 0)
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, κ * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
    ∃ c, HasBranchIntegral S (evenForm S i) γ c ∧
      HasFinitePart z (formAlong (evenForm S i) γ) c := by
  have h2 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  obtain ⟨F, k, hd, hodd, hF⟩ := exists_oddPrimitive_evenForm S i ⟨γ 0, h0⟩
  obtain ⟨c, hc, h3⟩ :=
    exists_hasBranchIntegral hγ h0 h1 (continuousOn_evenForm S i hγ h1) hd hodd
  refine ⟨c, hc, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q ^ 2 = κ := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hκ (by rw [← hq, zero_pow two_ne_zero])
  have hy : ContinuousOn (fun s => q * z s) (Icc 0 1) := continuousOn_const.mul hz
  have hy2 : ∀ s ∈ Icc (0 : ℝ) 1, (q * z s) ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t :=
    fun s hs => by rw [← hz2 s hs, mul_pow, hq]
  obtain ⟨r, hr, h8⟩ := exists_eq_rootParam hγ h0 h2 hy hy2
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝[≠] 0) :=
    (exists_coordinate (η := S.du) hγ (S.isDeckInvolution_conj _ h0) h2 hz hκ hz2).1
  have hr0 : Tendsto (fun s => r * (q * z s)) (𝓝[>] 0) (𝓝[≠] 0) := by
    obtain ⟨e1, e2⟩ := tendsto_nhdsWithin_iff.1 hz0
    exact tendsto_nhdsWithin_iff.2 ⟨by simpa using (e1.const_mul q).const_mul r, e2.mono
      fun s hs => mul_ne_zero hr (mul_ne_zero hq0 hs)⟩
  refine ⟨hz0, hc.2.1,
    Polynomial.C (k * ((r * q) ^ (2 * i.2 + 1))⁻¹) * Polynomial.X ^ (2 * i.2 + 1), by simp, ?_⟩
  have h9 := (hF.comp hr0).const_sub c
  rw [sub_zero] at h9
  refine h9.congr' ?_
  filter_upwards [h3, h8] with s e1 e2
  rw [← e1, e2]
  simp only [Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, inv_pow, mul_pow, mul_inv]
  ring

/-- The integral of a one-form without a pole at the branchpoint is the ordinary one. -/
theorem hasBranchIntegral_integralAlong {φ : X → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : γ 0 ∈ S.ramification)
    (h : AnalyticAt ℂ (chartCoeff φ (γ 0)) (extChartAt 𝓘(ℂ) (γ 0) (γ 0)))
    (hφ : IntervalIntegrable (formAlong φ γ) volume 0 1) :
    HasBranchIntegral S φ γ (integralAlong φ γ) := by
  obtain ⟨G, hG, h1, -⟩ := exists_valueDiff_eq_sub h
  set c := extChartAt 𝓘(ℂ) (γ 0) (γ 0)
  have h2 : ∀ᶠ w in 𝓝 c, HasDerivAt G (chartCoeff φ (γ 0) w) w := by
    filter_upwards [h1, hG.eventually_analyticAt] with w e1 e2
    exact e1 ▸ e2.differentiableAt.hasDerivAt
  have hI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (formAlong φ γ) volume 0 s ∧
      IntervalIntegrable (formAlong φ γ) volume s 1 :=
    ⟨hφ.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2),
      hφ.mono_set (by rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.1)⟩
  refine ⟨h0, fun s hs => (hI s (Ioc_subset_Icc_self hs)).2, fun w => G w - G c, ?_, ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (h2.mono fun w hw => hw.sub_const _)
  · obtain ⟨h3, h4, -⟩ := S.isDeckInvolution_conj _ h0
    have h5 : Tendsto (fun w => (G w - G c) + (G (S.conj (γ 0) w) - G c)) (𝓝 c)
        (𝓝 ((G c - G c) + (G c - G c))) := by
      refine (hG.continuousAt.tendsto.sub_const _).add (Tendsto.sub_const ?_ _)
      have h6 : Tendsto (S.conj (γ 0)) (𝓝 c) (𝓝 c) := by
        have := h4.continuousAt.tendsto
        rwa [h3] at this
      exact hG.continuousAt.tendsto.comp h6
    rw [sub_self, add_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  · have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => G (chartAt ℂ (γ 0) (γ s)))
        (formAlong φ γ s) s := by
      filter_upwards [eventually_chart hγ 0,
        (contDiffAt_chart hγ 0).continuousAt.tendsto.eventually h2] with s e1 e2
      exact hasDerivAt_comp_chart hγ e1.1 e2
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
    filter_upwards [Ioo_mem_nhdsGT hε, Ioc_mem_nhdsGT zero_lt_one] with s hs hs1
    obtain ⟨h5, h6⟩ := hI s (Ioc_subset_Icc_self hs1)
    have h7 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => G (chartAt ℂ (γ 0) (γ s))) (fun t ht => h4 t ?_) h5
    · exact (congrArg (· + _) h7.symm).trans
        (intervalIntegral.integral_add_adjacent_intervals h5 h6)
    · rw [uIcc_of_le hs.1.le] at ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hs.2

end TopologicalRecursion

end
