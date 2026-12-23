/-
The form ω^1_1 of the topological recursion near a ramification point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Structure

/-!
# The form `ω^1_1` near a ramification point

The form `ω^1_1` is a sum of the first three Taylor coefficients of the Bergman kernel at the
ramification points.  At a ramification point `a` it has a pole of order four, whose coefficient is
`1 / (8 u''(a) v'(a))`.

## Main result

* `RefinedNotions.TopologicalRecursion.exists_form_one_one_eq`: this sum, with the coefficient of the
  part with the highest pole.
-/

noncomputable section

open Filter TopologicalRecursion EynardOrantin Supplements.RamifiedRoot Metric
open StableMappingClass.Moduli FurtherTheory.RiemannRelations
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- At points that a local involution exchanges, the Bergman kernel has a double pole with the
coefficient `1 / 4`. -/
theorem exists_chartCoeff₂_eq {hAB : IsMarking A B} {K : X → X → ℂ} (hK : IsNormalised hAB K)
    {a : X} {σ : ℂ → ℂ} (hσ : AnalyticAt ℂ σ (extChartAt 𝓘(ℂ) a a))
    (h0 : σ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a)
    (h1 : deriv σ (extChartAt 𝓘(ℂ) a a) = -1)
    (hne : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), σ z ≠ z) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (extChartAt 𝓘(ℂ) a a) ∧ E (extChartAt 𝓘(ℂ) a a) = 1 / 4 ∧
      ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a),
        chartCoeff₂ K a z (σ z) = E z / (z - extChartAt 𝓘(ℂ) a a) ^ 2 := by
  obtain ⟨ρ, hρ, E, ht, h2, h3, h4⟩ := exists_differentiableOn_kernelCoeff hK (e := chartMem a)
    (mem_chart_target ℂ a)
  set c := extChartAt 𝓘(ℂ) a a with hc
  have hc' : c ∈ ball (chartAt ℂ a a) ρ := mem_ball_self hρ
  have h5 : ∀ᶠ z in 𝓝 c, z ∈ ball (chartAt ℂ a a) ρ := isOpen_ball.mem_nhds hc'
  have h6 : ∀ᶠ z in 𝓝 c, σ z ∈ ball (chartAt ℂ a a) ρ :=
    hσ.continuousAt.eventually (isOpen_ball.mem_nhds (h0.symm ▸ hc'))
  have h7 : AnalyticAt ℂ (fun z => E z (σ z)) c := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [h5, h6, hσ.eventually_analyticAt] with z hz hz' hσz
    have h8 := (Supplements.SeveralVariables.differentiableOn_uncurry isOpen_ball isOpen_ball h2
      h3).differentiableAt (prod_mem_nhds (isOpen_ball.mem_nhds hz) (isOpen_ball.mem_nhds hz'))
    exact h8.comp (f := fun z => (z, σ z)) z (differentiableAt_id.prodMk hσz.differentiableAt)
  have hd : AnalyticAt ℂ (fun z => 1 - dslope σ c z) c :=
    analyticAt_const.fun_sub (analyticAt_dslope_self hσ)
  have hd0 : 1 - dslope σ c c = 2 := by
    rw [dslope_same, h1]
    norm_num
  refine ⟨fun z => 1 / (1 - dslope σ c z) ^ 2 + (z - c) ^ 2 * E z (σ z),
    (analyticAt_const.fun_div (hd.fun_pow 2) (by rw [hd0]; norm_num)).fun_add
      (((analyticAt_id.fun_sub analyticAt_const).fun_pow 2).fun_mul h7), ?_, ?_⟩
  · simp only [hd0, sub_self]
    norm_num
  · filter_upwards [mem_nhdsWithin_of_mem_nhds h5, mem_nhdsWithin_of_mem_nhds h6, hne,
      self_mem_nhdsWithin] with z hz hz' hne (hzc : z ≠ c)
    have h8 : z - σ z = (z - c) * (1 - dslope σ c z) := by
      have h9 : σ z - c = (z - c) * dslope σ c z := by
        rw [← smul_eq_mul, sub_smul_dslope, h0]
      linear_combination -h9
    have h9 : z - c ≠ 0 := sub_ne_zero.2 hzc
    have h10 : 1 - dslope σ c z ≠ 0 := fun h => hne (by
      rw [h, mul_zero, sub_eq_zero] at h8
      exact h8.symm)
    have h11 : chartCoeff₂ K a z (σ z) = 1 / (z - σ z) ^ 2 + E z (σ z) := by
      rw [← h4 z hz _ hz' hne.symm, kernelCoeff, formOf_eq_chartCoeff _ (ht hz)]
      refine congrArg (fun η => chartCoeff η a z) (funext fun p => ?_)
      exact (formOf_eq_chartCoeff _ (ht hz')).symm
    rw [h11, h8]
    field_simp

variable {x ℓ : X → ℂ} {d : ℕ} {S : SpectralCurve x ℓ A B d}

/-- The integral of the Bergman kernel between conjugate points, to third order. -/
theorem exists_chartIntegral_eq {a p : X} (ha : a ∈ S.ramification) (hp : p ∉ S.ramification) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r (extChartAt 𝓘(ℂ) a a) ∧ ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a),
      chartIntegral (S.bergman p) a (S.conj a z) z =
        ∑ k ∈ Finset.range 3, (1 - dslope (S.conj a) (extChartAt 𝓘(ℂ) a a) z ^ (k + 1)) / (k + 1) *
          (z - extChartAt 𝓘(ℂ) a a) ^ (k + 1) * polarForm S.bergman a k p +
            (z - extChartAt 𝓘(ℂ) a a) ^ 4 * r z := by
  obtain ⟨h0, hτ, -⟩ := S.isDeckInvolution_conj a ha
  set τ := S.conj a
  set c := extChartAt 𝓘(ℂ) a a with hc
  obtain ⟨G, hG, hd, hv⟩ := exists_valueDiff_eq_sub
    (S.isNormalised.analyticAt a p fun h => hp (h ▸ ha))
  obtain ⟨r, hr, h1⟩ := exists_eq_sum_taylorCoeff hG 4
  refine ⟨fun z => r z - dslope τ c z ^ 4 * r (τ z), hr.fun_sub
    (((analyticAt_dslope_self hτ).fun_pow _).fun_mul
      ((h0.symm ▸ hr : AnalyticAt ℂ r (τ c)).comp hτ)), ?_⟩
  have hlim : Tendsto τ (𝓝 c) (𝓝 c) := by
    have := hτ.continuousAt.tendsto
    rwa [h0] at this
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((tendsto_id.prodMk_nhds hlim).eventually hv)]
    with z hz
  have h2 : τ z - c = (z - c) * dslope τ c z := by
    rw [← smul_eq_mul, sub_smul_dslope, h0]
  have h3 : ∀ k : ℕ, taylorCoeff c (k + 1) G = polarForm S.bergman a k p / (k + 1) := by
    intro k
    rw [eq_div_iff (Nat.cast_add_one_ne_zero k), mul_comm, ← taylorCoeff_deriv,
      taylorCoeff_congr hd]
    rfl
  have h4 : chartIntegral (S.bergman p) a (τ z) z = G z - G (τ z) := hz
  rw [h4, h1, h1 (τ z), ← hc, h2]
  simp only [Finset.sum_range_succ', Finset.sum_range_zero, h3, pow_zero, mul_one]
  push_cast
  ring

/-- **The form `ω^1_1`** is a sum of the first three Taylor coefficients of the Bergman kernel at
the ramification points, the last of them with the factor `1 / (24 u'' v')`. -/
theorem exists_form_one_one_eq (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0) :
    ∃ κ : X → ℕ → ℂ, (∀ a ∈ S.ramification,
        κ a 2 = 1 / (24 * (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a))) ∧
      ∀ p ∉ S.ramification, S.form 1 1 (fun _ => p) =
        ∑ a ∈ S.ramification, ∑ k ∈ Finset.range 3, κ a k * polarForm S.bergman a k p := by
  have key : ∀ a ∈ S.ramification, ∃ κ : ℕ → ℂ,
      κ 2 = 1 / (24 * (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a)) ∧
      ∀ p ∉ S.ramification, residue (fun z => S.kernel a p z * deriv (S.conj a) z *
        chartCoeff₂ S.bergman a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a) =
          ∑ k ∈ Finset.range 3, κ k * polarForm S.bergman a k p := by
    intro a ha
    have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S.conj a) :=
      S.isDeckInvolution_conj a ha
    have hne := hσ.eventually_ne
    obtain ⟨h0, hσa, hσ1, -, hdx, hdx0, hdx1⟩ := hσ
    set c := extChartAt 𝓘(ℂ) a a with hc
    obtain ⟨Y, hY, hY0, hY1⟩ := SpectralCurve.exists_analyticAt_valueDiff
      (SpectralCurve.analyticAt_dv ha) hσa h0 hσ1
    obtain ⟨E, hE, hE0, hE1⟩ := exists_chartCoeff₂_eq S.isNormalised hσa h0 hσ1
      (hne.mono fun z hz => hz.1)
    rw [← hc] at hE hE0 hE1 hY hY0 hY1
    set D := dslope (chartCoeff S.du a) c with hD
    have hDa : AnalyticAt ℂ D c := analyticAt_dslope_self hdx
    have hDc : D c = deriv (chartCoeff S.du a) c := dslope_same _ _
    have hYc : Y c = 2 * S.dv a := by rw [hY0, chartCoeff_self]
    have hv0 := hv a ha
    set Q : ℂ → ℂ := fun z => -(1 / 2) * deriv (S.conj a) z * E z / (Y z * D z) with hQ
    have hQa : AnalyticAt ℂ Q c := ((analyticAt_const.fun_mul hσa.deriv).fun_mul hE).fun_div
      (hY.fun_mul hDa) (by rw [hYc, hDc]; exact mul_ne_zero (mul_ne_zero two_ne_zero hv0) hdx1)
    set δ := dslope (S.conj a) c with hδ
    have hδa : AnalyticAt ℂ δ c := analyticAt_dslope_self hσa
    set F : ℕ → ℂ → ℂ := fun k z => (1 - δ z ^ (k + 1)) / (k + 1) * Q z with hF
    have hFa : ∀ k, AnalyticAt ℂ (F k) c := fun k =>
      ((analyticAt_const.fun_sub (hδa.fun_pow _)).fun_div analyticAt_const
        (Nat.cast_add_one_ne_zero k)).fun_mul hQa
    have hFm : ∀ k, MeromorphicAt (fun z => F k z / (z - c) ^ (3 - k)) c := fun k =>
      (hFa k).meromorphicAt.fun_div
        ((analyticAt_id.fun_sub analyticAt_const).fun_pow _).meromorphicAt
    refine ⟨fun k => residue (fun z => F k z / (z - c) ^ (3 - k)) c, ?_, fun p hp => ?_⟩
    · have h1 : residue (fun z => F 2 z / (z - c) ^ (3 - 2)) c = F 2 c := by
        simpa using residue_div_sub (hFa 2)
      refine h1.trans ?_
      rw [hF, hQ, hδ]
      simp only [dslope_same, hσ1, hE0, hYc, hDc]
      push_cast
      field_simp
      norm_num
    · obtain ⟨r, hr, h1⟩ := exists_chartIntegral_eq ha hp
      simp only [← hc, ← hδ] at hr h1
      have h2 : (fun z => S.kernel a p z * deriv (S.conj a) z *
          chartCoeff₂ S.bergman a z (S.conj a z)) =ᶠ[𝓝[≠] c] fun z =>
            ∑ k ∈ Finset.range 3, F k z / (z - c) ^ (3 - k) * polarForm S.bergman a k p +
              r z * Q z := by
        filter_upwards [h1, hY1, hE1, self_mem_nhdsWithin] with z h3 h4 h5 (h6 : z ≠ c)
        have h7 : z - c ≠ 0 := sub_ne_zero.2 h6
        have h8 : chartIntegral S.dv a (S.conj a z) z = (z - c) * Y z := h4
        have h9 : chartCoeff S.du a z = (z - c) * D z := by
          rw [hD, ← smul_eq_mul, sub_smul_dslope, hdx0, sub_zero]
        rw [SpectralCurve.kernel, h3, h8, h9, h5]
        simp only [hF, hQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        generalize z - c = w at h7
        generalize Y z = y
        generalize D z = u
        generalize polarForm S.bergman a 0 p = P₀
        generalize polarForm S.bergman a 1 p = P₁
        generalize polarForm S.bergman a 2 p = P₂
        generalize δ z = e
        generalize deriv (S.conj a) z = f
        generalize E z = k
        generalize r z = q
        by_cases h10 : y = 0
        · simp [h10]
        by_cases h11 : u = 0
        · simp [h11]
        push_cast
        field_simp
        ring
      rw [residue_congr h2, residue_add (MeromorphicAt.fun_sum fun k _ =>
        (hFm k).fun_mul (.const _ c)) (hr.fun_mul hQa).meromorphicAt,
        residue_sum _ fun k _ => (hFm k).fun_mul (.const _ c),
        residue_eq_zero_of_analyticAt (hr.fun_mul hQa), add_zero]
      exact Finset.sum_congr rfl fun k _ => residue_mul_const (hFm k) _
  choose! κ hκ h1 using key
  exact ⟨κ, hκ, fun p hp =>
    (S.form_one_one _).trans (Finset.sum_congr rfl fun a ha => h1 a ha p hp)⟩

end RefinedNotions.TopologicalRecursion

end
