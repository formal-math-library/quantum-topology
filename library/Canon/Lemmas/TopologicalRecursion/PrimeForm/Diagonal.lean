/-
Odd theta functions next to the diagonal.
-/
import Canon.Lemmas.TopologicalRecursion.PrimeForm.CrossRatio

/-!
# Odd theta functions next to the diagonal

Along a curve the difference of the values of the Abel map at two points tends to zero with the
points.  There an odd theta function is a multiple of the integral of a form without zeros.

## Main result

* `TopologicalRecursion.tendsto_theta_div`: the quotient and the logarithmic derivatives.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations
open RiemannSurface (thetaWithCharacteristic)
open Checks.RiemannTheta (differentiable_thetaWithCharacteristic)
open scoped Topology Manifold Real ComplexConjugate

namespace TopologicalRecursion

/-- The quotient of two functions at a common zero. -/
theorem tendsto_div_of_hasDerivAt {f ψ : ℂ → ℂ} {z₀ f' ψ' : ℂ} (hf : HasDerivAt f f' z₀)
    (hψ : HasDerivAt ψ ψ' z₀) (hf0 : f z₀ = 0) (hψ0 : ψ z₀ = 0) (hψ' : ψ' ≠ 0) :
    Tendsto (fun z => f z / ψ z) (𝓝[≠] z₀) (𝓝 (f' / ψ')) := by
  refine ((hasDerivAt_iff_tendsto_slope.1 hf).div (hasDerivAt_iff_tendsto_slope.1 hψ) hψ').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [slope, hf0, hψ0, vsub_eq_sub, sub_zero, smul_eq_mul, Pi.div_apply]
  exact mul_div_mul_left _ _ (inv_ne_zero (sub_ne_zero.2 hz))

/-- The polar part of a quotient with a simple pole of residue one. -/
theorem exists_tendsto_div_sub_inv {N f : ℂ → ℂ} {z₀ : ℂ} (hN : DifferentiableAt ℂ N z₀)
    (hf : AnalyticAt ℂ f z₀) (h0 : f z₀ = 0) (h1 : N z₀ ≠ 0) (hNf : deriv f z₀ = N z₀) :
    ∃ c, Tendsto (fun z => N z / f z - (z - z₀)⁻¹) (𝓝[≠] z₀) (𝓝 c) := by
  obtain ⟨p, hp⟩ := hf
  have h2 := hp.has_fpower_series_dslope_fslope.analyticAt.differentiableAt
  have h3 := hN.div h2 (by rwa [dslope_same, hNf])
  refine ⟨_, (hasDerivAt_iff_tendsto_slope.1 h3.hasDerivAt).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h4 : z - z₀ ≠ 0 := sub_ne_zero.2 hz
  simp only [slope, vsub_eq_sub, smul_eq_mul, Pi.div_apply, dslope_same, dslope_of_ne f hz, h0, hNf,
    div_self h1, sub_zero]
  field_simp

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {μ ν : Fin g → ℂ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {a : X → Fin g → ℂ} {γ : ℝ → X} {θ : X → ℂ}

/-- The differences of the values of a lift. -/
theorem abelLift_sub (hη : ∀ k, IsHolomorphicForm (η k)) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (s t : ℝ) :
    abelLift η a γ t - abelLift η a γ s = fun k => ∫ r in s..t, formAlong (η k) γ r := by
  have hi : ∀ k t, IntervalIntegrable (formAlong (η k) γ) MeasureTheory.volume 0 t := fun k t =>
    (continuous_iff_continuousAt.2 fun t =>
      continuousAt_formAlong hγ (hη k (γ t))).intervalIntegrable _ _
  rw [abelLift, abelLift, add_sub_add_left_eq_sub]
  exact funext fun k => intervalIntegral.integral_interval_sub_left (hi k t) (hi k s)

variable [CompactSpace X] [ConnectedSpace X]

/-- **Next to the diagonal** an odd theta function is a multiple of a primitive of the form `θ`, and
the poles of the logarithmic derivatives cancel. -/
theorem tendsto_theta_div (h : IsPeriodData A B η τ) (h0 : thetaWithCharacteristic τ μ ν 0 = 0)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hc : ContinuousOn (formAlong θ γ) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hθ : AnalyticAt ℂ (chartCoeff θ (γ s)) (extChartAt 𝓘(ℂ) (γ s) (γ s))) (hθ0 : θ (γ s) ≠ 0)
    (hsT : fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ s)) ≠ 0) :
    Tendsto (fun t => thetaWithCharacteristic τ μ ν (abelLift η a γ t - abelLift η a γ s) /
      ∫ r in s..t, formAlong θ γ r) (𝓝[Icc 0 1 \ {s}] s)
        (𝓝 (fderiv ℂ (thetaWithCharacteristic τ μ ν) 0 (fun k => η k (γ s)) / θ (γ s))) ∧
    ∃ c, Tendsto (fun t => fderiv ℂ (thetaWithCharacteristic τ μ ν)
        (abelLift η a γ t - abelLift η a γ s) (fun k => η k (γ s)) /
          thetaWithCharacteristic τ μ ν (abelLift η a γ t - abelLift η a γ s) -
            θ (γ s) / ∫ r in s..t, formAlong θ γ r) (𝓝[Icc 0 1 \ {s}] s) (𝓝 c) := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  set T := thetaWithCharacteristic τ μ ν
  have hT : Differentiable ℂ T := differentiable_thetaWithCharacteristic hτ' μ ν
  set e := chartMem (γ s)
  set z₀ := e.1 (γ s)
  set c := fun k => η k (γ s)
  obtain ⟨V, hV, hV', hVI⟩ := exists_primitive hγ ordConnected_Icc hc hθ
  choose U hU hU' hUI using fun k => exists_primitive hγ ordConnected_univ (η := η k)
    (continuousOn_formAlong hγ fun t _ => h.holomorphic k (γ t)) (h.holomorphic k (γ s))
  have hUd : ∀ᶠ z in 𝓝 z₀, ∀ k, HasDerivAt (fun z => U k z) (deriv (U k) z) z :=
    eventually_all.2 fun k => (hU k).eventually_analyticAt.mono fun z hz =>
      hz.differentiableAt.hasDerivAt
  set f : ℂ → ℂ := fun z => T ((fun k => U k z) - fun k => U k z₀)
  set N : ℂ → ℂ := fun z => fderiv ℂ T ((fun k => U k z) - fun k => U k z₀) c
  set ψ : ℂ → ℂ := fun z => V z - V z₀
  have hf : AnalyticAt ℂ f z₀ := analyticAt_comp_of_eventually (H := fun z k => U k z) hT hUd _
  have hN : AnalyticAt ℂ N z₀ := analyticAt_comp_of_eventually (H := fun z k => U k z)
    (differentiable_fderiv_theta hτ' μ ν c) hUd _
  have hψ : AnalyticAt ℂ ψ z₀ := hV.sub analyticAt_const
  have hf0 : f z₀ = 0 := (congrArg T (sub_self _)).trans h0
  have hψ0 : ψ z₀ = 0 := sub_self _
  have hN0 : N z₀ = fderiv ℂ T 0 c := congrArg (fun w => fderiv ℂ T w c) (sub_self _)
  have hfd : HasDerivAt f (fderiv ℂ T 0 c) z₀ := by
    have h1 : HasDerivAt (fun z => (fun k => U k z) - fun k => U k z₀) c z₀ :=
      (hasDerivAt_pi.2 fun k => (hUd.self_of_nhds k).congr_deriv
        ((hU' k).self_of_nhds.trans (formOf_self _ _))).sub_const _
    have h2 : HasFDerivAt T (fderiv ℂ T 0) ((fun k => U k z₀) - fun k => U k z₀) := by
      rw [sub_self]
      exact (hT 0).hasFDerivAt
    exact h2.comp_hasDerivAt _ h1
  have hψd : HasDerivAt ψ (θ (γ s)) z₀ := (hV.differentiableAt.hasDerivAt.congr_deriv
    (hV'.self_of_nhds.trans (formOf_self _ _))).sub_const _
  have hlim : Tendsto (fun t => e.1 (γ t)) (𝓝[Icc 0 1 \ {s}] s) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(contDiffAt_chart hγ s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_chart hγ s)]
      with t ht ht' h1
    exact ht.2 (hi ht.1 hs (e.1.injOn ht'.1 (mem_chart_source ℂ (γ s)) h1))
  have hst : Tendsto (fun t : ℝ => (t, s)) (𝓝 s) (𝓝 (s, s)) := by
    have h1 : Continuous fun t : ℝ => (t, s) := by fun_prop
    exact h1.tendsto s
  have hev : ∀ᶠ t in 𝓝[Icc 0 1 \ {s}] s, abelLift η a γ t - abelLift η a γ s =
      (fun k => U k (e.1 (γ t))) - (fun k => U k z₀) ∧
        ∫ r in s..t, formAlong θ γ r = ψ (e.1 (γ t)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hst.eventually hVI),
      mem_nhdsWithin_of_mem_nhds (hst.eventually (eventually_all.2 hUI))] with t ht h1 h2
    refine ⟨?_, h1 ht.1 hs⟩
    rw [abelLift_sub h.holomorphic hγ]
    exact funext fun k => h2 k (mem_univ _) (mem_univ _)
  refine ⟨((tendsto_div_of_hasDerivAt hfd hψd hf0 hψ0 hθ0).comp hlim).congr' ?_, ?_⟩
  · filter_upwards [hev] with t ht
    rw [ht.1, ht.2]
    rfl
  · obtain ⟨c₁, hc₁⟩ := exists_tendsto_div_sub_inv hN.differentiableAt hf hf0 (hN0.trans_ne hsT)
      (hfd.deriv.trans hN0.symm)
    obtain ⟨c₂, hc₂⟩ := exists_tendsto_div_sub_inv (N := fun _ => θ (γ s))
      (differentiableAt_const _) hψ hψ0 hθ0 hψd.deriv
    refine ⟨c₁ - c₂, ((hc₁.sub hc₂).comp hlim).congr' ?_⟩
    filter_upwards [hev] with t ht
    rw [ht.1, ht.2]
    exact sub_sub_sub_cancel_right _ _ _

end TopologicalRecursion

end
