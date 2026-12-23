/-
The Taylor coefficients of the Bergman kernel at a point.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Bidifferential
import Canon.Lemmas.TopologicalRecursion.Existence

/-!
# The polar forms at a point

The Taylor coefficients of the Bergman kernel in its second variable, at a point `a`, are one-forms
in its first variable.  They are holomorphic off `a`, where they have a pole without residue.

## Main definition

* `Supplements.RamifiedRoot.polarForm K a k`: the Taylor coefficient of order `k`.

## Main results

* `Supplements.RamifiedRoot.analyticAt_polarForm`: these forms are holomorphic off `a`.
* `Supplements.RamifiedRoot.exists_polarForm_eq`: their pole at `a`.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion StableMappingClass.Moduli
open FurtherTheory.RiemannRelations
open scoped Topology Manifold Nat

namespace Supplements.RamifiedRoot

/-- The derivatives in one variable of a function that is holomorphic in each variable are
holomorphic in the other one. -/
theorem differentiableOn_iteratedDeriv {f : ℂ → ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f z w) U)
    (h2 : ∀ z ∈ U, DifferentiableOn ℂ (f z) V) (k : ℕ) {w : ℂ} (hw : w ∈ V) :
    DifferentiableOn ℂ (fun z => iteratedDeriv k (f z) w) U := by
  induction k generalizing f with
  | zero => simpa using h1 w hw
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (f := fun z => deriv (f z)) (fun w hw => SeveralVariables.differentiableOn_deriv
      (f := fun w z => f z w) hV hU h2 h1 hw) fun z hz => (h2 z hz).deriv hV

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The Taylor coefficient of order `k` of the form `K` in two points, in the second point at `a`,
as a form in the first one. -/
def polarForm (K : X → X → ℂ) (a : X) (k : ℕ) (p : X) : ℂ :=
  taylorCoeff (extChartAt 𝓘(ℂ) a a) k (chartCoeff (K p) a)

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}
  {hAB : IsMarking A B} {K : X → X → ℂ}

/-- Near each point the kernel differs from its double pole by a function that is holomorphic in
each variable. -/
theorem exists_differentiableOn_kernelCoeff (hK : IsNormalised hAB K) {e : atlas ℂ X} {z₀ : ℂ}
    (hz₀ : z₀ ∈ e.1.target) : ∃ ρ > 0, ∃ E : ℂ → ℂ → ℂ, ball z₀ ρ ⊆ e.1.target ∧
      (∀ w ∈ ball z₀ ρ, DifferentiableOn ℂ (fun z => E z w) (ball z₀ ρ)) ∧
      (∀ z ∈ ball z₀ ρ, DifferentiableOn ℂ (E z) (ball z₀ ρ)) ∧
      ∀ z ∈ ball z₀ ρ, ∀ w ∈ ball z₀ ρ, z ≠ w →
        kernelCoeff K e e z w = 1 / (z - w) ^ 2 + E z w := by
  obtain ⟨ρ₁, hρ₁, E, hE, h1⟩ := exists_continuousOn_kernelCoeff hK hz₀
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.isOpen_iff.1 e.1.open_target z₀ hz₀
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hb : ball z₀ (min ρ₁ ρ₂) ⊆ ball z₀ ρ₁ := ball_subset_ball (min_le_left _ _)
  have ht : ball z₀ (min ρ₁ ρ₂) ⊆ e.1.target := (ball_subset_ball (min_le_right _ _)).trans h2
  have hc : ∀ z ∈ ball z₀ (min ρ₁ ρ₂), ∀ w ∈ ball z₀ (min ρ₁ ρ₂),
      ContinuousAt (Function.uncurry E) (z, w) := fun z hz w hw =>
    hE.continuousAt (prod_mem_nhds (isOpen_ball.mem_nhds (hb hz)) (isOpen_ball.mem_nhds (hb hw)))
  have hd : ∀ z ∈ ball z₀ (min ρ₁ ρ₂), ∀ w ∈ ball z₀ (min ρ₁ ρ₂), z ≠ w →
      DifferentiableAt ℂ (fun z => kernelCoeff K e e z w) z := fun z hz w hw hzw =>
    differentiableAt_kernelCoeff hK (ht hz) (ht hw) fun h => hzw (e.1.symm.injOn (ht hz) (ht hw) h)
  refine ⟨_, hρ, E, ht, fun w hw => ?_, fun z hz => ?_, fun z hz w hw => h1 z (hb hz) w (hb hw)⟩
  · refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds hw)).1 ⟨fun z hz => ?_, ContinuousAt.comp (g := Function.uncurry E)
        (f := fun z => (z, w)) (hc w hw w hw) (by fun_prop)⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    have h3 : DifferentiableAt ℂ (fun z => kernelCoeff K e e z w - 1 / (z - w) ^ 2) z :=
      (hd z hz.1 w hw hz.2).fun_sub ((differentiableAt_const _).fun_div (by fun_prop)
        (pow_ne_zero 2 (sub_ne_zero.2 hz.2)))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz.1, isOpen_ne.mem_nhds hz.2] with y hy hyw
    rw [h1 y (hb hy) w (hb hw) hyw, add_sub_cancel_left]
  · refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds hz)).1 ⟨fun w hw => ?_, ContinuousAt.comp (g := Function.uncurry E)
        (f := fun w => (z, w)) (hc z hz z hz) (by fun_prop)⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    have h3 : DifferentiableAt ℂ (fun w => kernelCoeff K e e w z - 1 / (z - w) ^ 2) w :=
      (hd w hw.1 z hz hw.2).fun_sub ((differentiableAt_const _).fun_div (by fun_prop)
        (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hw.2))))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw.1, isOpen_ne.mem_nhds hw.2] with y hy hyw
    rw [kernelCoeff_comm hK.symm, h1 z (hb hz) y (hb hy) (Ne.symm hyw), add_sub_cancel_left]

/-- The coefficient of a polar form in a chart. -/
theorem chartCoeff_polarForm (hK : IsNormalised hAB K) {a b : X} {z : ℂ}
    (hz : z ∈ (chartAt ℂ b).target) (h : (chartAt ℂ b).symm z ≠ a) (k : ℕ) :
    chartCoeff (polarForm K a k) b z =
      taylorCoeff (extChartAt 𝓘(ℂ) a a) k (kernelCoeff K (chartMem b) (chartMem a) z) := by
  have h1 : kernelCoeff K (chartMem b) (chartMem a) z =ᶠ[𝓝 (extChartAt 𝓘(ℂ) a a)] fun w =>
      deriv (extChartAt 𝓘(ℂ) ((chartAt ℂ b).symm z) ∘ (extChartAt 𝓘(ℂ) b).symm) z *
        chartCoeff (K ((chartAt ℂ b).symm z)) a w := by
    filter_upwards [(chartAt ℂ a).open_target.mem_nhds (mem_chart_target ℂ a)] with w hw
    rw [kernelCoeff, formOf_apply _ (chartMem b) hz, formOf_eq_chartCoeff _ hw, mul_comm]
    rfl
  rw [taylorCoeff_congr h1, taylorCoeff_const_mul (hK.analyticAt a _ h.symm), mul_comm]
  rfl

/-- The polar forms at `a` are holomorphic off `a`. -/
theorem analyticAt_polarForm (hK : IsNormalised hAB K) {a b : X} (hab : b ≠ a) (k : ℕ) :
    AnalyticAt ℂ (chartCoeff (polarForm K a k) b) (extChartAt 𝓘(ℂ) b b) := by
  obtain ⟨U, V, hU, hV, hbU, haV, hUV⟩ := t2_separation hab
  have hU' := (chartAt ℂ b).isOpen_inter_preimage_symm hU
  have hV' := (chartAt ℂ a).isOpen_inter_preimage_symm hV
  have hb : chartAt ℂ b b ∈ (chartAt ℂ b).target ∩ (chartAt ℂ b).symm ⁻¹' U :=
    ⟨mem_chart_target ℂ b, by rwa [mem_preimage, (chartAt ℂ b).left_inv (mem_chart_source ℂ b)]⟩
  have ha : chartAt ℂ a a ∈ (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' V :=
    ⟨mem_chart_target ℂ a, by rwa [mem_preimage, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]⟩
  have h1 := differentiableOn_iteratedDeriv (f := kernelCoeff K (chartMem b) (chartMem a)) hU' hV'
    (fun w hw z hz => (differentiableAt_kernelCoeff hK hz.1 hw.1
      (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt) (fun z hz w hw => by
        rw [funext fun w => kernelCoeff_comm hK.symm (chartMem b) (chartMem a) z w]
        exact (differentiableAt_kernelCoeff hK hw.1 hz.1
          (hUV.ne_of_mem hz.2 hw.2).symm).differentiableWithinAt) k ha
  refine ((h1.analyticAt (hU'.mem_nhds hb)).fun_div analyticAt_const
    (Nat.cast_ne_zero.2 k.factorial_ne_zero)).congr ?_
  filter_upwards [hU'.mem_nhds hb] with z hz
  exact (chartCoeff_polarForm hK hz.1 (hUV.ne_of_mem hz.2 haV) k).symm

/-- The Taylor coefficients of a derivative. -/
theorem taylorCoeff_deriv (f : ℂ → ℂ) (a : ℂ) (k : ℕ) :
    taylorCoeff a k (deriv f) = (k + 1) * taylorCoeff a (k + 1) f := by
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  field_simp

/-- **The pole of a polar form**, which has no residue. -/
theorem exists_polarForm_eq (hK : IsNormalised hAB K) (a : X) (k : ℕ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) a a) ∧ ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a),
      chartCoeff (polarForm K a k) a z =
        (k + 1) / (z - extChartAt 𝓘(ℂ) a a) ^ (k + 2) + h z := by
  obtain ⟨ρ, hρ, E, ht, h1, h2, h3⟩ := exists_differentiableOn_kernelCoeff hK (e := chartMem a)
    (mem_chart_target ℂ a)
  set c := chartAt ℂ a a
  have hc : c ∈ ball c ρ := mem_ball_self hρ
  refine ⟨fun z => taylorCoeff c k (E z), ((differentiableOn_iteratedDeriv isOpen_ball isOpen_ball
    h1 h2 k hc).analyticAt (isOpen_ball.mem_nhds hc)).fun_div analyticAt_const
      (Nat.cast_ne_zero.2 k.factorial_ne_zero), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hρ)]
    with z (hzc : z ≠ c) hz
  have h4 : kernelCoeff K (chartMem a) (chartMem a) z =ᶠ[𝓝 c] deriv (pointTest z) + E z := by
    filter_upwards [ball_mem_nhds c hρ, isOpen_ne.mem_nhds hzc.symm] with w hw hwz
    rw [h3 z hz w hw (Ne.symm hwz), Pi.add_apply, deriv_pointTest, one_div]
  rw [chartCoeff_polarForm hK (ht hz) (fun h => hzc ?_) k]
  · refine (taylorCoeff_congr h4 k).trans ?_
    have h5 : AnalyticAt ℂ (deriv (pointTest z)) c := (analyticAt_pointTest hzc).deriv
    have h6 : AnalyticAt ℂ (E z) c := (h2 z hz).analyticAt (isOpen_ball.mem_nhds hc)
    rw [taylorCoeff, iteratedDeriv_add h5.contDiffAt h6.contDiffAt, add_div]
    refine congrArg (· + _) ((taylorCoeff_deriv _ c k).trans ?_)
    rw [taylorCoeff_pointTest hzc, div_eq_mul_inv]
    rfl
  · rw [← (chartAt ℂ a).right_inv (ht hz), h]

end Supplements.RamifiedRoot
