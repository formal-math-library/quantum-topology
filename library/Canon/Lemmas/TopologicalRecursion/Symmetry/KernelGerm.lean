/-
The Bergman kernel near two points, as a function of two variables.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.PolarForm
import Canon.Lemmas.TopologicalRecursion.DeckInvolution

/-!
# The Bergman kernel near two points

The Bergman kernel near two points is its double pole, if the points agree, plus a function that is
holomorphic in each variable.  The Taylor coefficients of such a function do not depend on the order
of the variables.

## Main results

* `TopologicalRecursion.Symmetry.taylorCoeff_comm`: Taylor coefficients in two variables.
* `TopologicalRecursion.Symmetry.exists_kernelCoeff_eq`: the Bergman kernel in two charts.
* `TopologicalRecursion.Symmetry.exists_differentiableOn_doublePole`: the double pole in another
  coordinate.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open Filter Set Metric Supplements Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold

section TwoVariables

variable {f : ℂ → ℂ → ℂ} {U V : Set ℂ} {a b : ℂ}

/-- The Taylor coefficients in one variable of a function that is holomorphic in each variable are
holomorphic in the other one. -/
theorem analyticAt_taylorCoeff (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f z w) U)
    (h2 : ∀ z ∈ U, DifferentiableOn ℂ (f z) V) (ha : a ∈ U) (hb : b ∈ V) (k : ℕ) :
    AnalyticAt ℂ (fun z => taylorCoeff b k (f z)) a :=
  ((differentiableOn_iteratedDeriv hU hV h1 h2 k hb).analyticAt (hU.mem_nhds ha)).fun_div
    analyticAt_const (Nat.cast_ne_zero.2 k.factorial_ne_zero)

/-- **The Taylor coefficients in two variables** do not depend on their order. -/
theorem taylorCoeff_comm (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => f z w) U)
    (h2 : ∀ z ∈ U, DifferentiableOn ℂ (f z) V) (ha : a ∈ U) (hb : b ∈ V) (k l : ℕ) :
    taylorCoeff a k (fun z => taylorCoeff b l (f z)) =
      taylorCoeff b l fun w => taylorCoeff a k fun z => f z w := by
  induction l generalizing f with
  | zero => simp only [taylorCoeff_zero]
  | succ l ih =>
    have h3 : ∀ w ∈ V, DifferentiableOn ℂ (fun z => dslope (f z) b w) U := fun w hw => by
      rcases eq_or_ne w b with rfl | hne
      · simpa only [dslope_same] using
          SeveralVariables.differentiableOn_deriv (f := fun w z => f z w) hV hU h2 h1 hw
      · simp only [dslope_of_ne _ hne, slope_def_field]
        exact ((h1 w hw).fun_sub (h1 b hb)).div_const _
    have h4 : ∀ z ∈ U, DifferentiableOn ℂ (dslope (f z) b) V := fun z hz =>
      (Complex.differentiableOn_dslope (hV.mem_nhds hb)).2 (h2 z hz)
    have h5 : AnalyticAt ℂ (fun w => taylorCoeff a k fun z => f z w) b :=
      analyticAt_taylorCoeff (f := fun w z => f z w) hV hU h2 h1 hb ha k
    have h6 : AnalyticAt ℂ (fun w => taylorCoeff a k fun z => dslope (f z) b w) b :=
      analyticAt_taylorCoeff (f := fun w z => dslope (f z) b w) hV hU h4 h3 hb ha k
    rw [← taylorCoeff_dslope h5, taylorCoeff_congr (f := fun z => taylorCoeff b l (dslope (f z) b)),
      ih h3 h4]
    · refine taylorCoeff_congr ((h6.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
        (analyticAt_dslope_self h5).continuousAt).1 ?_) l
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hb)]
        with w (hw : w ≠ b) hwV
      have h7 : ∀ w ∈ V, ContDiffAt ℂ k (fun z => f z w) a := fun w hw =>
        ((h1 w hw).analyticAt (hU.mem_nhds ha)).contDiffAt
      simp only [dslope_of_ne _ hw, slope_def_field, taylorCoeff]
      rw [← sub_div, ← iteratedDeriv_fun_sub (h7 w hwV) (h7 b hb)]
      simp only [div_eq_mul_inv, mul_comm _ (w - b)⁻¹]
      rw [iteratedDeriv_const_mul _ (ContDiffAt.sub (h7 w hwV) (h7 b hb)), mul_assoc]
    · filter_upwards [hU.mem_nhds ha] with z hz
      exact (taylorCoeff_dslope ((h2 z hz).analyticAt (hV.mem_nhds hb)) l).symm

end TwoVariables

section Coordinates

variable {f : ℂ → ℂ} {U s : Set ℂ} {a : ℂ}

/-- The double pole of a coordinate differs from that of another one by a function that is
holomorphic in each variable. -/
theorem exists_differentiableOn_doublePole (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : InjOn f U) (h0 : ∀ z ∈ U, deriv f z ≠ 0) :
    ∃ E : ℂ → ℂ → ℂ, (∀ w ∈ U, DifferentiableOn ℂ (fun z => E z w) U) ∧
      (∀ z ∈ U, DifferentiableOn ℂ (E z) U) ∧ ∀ z ∈ U, ∀ w ∈ U, z ≠ w →
        deriv f z * deriv f w / (f z - f w) ^ 2 = 1 / (z - w) ^ 2 + E z w := by
  choose! G hG h1 using fun w (hw : w ∈ U) =>
    exists_differentiableOn_sub_sq hU hf hinj hw (h0 w hw)
  refine ⟨fun z w => G w z, hG, fun z hz => (hG z hz).congr fun w hw => ?_,
    fun z hz w hw hzw => by simp only [h1 w hw z hz hzw, add_sub_cancel]⟩
  rcases eq_or_ne z w with rfl | hzw
  · rfl
  · simp only [h1 w hw z hz hzw, h1 z hz w hw hzw.symm]
    rw [← neg_sub (f w), ← neg_sub w, neg_sq, neg_sq, mul_comm]

/-- An analytic function with non-zero derivative is a coordinate on a disc. -/
theorem exists_ball_injOn (hf : AnalyticAt ℂ f a) (h0 : deriv f a ≠ 0) (hs : s ∈ 𝓝 (f a)) :
    ∃ ρ > 0, DifferentiableOn ℂ f (ball a ρ) ∧ InjOn f (ball a ρ) ∧
      (∀ z ∈ ball a ρ, deriv f z ≠ 0) ∧ MapsTo f (ball a ρ) s := by
  obtain ⟨φ, -, -, -, h1, -⟩ := exists_localInverse hf h0
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and
    (h1.and ((hf.deriv.continuousAt.eventually_ne h0).and (hf.continuousAt.eventually hs))))
  exact ⟨ρ, hρ, fun z hz => (h2 z hz).1.differentiableAt.differentiableWithinAt, fun z hz w hw h =>
    by rw [← (h2 z hz).2.1, h, (h2 w hw).2.1], fun z hz => (h2 z hz).2.2.1,
      fun z hz => (h2 z hz).2.2.2⟩

end Coordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {hAB : IsMarking A B} {K : X → X → ℂ}

open Classical in
/-- **The Bergman kernel near two points** differs from its double pole by a function that is
holomorphic in each variable. -/
theorem exists_kernelCoeff_eq (hK : IsNormalised hAB K) (b a : X) : ∃ U V : Set ℂ,
    IsOpen U ∧ IsOpen V ∧ chartAt ℂ b b ∈ U ∧ chartAt ℂ a a ∈ V ∧ ∃ E : ℂ → ℂ → ℂ,
      (∀ w ∈ V, DifferentiableOn ℂ (fun z => E z w) U) ∧
      (∀ z ∈ U, DifferentiableOn ℂ (E z) V) ∧ ∀ z ∈ U, ∀ w ∈ V, (b = a → z ≠ w) →
        kernelCoeff K (chartMem b) (chartMem a) z w =
          (if b = a then 1 / (z - w) ^ 2 else 0) + E z w := by
  rcases eq_or_ne b a with rfl | hba
  · obtain ⟨ρ, hρ, E, -, h1, h2, h3⟩ := exists_differentiableOn_kernelCoeff hK (e := chartMem b)
      (mem_chart_target ℂ b)
    exact ⟨ball _ ρ, ball _ ρ, isOpen_ball, isOpen_ball, mem_ball_self hρ, mem_ball_self hρ, E, h1,
      h2, fun z hz w hw h => by rw [h3 z hz w hw (h rfl), if_pos rfl]⟩
  · obtain ⟨U, V, hU, hV, hbU, haV, hUV⟩ := t2_separation hba
    refine ⟨_, _, (chartAt ℂ b).isOpen_inter_preimage_symm hU,
      (chartAt ℂ a).isOpen_inter_preimage_symm hV, ⟨mem_chart_target ℂ b, ?_⟩,
      ⟨mem_chart_target ℂ a, ?_⟩, kernelCoeff K (chartMem b) (chartMem a), fun w hw z hz =>
        (differentiableAt_kernelCoeff hK hz.1 hw.1
          (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt, fun z hz w hw => ?_,
      fun z _ w _ _ => by rw [if_neg hba, zero_add]⟩
    · rwa [mem_preimage, (chartAt ℂ b).left_inv (mem_chart_source ℂ b)]
    · rwa [mem_preimage, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]
    · rw [funext fun w => kernelCoeff_comm hK.symm (chartMem b) (chartMem a) z w]
      exact (differentiableAt_kernelCoeff hK hw.1 hz.1
        (hUV.ne_of_mem hz.2 hw.2).symm).differentiableWithinAt

end TopologicalRecursion.Symmetry
