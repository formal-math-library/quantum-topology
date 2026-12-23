/-
Integrals of one-forms from a branchpoint, with their constants.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.TopologicalRecursion.LinearLoopEquation
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.LocalPath

/-!
# Integrals from a branchpoint

The forms of the topological recursion have poles at the branchpoints, so that their integrals from
a branchpoint `o` are the values of primitives, each with a constant.  Borot and Eynard take the
primitives with the constant zero: near `o` the sum of the values at two conjugate points tends to
zero.  On their curves these primitives change their sign when the sheets are exchanged.

## Main definition

* `TopologicalRecursion.HasBranchIntegral`: the value of this primitive.

## Main results

* `TopologicalRecursion.HasBranchIntegral.unique`: there is one value at most.
* `TopologicalRecursion.exists_hasBranchIntegral`: there is one if there is such a primitive.
* `TopologicalRecursion.hasBranchIntegral_sum`: linear combinations.
-/

noncomputable section

open Filter Set Metric MeasureTheory Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

/-- A function without derivative around a point is constant there. -/
theorem exists_eventually_eq_of_hasDerivAt_zero {D : ℂ → ℂ} {e : ℂ}
    (h : ∀ᶠ w in 𝓝[≠] e, HasDerivAt D 0 w) : ∃ k, ∀ᶠ w in 𝓝[≠] e, D w = k := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h)
  have h2 : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  have h3 : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hr).ne'
  refine ⟨D (e + (r / 2 : ℝ)), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds e hr), self_mem_nhdsWithin]
    with w hw (hw0 : w ≠ e)
  obtain ⟨c, hc, hc0, hc1, h4⟩ := exists_contDiff_ball h2 h3
    (mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hw)) (sub_ne_zero.2 hw0)
  have h5 (t : ℝ) : HasDerivAt (fun t => D (e + c t)) 0 t := by
    have h6 := h1 (e + c t) (by simpa using (h4 t).1) (by simpa using (h4 t).2)
    refine (h6.scomp t ((hc.differentiable (by simp)).differentiableAt.hasDerivAt.const_add
      e)).congr_deriv (smul_zero _)
  have h6 := is_const_of_deriv_eq_zero (fun t => (h5 t).differentiableAt) (fun t => (h5 t).deriv) 1
    0
  simpa [hc0, hc1] using h6

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X}
  (S : EynardOrantin.SpectralCurve x ℓ A B d) {φ ψ : X → ℂ} {γ : ℝ → X} {c c' : ℂ}

/-- The number `c` is the integral of the one-form `φ` over the path `γ` from the branchpoint
`o = γ 0` as the value of its primitive `Q` with the constant zero: near `o` the sum of the values
of `Q` at two conjugate points, which the exchange of the sheets takes to each other, tends to
zero. -/
def HasBranchIntegral (φ : X → ℂ) (γ : ℝ → X) (c : ℂ) : Prop :=
  γ 0 ∈ S.ramification ∧ (∀ s ∈ Ioc (0 : ℝ) 1, IntervalIntegrable (formAlong φ γ) volume s 1) ∧
    ∃ Q : ℂ → ℂ,
      (∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0)), HasDerivAt Q (chartCoeff φ (γ 0) w) w) ∧
      Tendsto (fun w => Q w + Q (S.conj (γ 0) w)) (𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0))) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] 0, Q (chartAt ℂ (γ 0) (γ s)) + ∫ t in s..1, formAlong φ γ t = c

variable {S}

/-- There is one such value at most. -/
theorem HasBranchIntegral.unique (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hc : HasBranchIntegral S φ γ c)
    (hc' : HasBranchIntegral S φ γ c') : c = c' := by
  obtain ⟨h0, -, Q, hQ, hQ0, hQc⟩ := hc
  obtain ⟨-, -, R, hR, hR0, hRc⟩ := hc'
  obtain ⟨k, hk⟩ := exists_eventually_eq_of_hasDerivAt_zero (D := fun w => Q w - R w) (by
    filter_upwards [hQ, hR] with w e1 e2
    simpa using e1.fun_sub e2)
  have h2 : Tendsto (fun _ : ℂ => k + k) (𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0))) (𝓝 (0 - 0)) := by
    refine (hQ0.sub hR0).congr' ?_
    filter_upwards [hk, (S.isDeckInvolution_conj _ h0).tendsto_nhdsNE.eventually hk] with w e1 e2
    linear_combination e1 + e2
  have h3 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  obtain ⟨s, e1, e2, e3⟩ := (((tendsto_chart_nhdsNE hγ h3).eventually hk).and (hQc.and hRc)).exists
  rw [add_self_eq_zero.1 ((tendsto_nhds_unique tendsto_const_nhds h2).trans (sub_zero 0))] at e1
  rw [← e2, ← e3]
  linear_combination e1

/-- If the one-form has such a primitive near the branchpoint, then it has an integral. -/
theorem exists_hasBranchIntegral (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hφ : ContinuousOn (formAlong φ γ) (Ioc 0 1)) {Q : ℂ → ℂ}
    (hQ : ∀ᶠ w in 𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0)), HasDerivAt Q (chartCoeff φ (γ 0) w) w)
    (hQ0 : Tendsto (fun w => Q w + Q (S.conj (γ 0) w)) (𝓝[≠] (extChartAt 𝓘(ℂ) (γ 0) (γ 0)))
      (𝓝 0)) : ∃ c, HasBranchIntegral S φ γ c ∧
        ∀ᶠ s in 𝓝[>] 0, Q (chartAt ℂ (γ 0) (γ s)) + ∫ t in s..1, formAlong φ γ t = c := by
  have h2 : ∀ᶠ s in 𝓝[>] 0, γ s ≠ γ 0 := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h
    exact h1 s hs (h ▸ h0)
  have h3 : ∀ᶠ s in 𝓝[>] 0, HasDerivAt (fun s => Q (chartAt ℂ (γ 0) (γ s))) (formAlong φ γ s)
      s := by
    filter_upwards [(tendsto_chart_nhdsNE hγ h2).eventually hQ,
      mem_nhdsWithin_of_mem_nhds (eventually_chart hγ 0)] with s e1 e2
    exact hasDerivAt_comp_chart hγ e2.1 e1
  obtain ⟨s₀, hs₀ : 0 < s₀, h4⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (h3.and (Ioc_mem_nhdsGT zero_lt_one))
  have h5 : s₀ ∈ Ioc (0 : ℝ) 1 := (h4 ⟨hs₀, le_rfl⟩).2
  have hI : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      IntervalIntegrable (formAlong φ γ) volume s t := fun s hs t ht =>
    (hφ.mono (ordConnected_Ioc.uIcc_subset hs ht)).intervalIntegrable
  have h6 : ∀ᶠ s in 𝓝[>] 0, Q (chartAt ℂ (γ 0) (γ s)) + ∫ t in s..1, formAlong φ γ t =
      Q (chartAt ℂ (γ 0) (γ s₀)) + ∫ t in s₀..1, formAlong φ γ t := by
    filter_upwards [Ioc_mem_nhdsGT hs₀] with s hs
    have h7 : s ∈ Ioc (0 : ℝ) 1 := (h4 hs).2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI s h7 s₀ h5)
      (hI s₀ h5 1 (right_mem_Ioc.2 zero_lt_one)), intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => Q (chartAt ℂ (γ 0) (γ s))) (fun t ht => ?_) (hI s h7 s₀ h5)]
    · ring
    · rw [uIcc_of_le hs.2] at ht
      exact (h4 ⟨hs.1.trans_le ht.1, ht.2⟩).1
  exact ⟨_, ⟨h0, fun s hs => hI s hs 1 (right_mem_Ioc.2 zero_lt_one), Q, hQ, hQ0, h6⟩, h6⟩

/-- The values at the branchpoints do not matter. -/
theorem HasBranchIntegral.congr (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hc : HasBranchIntegral S φ γ c) (h : ∀ p ∉ S.ramification, φ p = ψ p) :
    HasBranchIntegral S ψ γ c := by
  obtain ⟨h0, hI, Q, hQ, hQ0, hQc⟩ := hc
  have h2 : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ uIoc s 1, formAlong φ γ t = formAlong ψ γ t := by
    intro s hs t ht
    rw [uIoc_of_le hs.2] at ht
    rw [formAlong, formAlong, h _ (h1 t ⟨hs.1.trans ht.1, ht.2⟩)]
  refine ⟨h0, fun s hs => (hI s hs).congr fun t ht => h2 s hs t ht, Q, ?_, hQ0, ?_⟩
  · filter_upwards [hQ, eventually_symm_notMem S.ramification (γ 0)] with w e1 e2
    rwa [chartCoeff, ← h _ e2]
  · filter_upwards [hQc, Ioc_mem_nhdsGT zero_lt_one] with s e1 hs
    rw [← e1, intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => h2 s hs t ht)]

/-- The integral of a linear combination. -/
theorem hasBranchIntegral_sum {ι : Type*} [Fintype ι] {φ : ι → X → ℂ} {c : ι → ℂ} (k : ι → ℂ)
    (h0 : γ 0 ∈ S.ramification) (hc : ∀ i, HasBranchIntegral S (φ i) γ (c i)) :
    HasBranchIntegral S (fun p => ∑ i, k i * φ i p) γ (∑ i, k i * c i) := by
  choose _ hI Q hQ hQ0 hQc using hc
  have h1 : formAlong (fun p => ∑ i, k i * φ i p) γ = fun t => ∑ i, k i * formAlong (φ i) γ t := by
    funext t
    simp only [formAlong, Finset.sum_mul, mul_assoc]
  have h2 (s) (hs : s ∈ Ioc (0 : ℝ) 1) (i : ι) :
      IntervalIntegrable (fun t => k i * formAlong (φ i) γ t) volume s 1 := (hI i s hs).const_mul _
  refine ⟨h0, fun s hs => ?_, fun w => ∑ i, k i * Q i w, ?_, ?_, ?_⟩
  · rw [h1]
    exact (IntervalIntegrable.sum Finset.univ fun i _ => h2 s hs i).congr fun t _ => by simp
  · filter_upwards [eventually_all.2 hQ] with w e1
    refine (HasDerivAt.fun_sum fun i _ => (e1 i).const_mul (k i)).congr_deriv ?_
    simp only [chartCoeff, Finset.sum_mul, mul_assoc]
  · have h3 := tendsto_finsetSum Finset.univ fun i _ => (hQ0 i).const_mul (k i)
    simp only [mul_zero, Finset.sum_const_zero] at h3
    refine h3.congr fun w => ?_
    simp only [mul_add, Finset.sum_add_distrib]
  · filter_upwards [eventually_all.2 hQc, Ioc_mem_nhdsGT zero_lt_one] with s e1 hs
    rw [h1, intervalIntegral.integral_finsetSum fun i _ => h2 s hs i, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, ← mul_add, e1 i]

end TopologicalRecursion

end
