/-
The forms of the topological recursion are sums of products of one-forms.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Expansion
import Canon.Lemmas.Supplements.RamifiedRoot.PolarForm
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder

/-!
# The structure of the forms of the recursion

Every form `ω^h_n` with `2h - 2 + n > 0` is a finite sum of products of one-forms, one in each
point: the Taylor coefficients of the Bergman kernel at the ramification points.

## Main definition

* `Supplements.RamifiedRoot.productSpan Φ μ`: the span of the products of forms of `Φ`.

## Main results

* `Supplements.RamifiedRoot.hasExpansion_bracket`: the terms of the recursion near a ramification
  point.
* `Supplements.RamifiedRoot.exists_form_eq`: the structure of the forms.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion StableMappingClass.Moduli EynardOrantin
open FurtherTheory.RiemannRelations
open scoped Topology Manifold

namespace Supplements.RamifiedRoot

section Products

variable {X κ κ' ι : Type*} {Φ : Set (X → ℂ)} [Fintype κ] [Fintype κ']

/-- The span of the products of one form of `Φ` at each of the points with the indices `μ`. -/
def productSpan (Φ : Set (X → ℂ)) (μ : κ → ι) : Submodule ℂ ((ι → X) → ℂ) :=
  .span ℂ {v | ∃ φ : κ → X → ℂ, (∀ i, φ i ∈ Φ) ∧ v = fun Q => ∏ i, φ i (Q (μ i))}

/-- The products of two such functions. -/
theorem productSpan_mul_le (μ : κ → ι) (ν : κ' → ι) :
    productSpan Φ μ * productSpan Φ ν ≤ productSpan Φ (Sum.elim μ ν) := by
  rw [productSpan, productSpan, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, _, ⟨ψ, hψ, rfl⟩, rfl⟩
  exact ⟨Sum.elim φ ψ, Sum.rec hφ hψ, funext fun Q => by simp [Fintype.prod_sum_type]⟩

/-- The order of the indices does not matter. -/
theorem productSpan_le_of_equiv {μ : κ → ι} {ν : κ' → ι} (e : κ ≃ κ') (h : ∀ i, ν (e i) = μ i) :
    productSpan Φ μ ≤ productSpan Φ ν := by
  refine Submodule.span_mono ?_
  rintro _ ⟨φ, hφ, rfl⟩
  refine ⟨φ ∘ e.symm, fun i => hφ _, funext fun Q => Fintype.prod_equiv e _ _ fun i => ?_⟩
  rw [Function.comp_apply, e.symm_apply_apply, h]

/-- One form of `Φ` at one point. -/
theorem apply_mem_productSpan {φ : X → ℂ} (hφ : φ ∈ Φ) (j : ι) :
    (fun Q : ι → X => φ (Q j)) ∈ productSpan Φ fun _ : Unit => j :=
  Submodule.subset_span ⟨fun _ => φ, fun _ => hφ, funext fun Q => by simp⟩

end Products

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- Near a point `a`, but not at `a`, the points are not in a given finite set. -/
theorem eventually_symm_notMem (R : Finset X) (a : X) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), (extChartAt 𝓘(ℂ) a).symm z ∉ R := by
  have h1 : ((R : Set X) \ {a})ᶜ ∈ 𝓝 ((extChartAt 𝓘(ℂ) a).symm (extChartAt 𝓘(ℂ) a a)) := by
    rw [extChartAt_to_inv]
    exact R.finite_toSet.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm a).eventually h1),
    mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a), self_mem_nhdsWithin]
    with z h2 hz (hne : z ≠ _) hR
  refine h2 ⟨Finset.mem_coe.2 hR, fun h => hne ?_⟩
  rw [← (extChartAt 𝓘(ℂ) a).right_inv hz, mem_singleton_iff.1 h]

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- The kernel at conjugate points is meromorphic. -/
theorem meromorphicAt_chartCoeff₂ {hAB : IsMarking A B} {K : X → X → ℂ} (hK : IsNormalised hAB K)
    {a : X} {σ : ℂ → ℂ} (hσ : AnalyticAt ℂ σ (extChartAt 𝓘(ℂ) a a))
    (h0 : σ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a)
    (h1 : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), σ z ≠ z) :
    MeromorphicAt (fun z => chartCoeff₂ K a z (σ z)) (extChartAt 𝓘(ℂ) a a) := by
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
    have h8 := (SeveralVariables.differentiableOn_uncurry isOpen_ball isOpen_ball h2
      h3).differentiableAt (prod_mem_nhds (isOpen_ball.mem_nhds hz) (isOpen_ball.mem_nhds hz'))
    exact h8.comp (f := fun z => (z, σ z)) z (differentiableAt_id.prodMk hσz.differentiableAt)
  refine MeromorphicAt.congr (f := fun z => 1 / (z - σ z) ^ 2 + E z (σ z)) ?_ ?_
  · exact ((MeromorphicAt.const 1 c).fun_div
      ((analyticAt_id.fun_sub hσ).fun_pow 2).meromorphicAt).fun_add h7.meromorphicAt
  · filter_upwards [mem_nhdsWithin_of_mem_nhds h5, mem_nhdsWithin_of_mem_nhds h6, h1]
      with z hz hz' hne
    rw [← h4 z hz _ hz' hne.symm, kernelCoeff, formOf_eq_chartCoeff _ (ht hz)]
    refine congrArg (fun η => chartCoeff η a z) (funext fun p => ?_)
    exact formOf_eq_chartCoeff _ (ht hz')

variable {x ℓ : X → ℂ} {d : ℕ} (S : SpectralCurve x ℓ A B d)

/-- The polar forms at the ramification points. -/
def polarForms : Set (X → ℂ) :=
  {φ | ∃ a ∈ S.ramification, ∃ k, φ = polarForm S.bergman a k}

variable {S} {a : X} {ι : Type*} {τ : ℂ → ℂ}

/-- The Bergman kernel with one point near a ramification point. -/
theorem hasExpansion_bergman (ha : a ∈ S.ramification)
    (hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ) a a))
    (h0 : τ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a) (j : ι) :
    HasExpansion {Q : ι → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) fun _ : Unit => j) (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartCoeff (S.bergman (Q j)) a (τ z) := fun N => by
  set c := extChartAt 𝓘(ℂ) a a with hc
  refine ⟨N, fun k z => (τ z - c) ^ (k : ℕ), fun k Q => polarForm S.bergman a k (Q j),
    fun k => ((hτ.fun_sub analyticAt_const).fun_pow _).meromorphicAt, fun k =>
      apply_mem_productSpan (Φ := polarForms S) ⟨a, ha, k, rfl⟩ j, fun Q hQ => ?_⟩
  obtain ⟨r, hr, h1⟩ := exists_eq_sum_taylorCoeff
    (S.isNormalised.analyticAt a (Q j) fun h => hQ j (h ▸ ha)) N
  refine ⟨fun z => dslope τ c z ^ N * r (τ z), ((analyticAt_dslope_self hτ).fun_pow N).fun_mul
    ((h0.symm ▸ hr : AnalyticAt ℂ r (τ c)).comp hτ), .of_forall fun z => ?_⟩
  have h2 : τ z - c = (z - c) * dslope τ c z := by
    rw [← smul_eq_mul, sub_smul_dslope, h0]
  show chartCoeff (S.bergman (Q j)) a (τ z) = _ + (z - c) ^ N * (dslope τ c z ^ N * r (τ z))
  rw [h1, ← hc, ← mul_assoc, ← mul_pow, ← h2, Finset.sum_range]
  exact congrArg (· + _) (Finset.sum_congr rfl fun k _ => mul_comm _ _)

/-- Its integral between conjugate points. -/
theorem hasExpansion_chartIntegral (ha : a ∈ S.ramification)
    (hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ) a a))
    (h0 : τ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a) (j : ι) :
    HasExpansion {Q : ι → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) fun _ : Unit => j) (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartIntegral (S.bergman (Q j)) a (τ z) z := fun N => by
  set c := extChartAt 𝓘(ℂ) a a with hc
  refine ⟨N, fun k z => ((z - c) ^ (k + 1 : ℕ) - (τ z - c) ^ (k + 1 : ℕ)) / (k + 1),
    fun k Q => polarForm S.bergman a k (Q j), fun k =>
      (((analyticAt_id.fun_sub analyticAt_const).fun_pow _).fun_sub
        ((hτ.fun_sub analyticAt_const).fun_pow _)).div_const.meromorphicAt, fun k =>
      apply_mem_productSpan (Φ := polarForms S) ⟨a, ha, k, rfl⟩ j, fun Q hQ => ?_⟩
  obtain ⟨G, hG, hd, hv⟩ := exists_valueDiff_eq_sub
    (S.isNormalised.analyticAt a (Q j) fun h => hQ j (h ▸ ha))
  obtain ⟨r, hr, h1⟩ := exists_eq_sum_taylorCoeff hG (N + 1)
  refine ⟨fun z => (z - c) * (r z - dslope τ c z ^ (N + 1) * r (τ z)),
    (analyticAt_id.fun_sub analyticAt_const).fun_mul (hr.fun_sub
      (((analyticAt_dslope_self hτ).fun_pow _).fun_mul
        ((h0.symm ▸ hr : AnalyticAt ℂ r (τ c)).comp hτ))), ?_⟩
  have hlim : Tendsto τ (𝓝 c) (𝓝 c) := by
    have := hτ.continuousAt.tendsto
    rwa [h0] at this
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((tendsto_id.prodMk_nhds hlim).eventually hv)]
    with z hz
  have h2 : τ z - c = (z - c) * dslope τ c z := by
    rw [← smul_eq_mul, sub_smul_dslope, h0]
  have h3 : ∀ k : ℕ, taylorCoeff c (k + 1) G = polarForm S.bergman a k (Q j) / (k + 1) := by
    intro k
    rw [eq_div_iff (Nat.cast_add_one_ne_zero k), mul_comm, ← taylorCoeff_deriv,
      taylorCoeff_congr hd]
    rfl
  have h4 : chartIntegral (S.bergman (Q j)) a (τ z) z = G z - G (τ z) := hz
  have h5 : ∑ k : Fin N, ((z - c) ^ (k + 1 : ℕ) - (τ z - c) ^ (k + 1 : ℕ)) / (k + 1) *
      polarForm S.bergman a k (Q j) =
        ∑ k : Fin N, polarForm S.bergman a k (Q j) / (k + 1) * (z - c) ^ (k + 1 : ℕ) -
          ∑ k : Fin N, polarForm S.bergman a k (Q j) / (k + 1) * (τ z - c) ^ (k + 1 : ℕ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h4, h1, ← hc, Finset.sum_range_succ', Finset.sum_range, h3, pow_zero, mul_one, h5]
  rw [show (τ z - c) ^ (N + 1) = (z - c) ^ (N + 1) * dslope τ c z ^ (N + 1) by rw [h2, mul_pow]]
  ring

/-- The kernel of the recursion. -/
theorem hasExpansion_kernel (ha : a ∈ S.ramification) (j : ι) :
    HasExpansion {Q : ι → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) fun _ : Unit => j) (extChartAt 𝓘(ℂ) a a)
      fun z Q => S.kernel a (Q j) z := by
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S.conj a) :=
    S.isDeckInvolution_conj a ha
  obtain ⟨F, hF, -, h1⟩ := SpectralCurve.exists_analyticAt_valueDiff
    (SpectralCurve.analyticAt_dv ha) hσ.2.1 hσ.1 hσ.2.2.1
  have h2 : MeromorphicAt (fun z => -(1 / 2) / (chartIntegral S.dv a (S.conj a z) z *
      chartCoeff S.du a z)) (extChartAt 𝓘(ℂ) a a) := by
    refine (MeromorphicAt.const _ _).fun_div (MeromorphicAt.fun_mul ?_
      hσ.2.2.2.2.1.meromorphicAt)
    exact ((analyticAt_id.fun_sub analyticAt_const).fun_mul hF).meromorphicAt.congr
      (h1.mono fun z hz => hz.symm)
  refine ((hasExpansion_chartIntegral ha hσ.2.1 hσ.1 j).mul_meromorphicAt h2).congr
    fun Q _ => .of_forall fun z => ?_
  rw [SpectralCurve.kernel]
  ring

/-- The polar forms are meromorphic at the ramification points. -/
theorem meromorphicAt_polarForms {φ : X → ℂ} (hφ : φ ∈ polarForms S) (a : X) :
    MeromorphicAt (chartCoeff φ a) (extChartAt 𝓘(ℂ) a a) := by
  obtain ⟨b, -, k, rfl⟩ := hφ
  by_cases hab : a = b
  · subst hab
    obtain ⟨h, hh, h1⟩ := exists_polarForm_eq S.isNormalised a k
    exact (((MeromorphicAt.const _ _).fun_div ((analyticAt_id.fun_sub analyticAt_const).fun_pow
      (k + 2)).meromorphicAt).fun_add hh.meromorphicAt).congr (h1.mono fun z hz => hz.symm)
  · exact (analyticAt_polarForm S.isNormalised hab k).meromorphicAt

/-- A sum of products of polar forms with its first point near a ramification point. -/
theorem hasExpansion_product (hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ) a a))
    (h0 : τ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a) {m : ℕ} {v : (Fin (m + 1) → X) → ℂ}
    (hv : v ∈ productSpan (polarForms S) (id : Fin (m + 1) → Fin (m + 1))) (μ : Fin m → ι)
    (s : Set (ι → X)) :
    HasExpansion s (productSpan (polarForms S) μ) (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartCoeff (fun q => v (Fin.cons q fun i => Q (μ i))) a (τ z) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨φ, hφ, rfl⟩ := hv
    refine (HasExpansion.of_meromorphicAt (f := chartCoeff (φ 0) a ∘ τ)
      (v := fun Q : ι → X => ∏ i : Fin m, φ i.succ (Q (μ i))) ?_ ?_).congr
        fun Q _ => .of_forall fun z => ?_
    · exact (h0.symm ▸ meromorphicAt_polarForms (hφ 0) a :
        MeromorphicAt (chartCoeff (φ 0) a) (τ _)).comp_analyticAt hτ
    · exact Submodule.subset_span ⟨fun i => φ i.succ, fun i => hφ _, rfl⟩
    · simp only [chartCoeff, Function.comp_apply, Fin.prod_univ_succ, id, Fin.cons_zero,
        Fin.cons_succ]
      ring
  | zero => exact HasExpansion.zero.congr fun Q _ => .of_forall fun z => by simp [chartCoeff]
  | add v w _ _ hv hw =>
    exact (hv.add hw).congr fun Q _ => .of_forall fun z => by simp [chartCoeff, add_mul]
  | smul r v _ hv =>
    exact (hv.mul_meromorphicAt (.const r _)).congr fun Q _ => .of_forall fun z => by
      simp [chartCoeff, mul_assoc]

/-- A sum of products of polar forms with its first two points near a ramification point. -/
theorem hasExpansion_product₂ (hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ) a a))
    (h0 : τ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a) {m : ℕ} {v : (Fin (m + 2) → X) → ℂ}
    (hv : v ∈ productSpan (polarForms S) (id : Fin (m + 2) → Fin (m + 2))) (μ : Fin m → ι)
    (s : Set (ι → X)) :
    HasExpansion s (productSpan (polarForms S) μ) (extChartAt 𝓘(ℂ) a a) fun z Q =>
      chartCoeff₂ (fun q q' => v (Fin.cons q (Fin.cons q' fun i => Q (μ i)))) a z (τ z) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨φ, hφ, rfl⟩ := hv
    refine (HasExpansion.of_meromorphicAt (f := fun z => chartCoeff (φ 0) a z *
      (chartCoeff (φ 1) a ∘ τ) z) (v := fun Q : ι → X => ∏ i : Fin m, φ i.succ.succ (Q (μ i)))
        ?_ ?_).congr fun Q _ => .of_forall fun z => ?_
    · exact (meromorphicAt_polarForms (hφ 0) a).fun_mul
        ((h0.symm ▸ meromorphicAt_polarForms (hφ 1) a :
          MeromorphicAt (chartCoeff (φ 1) a) (τ _)).comp_analyticAt hτ)
    · exact Submodule.subset_span ⟨fun i => φ i.succ.succ, fun i => hφ _, rfl⟩
    · simp only [chartCoeff₂, chartCoeff, Function.comp_apply, Fin.prod_univ_succ, id,
        Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
      ring
  | zero =>
    exact HasExpansion.zero.congr fun Q _ => .of_forall fun z => by simp [chartCoeff₂, chartCoeff]
  | add v w _ _ hv hw =>
    exact (hv.add hw).congr fun Q _ => .of_forall fun z => by
      simp [chartCoeff₂, chartCoeff, add_mul]
  | smul r v _ hv =>
    exact (hv.mul_meromorphicAt (.const r _)).congr fun Q _ => .of_forall fun z => by
      simp [chartCoeff₂, chartCoeff, mul_assoc]

/-- A form with its first point near a ramification point. -/
theorem hasExpansion_form (ha : a ∈ S.ramification) (hτ : AnalyticAt ℂ τ (extChartAt 𝓘(ℂ) a a))
    (h0 : τ (extChartAt 𝓘(ℂ) a a) = extChartAt 𝓘(ℂ) a a)
    (h1 : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), τ z ≠ extChartAt 𝓘(ℂ) a a) {k m : ℕ}
    (hkm : ¬(k = 0 ∧ m = 0)) (ih : 2 < 2 * k + (m + 1) →
      ∃ v ∈ productSpan (polarForms S) (id : Fin (m + 1) → Fin (m + 1)),
        ∀ Q, (∀ i, Q i ∉ S.ramification) → S.form k (m + 1) Q = v Q) (μ : Fin m → ι) :
    HasExpansion {Q : ι → X | ∀ i, Q i ∉ S.ramification} (productSpan (polarForms S) μ)
      (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartCoeff (fun q => S.form k (m + 1) (Fin.cons q fun i => Q (μ i))) a (τ z) := by
  by_cases hm : k = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := hm
    refine ((hasExpansion_bergman ha hτ h0 (μ 0)).mono (productSpan_le_of_equiv
      (Equiv.ofUnique Unit (Fin 1)) fun i => congrArg μ (Subsingleton.elim _ _))).congr
        fun Q _ => .of_forall fun z => ?_
    refine congrArg (fun η => chartCoeff η a (τ z)) (funext fun q => ?_)
    rw [SpectralCurve.form_zero_two_cons rfl _ fun j => by rw [Subsingleton.elim j 0],
      S.isNormalised.symm]
  · obtain ⟨v, hv, hSv⟩ := ih (by omega)
    have hlim : Tendsto τ (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have := hτ.continuousAt.tendsto
        rw [h0] at this
        exact this.mono_left nhdsWithin_le_nhds, h1⟩
    refine (hasExpansion_product hτ h0 hv μ _).congr fun Q hQ => ?_
    filter_upwards [hlim.eventually (eventually_symm_notMem S.ramification a)] with z hz
    rw [chartCoeff, chartCoeff, hSv _ (Fin.cases hz fun i => hQ _)]

/-- The form in two points near a ramification point of the first term of the recursion. -/
theorem hasExpansion_form₂ (ha : a ∈ S.ramification) {k m : ℕ} (ih : 2 < 2 * k + (m + 2) →
      ∃ v ∈ productSpan (polarForms S) (id : Fin (m + 2) → Fin (m + 2)),
        ∀ Q, (∀ i, Q i ∉ S.ramification) → S.form k (m + 2) Q = v Q) (μ : Fin m → ι) :
    HasExpansion {Q : ι → X | ∀ i, Q i ∉ S.ramification} (productSpan (polarForms S) μ)
      (extChartAt 𝓘(ℂ) a a) fun z Q => chartCoeff₂ (fun q q' => S.form k (m + 2)
        (Fin.cons q (Fin.cons q' fun i => Q (μ i)))) a z (S.conj a z) := by
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S.conj a) :=
    S.isDeckInvolution_conj a ha
  by_cases hm : k = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hm
    have h1 : 1 ∈ productSpan (polarForms S) μ :=
      Submodule.subset_span ⟨fun i => i.elim0, fun i => i.elim0, funext fun Q => by simp⟩
    refine (HasExpansion.of_meromorphicAt (meromorphicAt_chartCoeff₂ S.isNormalised hσ.2.1 hσ.1
      (hσ.eventually_ne.mono fun z hz => hz.1)) h1).congr fun Q _ => .of_forall fun z => ?_
    rw [Pi.one_apply, mul_one]
    exact congrArg (fun η => chartCoeff₂ η a z (S.conj a z)) (funext₂ fun q q' =>
      SpectralCurve.form_zero_two_cons rfl _ fun j => by rw [Subsingleton.elim j 0]; rfl)
  · obtain ⟨v, hv, hSv⟩ := ih (by omega)
    have hlim : Tendsto (S.conj a) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have := hσ.2.1.continuousAt.tendsto
        rw [hσ.1] at this
        exact this.mono_left nhdsWithin_le_nhds, hσ.eventually_ne.mono fun z hz => hz.2⟩
    refine (hasExpansion_product₂ hσ.2.1 hσ.1 hv μ _).congr fun Q hQ => ?_
    filter_upwards [eventually_symm_notMem S.ramification a,
      hlim.eventually (eventually_symm_notMem S.ramification a)] with z hz hz'
    rw [chartCoeff₂, chartCoeff₂, chartCoeff, chartCoeff, chartCoeff, chartCoeff,
      hSv _ (Fin.cases hz (Fin.cases hz' fun i => hQ _))]

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The coefficient of a product of two one-forms. -/
theorem chartCoeff₂_mul (f f' : X → ℂ) (a : X) (w z : ℂ) :
    chartCoeff₂ (fun q q' => f q * f' q') a w z = chartCoeff f a w * chartCoeff f' a z := by
  simp only [chartCoeff₂, chartCoeff]
  ring

/-- A product of two forms, one with its first point near a ramification point, the other with the
conjugate point. -/
theorem hasExpansion_mul_form (ha : a ∈ S.ramification) {h n : ℕ} (k : Fin (h + 1))
    (J : Finset (Fin n)) (hJ : ¬((k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n)))
    (ih : ∀ h' n', 2 * h' + n' < 2 * h + (n + 1) → 2 < 2 * h' + n' →
      ∃ v ∈ productSpan (polarForms S) (id : Fin n' → Fin n'),
        ∀ Q, (∀ i, Q i ∉ S.ramification) → S.form h' n' Q = v Q) :
    HasExpansion {Q : Fin (n + 1) → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) (Fin.succ : Fin n → Fin (n + 1))) (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartCoeff₂ (fun q q' =>
        S.form k (J.card + 1) (Fin.cons q (J.subtuple (Fin.tail Q))) *
          S.form (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple (Fin.tail Q)))) a z
            (S.conj a z) := by
  have hσ : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S.conj a) :=
    S.isDeckInvolution_conj a ha
  have h1 := k.isLt
  have h2 : J.card + Jᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have h3 := hasExpansion_form (S := S) ha analyticAt_id rfl
    (eventually_mem_nhdsWithin.mono fun z hz => hz) (k := k) (m := J.card) (by omega)
      (ih _ _ (by omega)) fun i => Fin.succ (J.orderEmbOfFin rfl i)
  have h4 := hasExpansion_form (S := S) ha hσ.2.1 hσ.1 (hσ.eventually_ne.mono fun z hz => hz.2)
    (k := h - k) (m := Jᶜ.card) (by omega) (ih _ _ (by omega)) fun i =>
      Fin.succ (Jᶜ.orderEmbOfFin rfl i)
  refine ((h3.mul h4).mono ((productSpan_mul_le _ _).trans (productSpan_le_of_equiv
    (finSumEquivOfFinset rfl rfl) ?_))).congr fun Q _ => .of_forall fun z => ?_
  · rintro (i | i) <;> rfl
  · exact chartCoeff₂_mul (fun q => S.form k _ (Fin.cons q (J.subtuple (Fin.tail Q))))
      (fun q' => S.form (h - k) _ (Fin.cons q' (Jᶜ.subtuple (Fin.tail Q)))) a z _

/-- The terms of the recursion for `ω^h_(n+1)` at two conjugate points `q`, `q'` and the other
points `p`. -/
def bracket (S : SpectralCurve x ℓ A B d) (h : ℕ) {n : ℕ} (p : Fin n → X) (q q' : X) : ℂ :=
  (if _h : h = 0 then 0 else S.form (h - 1) (n + 2) (Fin.cons q (Fin.cons q' p))) +
    ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
      if _h : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
        S.form k (J.card + 1) (Fin.cons q (J.subtuple p)) *
          S.form (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p))

/-- These terms near a ramification point. -/
theorem hasExpansion_bracket (ha : a ∈ S.ramification) {h n : ℕ}
    (ih : ∀ h' n', 2 * h' + n' < 2 * h + (n + 1) → 2 < 2 * h' + n' →
      ∃ v ∈ productSpan (polarForms S) (id : Fin n' → Fin n'),
        ∀ Q, (∀ i, Q i ∉ S.ramification) → S.form h' n' Q = v Q) :
    HasExpansion {Q : Fin (n + 1) → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) (Fin.succ : Fin n → Fin (n + 1))) (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartCoeff₂ (bracket S h (Fin.tail Q)) a z (S.conj a z) := by
  have h0 : HasExpansion {Q : Fin (n + 1) → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) (Fin.succ : Fin n → Fin (n + 1))) (extChartAt 𝓘(ℂ) a a)
      fun z _ => chartCoeff₂ (fun _ _ => 0) a z (S.conj a z) :=
    HasExpansion.zero.congr fun Q _ => .of_forall fun z => by simp [chartCoeff₂, chartCoeff]
  have h1 : HasExpansion {Q : Fin (n + 1) → X | ∀ i, Q i ∉ S.ramification}
      (productSpan (polarForms S) (Fin.succ : Fin n → Fin (n + 1))) (extChartAt 𝓘(ℂ) a a)
      fun z Q => chartCoeff₂ (fun q q' => if _h : h = 0 then 0 else
        S.form (h - 1) (n + 2) (Fin.cons q (Fin.cons q' (Fin.tail Q)))) a z (S.conj a z) := by
    by_cases hh : h = 0
    · simpa only [dif_pos hh] using h0
    · simp only [dif_neg hh]
      exact hasExpansion_form₂ ha (ih _ _ (by omega)) Fin.succ
  have h2 (k : Fin (h + 1)) (J : Finset (Fin n)) :
      HasExpansion {Q : Fin (n + 1) → X | ∀ i, Q i ∉ S.ramification}
        (productSpan (polarForms S) (Fin.succ : Fin n → Fin (n + 1))) (extChartAt 𝓘(ℂ) a a)
        fun z Q => chartCoeff₂ (fun q q' =>
          if _h : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
            S.form k (J.card + 1) (Fin.cons q (J.subtuple (Fin.tail Q))) *
              S.form (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple (Fin.tail Q)))) a z
                (S.conj a z) := by
    by_cases hJ : (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n)
    · simpa only [dif_pos hJ] using h0
    · simp only [dif_neg hJ]
      exact hasExpansion_mul_form ha k J hJ ih
  refine (h1.add (.sum Finset.univ fun k _ => .sum Finset.univ fun J _ => h2 k J)).congr
    fun Q _ => .of_forall fun z => ?_
  simp only [chartCoeff₂, chartCoeff, bracket, add_mul, Finset.sum_mul]

/-- **The structure of the forms.**  Every form `ω^h_n` with `2h - 2 + n > 0` is a finite sum of
products of polar forms at ramification points, one in each point. -/
theorem exists_form_eq (S : SpectralCurve x ℓ A B d) {h n : ℕ} (hn : 2 < 2 * h + n) :
    ∃ v ∈ productSpan (polarForms S) (id : Fin n → Fin n),
      ∀ Q, (∀ i, Q i ∉ S.ramification) → S.form h n Q = v Q := by
  induction hN : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | h N ih =>
    subst hN
    obtain - | n := n
    · exact ⟨0, Submodule.zero_mem _, fun Q _ => by rw [SpectralCurve.form.eq_1]; rfl⟩
    have key : ∀ a : S.ramification, ∃ v ∈ productSpan (polarForms S) (Sum.elim
        (fun _ : Unit => (0 : Fin (n + 1))) (Fin.succ : Fin n → Fin (n + 1))),
        ∀ Q ∈ {Q : Fin (n + 1) → X | ∀ i, Q i ∉ S.ramification},
          residue (fun z => deriv (S.conj a) z * S.kernel a (Q 0) z *
            chartCoeff₂ (bracket S h (Fin.tail Q)) a z (S.conj a z)) (extChartAt 𝓘(ℂ) a.1 a.1) =
              v Q := fun a =>
      ((((hasExpansion_kernel a.2 (0 : Fin (n + 1))).mul_meromorphicAt
        (S.isDeckInvolution_conj a a.2).2.1.deriv.meromorphicAt).mul
          (hasExpansion_bracket a.2 fun h' n' h1 h2 => ih _ h1 h2 rfl)).mono
            (productSpan_mul_le _ _)).exists_residue_eq
    choose v hv hSv using key
    refine ⟨∑ a, v a, Submodule.sum_mem _ fun a _ => productSpan_le_of_equiv (Equiv.ofBijective _
      ((Fintype.bijective_iff_surjective_and_card _).2 ⟨Fin.cases ⟨.inl (), rfl⟩ fun i =>
        ⟨.inr i, rfl⟩, by simp [add_comm]⟩)) (fun i => rfl) (hv a), fun Q hQ => ?_⟩
    rw [SpectralCurve.form.eq_4 _ _ _ _ (fun h => by omega) (fun _ h => by omega),
      Finset.sum_apply, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hSv a Q hQ]
    refine congrArg (residue · _) (funext fun z => ?_)
    rw [mul_comm (deriv _ z)]
    rfl

end Supplements.RamifiedRoot
