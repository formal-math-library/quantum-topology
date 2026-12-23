/-
Special geometry for the Bergman kernel of a spectral curve.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.FurtherNotions.DeterminationPotential
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder
import Canon.Lemmas.StatementNotions.EynardOrantin.Unique
import Canon.Lemmas.TopologicalRecursion.MeromorphicForm

/-!
# Special geometry

Special geometry says how the forms `ω^h_n` of a spectral curve change with the curve.  Here `u` is
replaced by `u + t`.  The Bergman kernel `ω^0_2` remains the same, but the points with given values
of `u` move.  By the residue theorem the derivative is a sum over the ramification points, as is the
integral of `ω^0_3` along paths.

## Main results

* `EynardOrantin.SpectralCurve.hasDerivAt_form_zero_two`: special geometry for `ω^0_2`.
* `EynardOrantin.SpectralCurve.exists_integral_form_ne_zero`: the derivative is not always zero.
* `EynardOrantin.SpectralCurve.nonempty_const_mul`: the curves with `u + t` in place of `u`.
-/

noncomputable section

open Filter StableMappingClass.Moduli TopologicalRecursion Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations (formOf formOf_apply formOf_self formOf_eq_chartCoeff)
open scoped Topology Manifold Real

namespace EynardOrantin.SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The product of two forms divided by a third one, in a chart. -/
theorem chartCoeff_mul_div (η θ μ : X → ℂ) (a : X) (z : ℂ) :
    chartCoeff (fun r => η r * θ r / μ r) a z =
      chartCoeff η a z * chartCoeff θ a z / chartCoeff μ a z := by
  simp only [chartCoeff]
  set T := deriv (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) a).symm z) ∘ (extChartAt 𝓘(ℂ) a).symm) z
  rcases eq_or_ne T 0 with h | h
  · simp [h]
  · rw [mul_mul_mul_comm, ← mul_assoc, mul_div_mul_right _ _ h, div_mul_eq_mul_div]

variable [RiemannSurface X]

/-- The quotient of a form in two points by the product of two forms is a function. -/
theorem kernelCoeff_div {K : X → X → ℂ} (hK : ∀ p q, K p q = K q p) (η : X → ℂ) {e e' : atlas ℂ X}
    {r s : X} (hr : r ∈ e.1.source) (hs : s ∈ e'.1.source) :
    kernelCoeff K e e' (e.1 r) (e'.1 s) / (formOf η e (e.1 r) * formOf η e' (e'.1 s)) =
      K r s / (η r * η s) := by
  have h1 : ∀ {e : atlas ℂ X} {r : X}, r ∈ e.1.source →
      deriv (chartAt ℂ r ∘ e.1.symm) (e.1 r) ≠ 0 := fun {e r} hr =>
    deriv_transition_ne_zero (chartMem r) e ⟨e.1.map_source hr, by
      change e.1.symm (e.1 r) ∈ (chartAt ℂ r).source
      rw [e.1.left_inv hr]
      exact mem_chart_source ℂ r⟩
  rw [kernelCoeff_eq hK e e' (e'.1.map_source hs), formOf_apply _ e (e.1.map_source hr),
    formOf_apply _ e (e.1.map_source hr), formOf_apply _ e' (e'.1.map_source hs), e.1.left_inv hr,
    e'.1.left_inv hs, hK s r, mul_mul_mul_comm, mul_assoc, mul_div_mul_right]
  exact mul_ne_zero (h1 hr) (h1 hs)

variable [CompactSpace X] [ConnectedSpace X] {h : ℕ} {A B : Fin h → ℝ → X}

/-- Off the diagonal the Bergman kernel is holomorphic in both variables. -/
theorem differentiableAt_uncurry_kernelCoeff {K : X → X → ℂ} {hAB : IsMarking A B}
    (hK : IsNormalised hAB K) {e e' : atlas ℂ X} {z w : ℂ} (hz : z ∈ e.1.target)
    (hw : w ∈ e'.1.target) (h : e.1.symm z ≠ e'.1.symm w) :
    DifferentiableAt ℂ (Function.uncurry (kernelCoeff K e e')) (z, w) := by
  obtain ⟨U, V, hU, hV, hzU, hwV, hUV⟩ := t2_separation h
  have hU' := e.1.isOpen_inter_preimage_symm hU
  have hV' := e'.1.isOpen_inter_preimage_symm hV
  refine (Supplements.SeveralVariables.differentiableOn_uncurry hU' hV' (fun w hw z hz =>
    (differentiableAt_kernelCoeff hK hz.1 hw.1 (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt)
    fun z hz w hw => ?_).differentiableAt (prod_mem_nhds (hU'.mem_nhds ⟨hz, hzU⟩)
      (hV'.mem_nhds ⟨hw, hwV⟩))
  rw [funext fun w => kernelCoeff_comm hK.symm e e' z w]
  exact (differentiableAt_kernelCoeff hK hw.1 hz.1
    (hUV.ne_of_mem hz.2 hw.2).symm).differentiableWithinAt

variable {x ℓ : X → ℂ} {d : ℕ} (S : SpectralCurve x ℓ A B d) {a p q : X}

/-- The Bergman kernel is a meromorphic form in each point. -/
theorem isMeromorphicForm_bergman (p : X) : IsMeromorphicForm (S.bergman p) := fun a => by
  rcases eq_or_ne a p with rfl | h
  · obtain ⟨f, hf, h1⟩ := S.isNormalised.diagonal a
    exact (((MeromorphicAt.const 1 _).div
      (((MeromorphicAt.id _).sub (.const _ _)).pow 2)).add hf.meromorphicAt).congr
        (h1.mono fun z hz => hz.symm)
  · exact (S.isNormalised.analyticAt a p h).meromorphicAt

/-- Where `u` is a coordinate, `du` is holomorphic and not zero. -/
theorem analyticAt_du_of_mem (hp : p ∈ logRegularSet x) :
    AnalyticAt ℂ (chartCoeff S.du p) (extChartAt 𝓘(ℂ) p p) ∧ S.du p ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have h4 : (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := by
    rwa [Function.comp_apply, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  exact ⟨((h1.deriv.div h1 h4).div_const (c := (d : ℂ))).congr (chartCoeff_du x p).symm,
    div_ne_zero (div_ne_zero h3 h4)
      (Nat.cast_ne_zero.2 (Supplements.ExponentialCurve.exponent_ne_zero S))⟩

/-- Such a point is no ramification point. -/
theorem notMem_ramification_of_mem (hp : p ∈ logRegularSet x) : p ∉ S.ramification := fun h => by
  obtain ⟨h1, h2⟩ := analyticAt_du_of_mem S hp
  refine h2 ?_
  rw [← chartCoeff_self S.du p]
  exact (meromorphicOrderAt_pos_iff h1).1 ((S.mem_ramification p).1 h)

/-- The residue theorem for the product of two Bergman kernels divided by `du`. -/
theorem deriv_bergman_div_add (hpq : p ≠ q) (hp : p ∈ logRegularSet x) (hq : q ∈ logRegularSet x) :
    deriv (fun z => chartCoeff (S.bergman q) p z / chartCoeff S.du p z) (extChartAt 𝓘(ℂ) p p) +
      deriv (fun z => chartCoeff (S.bergman p) q z / chartCoeff S.du q z) (extChartAt 𝓘(ℂ) q q) =
        -∑ a ∈ S.ramification, S.bergman p a * S.bergman q a /
          deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) := by
  classical
  have hdu : ∀ a, MeromorphicAt (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) := fun a =>
    meromorphicAt_du (S.meromorphic a).1
  -- the residue at a double pole
  have hres : ∀ {p q : X}, p ≠ q → p ∈ logRegularSet x →
      residue (chartCoeff (fun r => S.bergman p r * S.bergman q r / S.du r) p)
        (extChartAt 𝓘(ℂ) p p) = deriv (fun z => chartCoeff (S.bergman q) p z /
          chartCoeff S.du p z) (extChartAt 𝓘(ℂ) p p) := fun {p q} hpq hp => by
    obtain ⟨f, hf, h1⟩ := S.isNormalised.diagonal p
    obtain ⟨hp1, hp2⟩ := S.analyticAt_du_of_mem hp
    have hφ : AnalyticAt ℂ (fun z => chartCoeff (S.bergman q) p z / chartCoeff S.du p z)
        (extChartAt 𝓘(ℂ) p p) :=
      (S.isNormalised.analyticAt p q hpq).div hp1 (by rwa [chartCoeff_self])
    have h2 := residue_add (f := fun z => chartCoeff (S.bergman q) p z / chartCoeff S.du p z /
      (z - extChartAt 𝓘(ℂ) p p) ^ (1 + 1)) (hφ.meromorphicAt.div (by fun_prop))
      (hf.mul hφ).meromorphicAt
    rw [residue_div_pow hφ, residue_eq_zero_of_analyticAt (hf.mul hφ), iteratedDeriv_one,
      Nat.factorial_one, Nat.cast_one, div_one, add_zero] at h2
    rw [← h2]
    refine residue_congr (h1.mono fun z hz => ?_)
    simp only [chartCoeff_mul_div, hz, Pi.mul_apply]
    ring
  set η : X → ℂ := fun r => S.bergman p r * S.bergman q r / S.du r
  have hη : IsMeromorphicForm η := fun a =>
    (((S.isMeromorphicForm_bergman p a).mul (S.isMeromorphicForm_bergman q a)).div
      (hdu a)).congr (Eventually.of_forall fun z => (chartCoeff_mul_div _ _ _ a z).symm)
  have hη' : η = fun r => S.bergman q r * S.bergman p r / S.du r :=
    funext fun r => congrArg (· / _) (mul_comm _ _)
  have hsum := hη.sum_residue_chartCoeff (F := insert p (insert q S.ramification)) fun a ha => ?_
  · rw [Finset.sum_insert (by simpa [hpq] using S.notMem_ramification_of_mem hp),
      Finset.sum_insert (S.notMem_ramification_of_mem hq), hres hpq hp,
      (congrArg (fun η => residue (chartCoeff η q) _) hη').trans (hres hpq.symm hq),
      ← add_assoc] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
    obtain ⟨-, -, -, -, h1, h2, h3⟩ := S.isDeckInvolution_conj a ha
    have hne : ∀ {r}, r ∈ logRegularSet x → a ≠ r := fun hr h =>
      S.notMem_ramification_of_mem hr (h ▸ ha)
    have hD : AnalyticAt ℂ (dslope (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a))
        (extChartAt 𝓘(ℂ) a a) := by
      obtain ⟨s, hs⟩ := h1
      exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
    refine (hasCircleResidue_simplePole (((S.isNormalised.analyticAt a p (hne hp)).mul
      (S.isNormalised.analyticAt a q (hne hq))).div hD (by rwa [dslope_same])) ?_).residue_eq.trans
        ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h4 : z - extChartAt 𝓘(ℂ) a a ≠ 0 := sub_ne_zero.2 hz
      have h5 : chartCoeff S.du a (extChartAt 𝓘(ℂ) a a) = 0 := h2
      rw [chartCoeff_mul_div, Pi.div_apply, Pi.mul_apply, dslope_of_ne _ hz, slope_def_field, h5,
        sub_zero, div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ h4]
    · rw [Pi.div_apply, Pi.mul_apply, dslope_same, chartCoeff_self, chartCoeff_self]
  · simp only [Finset.mem_insert, not_or] at ha
    obtain ⟨ha1, ha2, ha3⟩ := ha
    rw [S.mem_ramification, not_lt] at ha3
    obtain ⟨g, hg, h1⟩ := ((hdu a).inv.meromorphicOrderAt_nonneg_iff).1 (by
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (by simp) ha3)
      have h2 : meromorphicOrderAt (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) = n := hn.symm
      rw [← hn] at ha3
      rw [meromorphicOrderAt_inv, h2]
      exact_mod_cast neg_nonneg.2 (by exact_mod_cast ha3))
    rw [residue_congr (g := fun z => chartCoeff (S.bergman p) a z * chartCoeff (S.bergman q) a z *
      g z) (h1.mono fun z hz => (chartCoeff_mul_div _ _ _ a z).trans
        ((div_eq_mul_inv _ _).trans (congrArg _ hz)))]
    exact residue_eq_zero_of_analyticAt (((S.isNormalised.analyticAt a p ha1).mul
      (S.isNormalised.analyticAt a q ha2)).mul hg)

/-- The velocity of a point at which `u + t` has a fixed value. -/
theorem hasDerivAt_chartAt (hp : p ∈ logRegularSet x) {P : ℂ → X} (hP : ContinuousAt P 0)
    (h0 : P 0 = p) (hx : ∀ᶠ t in 𝓝 0, x (P t) * Complex.exp (d * t) = x p) :
    HasDerivAt (fun t => chartAt ℂ p (P t)) (-(S.du p)⁻¹) 0 := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hd : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Supplements.ExponentialCurve.exponent_ne_zero S)
  have hsymm : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hdu : S.du p = deriv (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) / x p / d := by
    change logDeriv (x ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) / d = _
    rw [logDeriv_apply, Function.comp_apply, hsymm]
  have h4 : HasDerivAt (fun z => -Complex.log ((x ∘ (chartAt ℂ p).symm) z / x p) / d) (-S.du p)
      (chartAt ℂ p (P 0)) := by
    rw [h0]
    refine ((((h1.differentiableAt.hasDerivAt.div_const (x p)).clog ?_).neg).div_const
      (d : ℂ)).congr_deriv ?_
    · simp [hsymm, h2]
    · rw [Function.comp_apply, hsymm, div_self h2, div_one, hdu, neg_div]
  rw [← inv_neg]
  refine HasDerivAt.of_local_left_inverse ?_ h4 ?_ ?_
  · exact ContinuousAt.comp (g := chartAt ℂ p)
      (h0 ▸ (chartAt ℂ p).continuousAt (mem_chart_source ℂ p)) hP
  · rw [neg_ne_zero, hdu]
    exact div_ne_zero (div_ne_zero h3 h2) hd
  · have h5 : ∀ᶠ t : ℂ in 𝓝 0, (-(d * t)).im ∈ Set.Ioo (-π) π :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually
        (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)
    filter_upwards [hx, h5, hP.eventually ((chartAt ℂ p).open_source.mem_nhds
      (h0.symm ▸ mem_chart_source ℂ p))] with t h6 h7 h8
    have h9 : x (P t) / x p = Complex.exp (-(d * t)) := by
      rw [← h6, Complex.exp_neg, div_mul_cancel_left₀ fun h => h2 (by rw [← h6, h, zero_mul])]
    rw [Function.comp_apply, (chartAt ℂ p).left_inv h8, h9, Complex.log_exp h7.1 h7.2.le, neg_neg,
      mul_div_cancel_left₀ _ hd]

/-- The derivative of the Bergman kernel at points at which `u + t` has fixed values. -/
theorem hasDerivAt_bergman_div (hpq : p ≠ q) (hp : p ∈ logRegularSet x) (hq : q ∈ logRegularSet x)
    {P Q : ℂ → X} (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0) (hP0 : P 0 = p) (hQ0 : Q 0 = q)
    (hPx : ∀ᶠ t in 𝓝 0, x (P t) * Complex.exp (d * t) = x p)
    (hQx : ∀ᶠ t in 𝓝 0, x (Q t) * Complex.exp (d * t) = x q) :
    HasDerivAt (fun t => S.bergman (P t) (Q t) / (S.du (P t) * S.du (Q t)))
      ((∑ a ∈ S.ramification, S.bergman p a * S.bergman q a /
        deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a)) / (S.du p * S.du q)) 0 := by
  have hu : ∀ {p}, p ∈ logRegularSet x →
      DifferentiableAt ℂ (formOf S.du (chartMem p)) (chartAt ℂ p p) := fun {p} hp =>
    (analyticAt_formOf (S.analyticAt_du_of_mem hp).1).differentiableAt
  have hu0 : ∀ p, formOf S.du (chartMem p) (chartAt ℂ p p) = S.du p := formOf_self S.du
  have hsymm : ∀ p : X, (chartMem p).1.symm (chartAt ℂ p p) = p := fun p =>
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  set G : ℂ × ℂ → ℂ := fun y => kernelCoeff S.bergman (chartMem p) (chartMem q) y.1 y.2 *
    (formOf S.du (chartMem p) y.1 * formOf S.du (chartMem q) y.2)⁻¹
  have hG : DifferentiableAt ℂ G (chartAt ℂ p p, chartAt ℂ q q) := by
    refine (differentiableAt_uncurry_kernelCoeff S.isNormalised (mem_chart_target ℂ p)
      (mem_chart_target ℂ q) (by rwa [hsymm, hsymm])).mul (DifferentiableAt.inv
        (((hu hp).comp (chartAt ℂ p p, chartAt ℂ q q) differentiableAt_fst).fun_mul
          ((hu hq).comp (chartAt ℂ p p, chartAt ℂ q q) differentiableAt_snd)) ?_)
    exact mul_ne_zero ((hu0 p).trans_ne (S.analyticAt_du_of_mem hp).2)
      ((hu0 q).trans_ne (S.analyticAt_du_of_mem hq).2)
  have h1 : HasDerivAt (fun t => (chartAt ℂ p (P t), chartAt ℂ q (Q t)))
      (-(S.du p)⁻¹, -(S.du q)⁻¹) 0 :=
    (S.hasDerivAt_chartAt hp hP hP0 hPx).prodMk (S.hasDerivAt_chartAt hq hQ hQ0 hQx)
  refine ((hG.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 (by rw [hP0,
    hQ0])).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hP.eventually ((chartAt ℂ p).open_source.mem_nhds
      (hP0.symm ▸ mem_chart_source ℂ p)), hQ.eventually ((chartAt ℂ q).open_source.mem_nhds
      (hQ0.symm ▸ mem_chart_source ℂ q))] with t h3 h4
    exact ((div_eq_mul_inv _ _).symm.trans
      (kernelCoeff_div (e := chartMem p) (e' := chartMem q) S.isNormalised.symm S.du h3 h4)).symm
  -- the partial derivatives
  have hpart : ∀ p q : X, deriv (fun z => kernelCoeff S.bergman (chartMem p)
      (chartMem q) z (chartAt ℂ q q) * (formOf S.du (chartMem p) z *
        formOf S.du (chartMem q) (chartAt ℂ q q))⁻¹) (chartAt ℂ p p) =
      deriv (fun z => chartCoeff (S.bergman q) p z / chartCoeff S.du p z)
        (extChartAt 𝓘(ℂ) p p) * (S.du q)⁻¹ := fun p q => by
    rw [← deriv_mul_const_field]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    have h3 : kernelCoeff S.bergman (chartMem p) (chartMem q) z (chartAt ℂ q q) =
        formOf (S.bergman q) (chartMem p) z :=
      congrArg (fun η => formOf η (chartMem p) z)
        (funext fun r => (formOf_self (S.bergman r) q).trans (S.isNormalised.symm r q))
    rw [h3, formOf_eq_chartCoeff _ hz, formOf_eq_chartCoeff _ hz, hu0, mul_inv, ← mul_assoc,
      div_eq_mul_inv]
  have h3 : fderiv ℂ G (chartAt ℂ p p, chartAt ℂ q q) (1, 0) =
      deriv (fun z => chartCoeff (S.bergman q) p z / chartCoeff S.du p z)
        (extChartAt 𝓘(ℂ) p p) * (S.du q)⁻¹ := by
    rw [← hpart p q]
    exact (hG.hasFDerivAt.comp_hasDerivAt_of_eq (chartAt ℂ p p)
      ((hasDerivAt_id (chartAt ℂ p p)).prodMk (hasDerivAt_const (chartAt ℂ p p) (chartAt ℂ q q)))
        rfl).deriv.symm
  have h4 : fderiv ℂ G (chartAt ℂ p p, chartAt ℂ q q) (0, 1) =
      deriv (fun z => chartCoeff (S.bergman p) q z / chartCoeff S.du q z)
        (extChartAt 𝓘(ℂ) q q) * (S.du p)⁻¹ := by
    rw [← hpart q p]
    refine (hG.hasFDerivAt.comp_hasDerivAt_of_eq (chartAt ℂ q q) ((hasDerivAt_const (chartAt ℂ q q)
      (chartAt ℂ p p)).prodMk (hasDerivAt_id (chartAt ℂ q q))) rfl).deriv.symm.trans ?_
    refine congrArg (deriv · _) (funext fun z => ?_)
    change kernelCoeff S.bergman (chartMem p) (chartMem q) (chartAt ℂ p p) z *
      (formOf S.du (chartMem p) (chartAt ℂ p p) * formOf S.du (chartMem q) z)⁻¹ = _
    rw [kernelCoeff_comm S.isNormalised.symm, mul_comm (formOf S.du (chartMem p) _)]
  have h5 : (-(S.du p)⁻¹, -(S.du q)⁻¹) = (-(S.du p)⁻¹) • ((1, 0) : ℂ × ℂ) +
      (-(S.du q)⁻¹) • ((0, 1) : ℂ × ℂ) := by simp
  rw [h5, map_add, map_smul, map_smul, h3, h4, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_inv]
  linear_combination (-((S.du p)⁻¹ * (S.du q)⁻¹)) * S.deriv_bergman_div_add hpq hp hq

/-- The integral of the form `ω^0_3` in one point along paths. -/
theorem integral_form_zero_three {n : ℕ} {γ : Fin n → ℝ → X} {Λ : Fin n → ℝ → ℂ}
    (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k)) (hΛ : ∀ k, ContinuousOn (Λ k) (Set.Icc 0 1))
    (hγR : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, γ k s ∉ S.ramification) (hp : p ∈ logRegularSet x)
    (hq : q ∈ logRegularSet x) :
    ∑ k, ∫ s in (0 : ℝ)..1, Λ k s * formAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) s =
      ∑ a ∈ S.ramification, S.bergman p a * S.bergman q a /
        (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a) *
          ∑ k, ∫ s in (0 : ℝ)..1, Λ k s * formAlong (S.bergman a) (γ k) s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun a ha => ?_]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [formAlong, form_zero_three (fun a ha => S.dv_ne_zero ha) (p := ![γ k s, p, q])
      (by simpa [Fin.forall_fin_succ] using ⟨hγR k s hs, S.notMem_ramification_of_mem hp,
        S.notMem_ramification_of_mem hq⟩), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, formAlong]
    rw [S.isNormalised.symm (γ k s) a]
    ring
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.mul ((hΛ k).mul
      (continuousOn_formAlong (hγ k) fun s hs => S.isNormalised.analyticAt _ a fun h => ?_)))
    exact hγR k s hs (h ▸ ha)

/-- Near a ramification point `u` is a coordinate. -/
theorem eventually_mem_logRegularSet (ha : a ∈ S.ramification) :
    ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), (extChartAt 𝓘(ℂ) a).symm z ∈ logRegularSet x := by
  obtain ⟨-, -, -, -, h1, -, h2⟩ := S.isDeckInvolution_conj a ha
  have h3 : ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) a a), chartCoeff S.du a z ≠ 0 :=
    h1.differentiableAt.hasDerivAt.eventually_ne h2
  filter_upwards [h3, (S.meromorphic a).1.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a)] with z h4 h5 h6
  set r := (extChartAt 𝓘(ℂ) a).symm z with hr
  have h7 : dlog x r ≠ 0 := fun h => h4 (by rw [chartCoeff, du, ← hr, h, zero_div, zero_mul])
  have h8 : r ∈ (chartAt ℂ a).source :=
    extChartAt_source (I := 𝓘(ℂ)) a ▸ (extChartAt 𝓘(ℂ) a).map_target h6
  refine ⟨FurtherNotions.DeterminationPotential.analyticAt_of_chart h8 ?_, fun h => h7 ?_,
    deriv_ne_zero_of_dlog h7⟩
  · have h9 : chartAt ℂ a r = z := (extChartAt 𝓘(ℂ) a).right_inv h6
    rwa [h9]
  · rw [dlog, logDeriv_apply, Function.comp_apply, extChartAt_to_inv, h, div_zero]

/-- Near a ramification point the derivative of the Bergman kernel is not zero. -/
theorem exists_sum_bergman_ne_zero (ha : a ∈ S.ramification) :
    ∃ p ∈ logRegularSet x, ∃ q ∈ logRegularSet x, p ≠ q ∧
      ∑ a ∈ S.ramification, S.bergman p a * S.bergman q a /
        deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) ≠ 0 := by
  classical
  set c := extChartAt 𝓘(ℂ) a a with hc
  obtain ⟨f, hf, h1⟩ := S.isNormalised.diagonal a
  have hpole : Tendsto (fun z => (z - c) ^ 2 * chartCoeff (S.bergman a) a z) (𝓝[≠] c) (𝓝 1) := by
    have h2 : Tendsto (fun z => 1 + (z - c) ^ 2 * f z) (𝓝[≠] c) (𝓝 1) := by
      have h3 : ContinuousAt (fun z => 1 + (z - c) ^ 2 * f z) c := by
        have := hf.continuousAt
        fun_prop
      simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
    refine h2.congr' ?_
    filter_upwards [h1, self_mem_nhdsWithin] with z h3 h4
    have := sub_ne_zero.2 h4
    rw [h3, ← hc]
    field_simp
  -- the second point
  obtain ⟨w, hw, hwr⟩ := ((hpole.eventually_ne one_ne_zero).and
    (S.eventually_mem_logRegularSet ha)).exists
  set q := (extChartAt 𝓘(ℂ) a).symm w with hq
  have hqa : S.bergman q a ≠ 0 := fun h => hw (by
    rw [chartCoeff, ← hq, S.isNormalised.symm, h, zero_mul, mul_zero])
  set C : X → ℂ := fun b => S.bergman q b / deriv (chartCoeff S.du b) (extChartAt 𝓘(ℂ) b b)
  have hlim : Tendsto (fun z => ∑ b ∈ S.ramification, (z - c) ^ 2 * chartCoeff (S.bergman b) a z *
      C b) (𝓝[≠] c) (𝓝 (C a)) := by
    rw [← Finset.sum_ite_eq_of_mem' S.ramification a C ha]
    refine tendsto_finsetSum _ fun b _ => ?_
    split_ifs with h
    · subst h
      simpa using hpole.mul_const (C b)
    · have h2 := (S.isNormalised.analyticAt a b (Ne.symm h)).continuousAt
      have h3 : ContinuousAt (fun z => (z - c) ^ 2 * chartCoeff (S.bergman b) a z * C b) c := by
        fun_prop
      simpa using h3.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨z, hz, hzr, hzq⟩ := ((hlim.eventually_ne (div_ne_zero hqa
    (S.isDeckInvolution_conj a ha).2.2.2.2.2.2)).and ((S.eventually_mem_logRegularSet ha).and
      (eventually_symm_notMem (Set.finite_singleton q) a))).exists
  refine ⟨_, hzr, q, hwr, hzq, fun h => hz ?_⟩
  rw [← mul_zero ((z - c) ^ 2 * deriv (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) a).symm z) ∘
    (extChartAt 𝓘(ℂ) a).symm) z), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [chartCoeff, S.isNormalised.symm b]
  ring

/-- If `-dv` is the integral of the Bergman kernel along paths, then the integral of the form
`ω^0_3` along these paths is not zero everywhere. -/
theorem exists_integral_form_ne_zero (hR : S.ramification.Nonempty) {n : ℕ} {γ : Fin n → ℝ → X}
    {Λ : Fin n → ℝ → ℂ} (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hΛ : ∀ k, ContinuousOn (Λ k) (Set.Icc 0 1))
    (hγR : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, γ k s ∉ S.ramification)
    (hΩ : ∀ a ∈ S.ramification,
      -S.dv a = ∑ k, ∫ s in (0 : ℝ)..1, Λ k s * formAlong (S.bergman a) (γ k) s) :
    ∃ p ∈ logRegularSet x, ∃ q ∈ logRegularSet x, p ≠ q ∧
      ∑ k, ∫ s in (0 : ℝ)..1, Λ k s * formAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) s ≠ 0 := by
  obtain ⟨a, ha⟩ := hR
  obtain ⟨p, hp, q, hq, hpq, h⟩ := S.exists_sum_bergman_ne_zero ha
  refine ⟨p, hp, q, hq, hpq, fun h1 => h ?_⟩
  rw [S.integral_form_zero_three hγ hΛ hγR hp hq] at h1
  rw [← neg_zero, ← h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have := S.dv_ne_zero hb
  rw [← hΩ b hb]
  field_simp

include S in
/-- If `x` is multiplied by a number, there is a spectral curve again. -/
theorem nonempty_const_mul {c : ℂ} (hc : c ≠ 0) :
    Nonempty (SpectralCurve (fun r => c * x r) ℓ A B d) := by
  have hdlog : dlog (fun r => c * x r) = dlog x := funext fun r => logDeriv_const_mul _ _ hc
  obtain ⟨s, hs, hi⟩ := S.exists_finite_injOn
  refine (nonempty_spectralCurve_iff (x := fun r => c * x r) S.isMarking
    (fun a => ⟨(MeromorphicAt.const c _).fun_mul (S.meromorphic a).1, (S.meromorphic a).2⟩)
    ⟨s, hs, fun a ha b hb h => hi ha hb ?_⟩ S.exists_regular).2 fun a => ?_
  · simpa [hc] using h
  · rw [hdlog]
    exact (nonempty_spectralCurve_iff S.isMarking S.meromorphic S.exists_finite_injOn
      S.exists_regular).1 ⟨S⟩ a

/-- **Special geometry** for `ω^0_2`.  Let `S t` be the spectral curve with `u + t` in place of `u`,
that is, with `exp (d t) x` in place of `x`.  So `(v_t - v) du - (u_t - u) dv` is `t` times the form
`Ω = -dv`.  Let `Ω` be the integral of the Bergman kernel with the densities `Λ` along the paths `γ`;
it suffices to know this at the ramification points.  Then the derivative of `ω^0_2`, at points with
fixed values of `u_t`, is *minus* the integral of `ω^0_3` with the same densities and paths.

So the forms `(-1)^n ω^h_n` obey special geometry here, with `Ω` of this sign, and by
`exists_integral_form_ne_zero` the `ω^h_n` do not. -/
theorem hasDerivAt_form_zero_two {x : ℂ → X → ℂ}
    (hx : ∀ t r, x t r = Complex.exp (d * t) * x 0 r) (S : ∀ t, SpectralCurve (x t) ℓ A B d)
    {n : ℕ} {γ : Fin n → ℝ → X} {Λ : Fin n → ℝ → ℂ} (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hΛ : ∀ k, ContinuousOn (Λ k) (Set.Icc 0 1))
    (hγR : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, γ k s ∉ (S 0).ramification)
    (hΩ : ∀ a ∈ (S 0).ramification,
      -(S 0).dv a = ∑ k, ∫ s in (0 : ℝ)..1, Λ k s * formAlong ((S 0).bergman a) (γ k) s)
    {P Q : ℂ → X} (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0) (hPQ : P 0 ≠ Q 0)
    (hP0 : P 0 ∈ logRegularSet (x 0)) (hQ0 : Q 0 ∈ logRegularSet (x 0))
    (hPx : ∀ᶠ t in 𝓝 0, x t (P t) = x 0 (P 0)) (hQx : ∀ᶠ t in 𝓝 0, x t (Q t) = x 0 (Q 0)) :
    HasDerivAt (fun t => (S t).form 0 2 ![P t, Q t] / ((S t).du (P t) * (S t).du (Q t)))
      (-(∑ k, ∫ s in (0 : ℝ)..1,
          Λ k s * formAlong (fun r => (S 0).form 0 3 ![r, P 0, Q 0]) (γ k) s) /
        ((S 0).du (P 0) * (S 0).du (Q 0))) 0 := by
  have hdu : ∀ t, (S t).du = (S 0).du := fun t => funext fun r => by
    change logDeriv (fun z => x t ((extChartAt 𝓘(ℂ) r).symm z)) _ / (d : ℂ) = _
    rw [funext fun z => hx t ((extChartAt 𝓘(ℂ) r).symm z),
      logDeriv_const_mul _ _ (Complex.exp_ne_zero _)]
    rfl
  refine (((S 0).hasDerivAt_bergman_div hPQ hP0 hQ0 hP hQ rfl rfl ?_ ?_).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [hPx] with t ht
    rw [← ht, hx t, mul_comm]
  · filter_upwards [hQx] with t ht
    rw [← ht, hx t, mul_comm]
  · filter_upwards [(hP.prodMk_nhds hQ).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hPQ)]
      with t ht
    rw [form.eq_3, hdu]
    exact congrArg (· / _) (FurtherTheory.Marking.eq_of_isNormalised (S 0).isNormalised
      (S t).isNormalised ht)
  · rw [(S 0).integral_form_zero_three hγ hΛ hγR hP0 hQ0, ← Finset.sum_neg_distrib]
    refine congrArg (· / _) (Finset.sum_congr rfl fun a ha => ?_)
    have := (S 0).dv_ne_zero ha
    rw [← hΩ a ha]
    field_simp

end EynardOrantin.SpectralCurve
