/-
The coefficients of closed forms depend smoothly on the parameters of the Beltrami equation.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Family
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth dependence of closed forms

Let Beltrami coefficients `μ` of modulus below one and right sides `σ` depend smoothly on a
parameter, and at each parameter let the closed form with parts `∂u + N k` and `∂̄u + k̄` solve
`(∂̄u + k̄) - μ (∂u + N k) = σ`.  Then the integrals of both parts against test functions of a
chart, themselves smooth in parameter and point, are smooth in the parameter.  The coefficients of
Laurent series and the periods of normalised differentials are such integrals.

## Main results

* `FarTopology.Beltrami.setIntegral_mul_coeff_eq_inner`: integrals are inner products.
* `FarTopology.Beltrami.contDiffOn_parts`: the parts as curves in the energy space.
* `FarTopology.Beltrami.contDiffOn_integral_parts`: the smooth dependence.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set UniformSpace MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology RealInnerProductSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

omit [CompactSpace X] in
/-- The form in a chart of the conjugate of a test function. -/
theorem chartForm_conj_mem (e : atlas ℂ X) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.1.target) (hs : ∀ z ∉ K, ψ z = 0) :
    chartForm e (fun z => conj (ψ z)) ∈ zeroOneForms X := by
  have hsub : tsupport (fun z => conj (ψ z)) ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h => hz (by simp [hs z h])) hK.isClosed
  exact chartForm_mem e (conjCLE.toContinuousLinearMap.contDiff.comp hψ)
    (hK.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hKt)

/-- **Integrals against test functions are inner products**, in their real parts. -/
theorem re_setIntegral_mul_coeff (e : atlas ℂ X) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.1.target) (hs : ∀ z ∉ K, ψ z = 0) (x : EnergyForm X) :
    (∫ z in K, ψ z * x.coeff e z).re =
      ⟪(x : EnergySpace X),
        (EnergyForm.of (chartForm_conj_mem e hψ hK hKt hs) : EnergySpace X)⟫ := by
  have hsub : tsupport (fun z => conj (ψ z)) ⊆ K :=
    closure_minimal (fun z hz => by_contra fun h => hz (by simp [hs z h])) hK.isClosed
  rw [Completion.inner_coe]
  change _ = (integralForm fun e' z =>
    x.coeff e' z * conj (chartForm e (fun z => conj (ψ z)) e' z)).re
  rw [integralForm_eq_setIntegral
    (isDensity_mul_conj x.coeff_mem (chartForm_conj_mem e hψ hK hKt hs)) e
    (hK.image_of_continuousOn (e.1.continuousOn_symm.mono hKt))
    (by rintro _ ⟨y, hy, rfl⟩; exact e.1.map_target (hKt hy))
    fun e' z _ hz => by
      rw [chartForm_eq_zero_of_notMem e e' fun h => hz (image_mono hsub h), map_zero, mul_zero],
    chartForm_self e (hsub.trans hKt)]
  congr 1
  symm
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.1.open_target.measurableSet hKt
    fun z hz => by simp [hs z hz.2]).trans (setIntegral_congr_fun hK.measurableSet fun z _ => ?_)
  simp [mul_comm]

/-- **Integrals against test functions**, as two inner products. -/
theorem setIntegral_mul_coeff_eq_inner (e : atlas ℂ X) {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ e.1.target) (hs : ∀ z ∉ K, ψ z = 0)
    (x : EnergyForm X) :
    ∫ z in K, ψ z * x.coeff e z =
      (⟪(x : EnergySpace X),
        (EnergyForm.of (chartForm_conj_mem e hψ hK hKt hs) : EnergySpace X)⟫ : ℝ) +
      (⟪(x : EnergySpace X), (EnergyForm.of (chartForm_conj_mem e (ψ := fun z => -I * ψ z)
        (contDiff_const.mul hψ) hK hKt fun z hz => by simp [hs z hz]) :
          EnergySpace X)⟫ : ℝ) * I := by
  rw [← re_setIntegral_mul_coeff e hψ hK hKt hs,
    ← re_setIntegral_mul_coeff e (ψ := fun z => -I * ψ z) (contDiff_const.mul hψ) hK hKt
      fun z hz => by simp [hs z hz]]
  conv_lhs => rw [← re_add_im (∫ z in K, ψ z * x.coeff e z)]
  simp only [mul_assoc, integral_const_mul]
  simp

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

omit [CompactSpace X] in
/-- The form in a chart of a smooth family of test functions is a smooth family. -/
theorem isSmoothFamilyOn_chartForm_conj (e : atlas ℂ X)
    {ψ : P → ℂ → ℂ} (hψ : ContDiff ℝ ∞ fun q : P × ℂ => ψ q.1 q.2) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.1.target) (hs : ∀ p, ∀ z ∉ K, ψ p z = 0) :
    IsSmoothFamilyOn (fun p => chartForm e fun z => conj (ψ p z)) U := fun e' q hq => by
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : e'.1.symm q.2 ∈ e.1.source
  · set w := e'.1.symm.trans e.1
    have hz' : q.2 ∈ w.source := by simp [w, hq.2, h]
    have hw : ContDiffOn ℂ ∞ w w.source :=
      (differentiableOn_transition e e').contDiffOn w.open_source
    have hd : ContDiffAt ℝ ∞ (deriv w) q.2 :=
      ((hw.deriv_of_isOpen w.open_source le_rfl).contDiffAt
        (w.open_source.mem_nhds hz')).restrict_scalars ℝ
    have hw' : ContDiffAt ℝ ∞ w q.2 :=
      (hw.contDiffAt (w.open_source.mem_nhds hz')).restrict_scalars ℝ
    refine ((conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp q
      (hψ.contDiffAt.comp q (contDiffAt_fst.prodMk (hw'.comp q contDiffAt_snd)))).mul
      (conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp q
        (hd.comp q contDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod w.open_source).mem_nhds (mk_mem_prod (mem_univ q.1) hz')]
      with y hy
    exact indicator_of_mem hy.2 _
  · have hK' : IsClosed (e.1.symm '' K) :=
      (hK.image_of_continuousOn (e.1.continuousOn_symm.mono hKt)).isClosed
    have hne : e'.1.symm q.2 ∉ e.1.symm '' K := by
      rintro ⟨y, hy, hyq⟩
      exact h (hyq ▸ e.1.map_target (hKt hy))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((e'.1.continuousAt_symm hq.2).preimage_mem_nhds (hK'.isOpen_compl.mem_nhds hne))] with y hy
    refine chartForm_eq_zero_of_notMem e e' fun hm => hy ?_
    have hsub : tsupport (fun z => conj (ψ y.1 z)) ⊆ K :=
      closure_minimal (fun z hz => by_contra fun h' => hz (by simp [hs y.1 z h'])) hK.isClosed
    exact image_mono hsub hm

variable [FiniteDimensional ℝ P]
  {N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X}

/-- The integrals against smooth families of test functions of forms which are smooth in the
energy space are smooth. -/
theorem contDiffOn_setIntegral_mul_coeff (hU : IsOpen U) (e : atlas ℂ X) {x : P → EnergyForm X}
    (hx : ContDiffOn ℝ ∞ (fun p => (x p : EnergySpace X)) U) {ψ : P → ℂ → ℂ}
    (hψ : ContDiff ℝ ∞ fun q : P × ℂ => ψ q.1 q.2) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ e.1.target) (hs : ∀ p, ∀ z ∉ K, ψ p z = 0) :
    ContDiffOn ℝ ∞ (fun p => ∫ z in K, ψ p z * (x p).coeff e z) U := by
  have hslice : ∀ p, ContDiff ℝ ∞ (ψ p) := fun p =>
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have key : ∀ (φ : P → ℂ → ℂ) (hφ : ContDiff ℝ ∞ fun q : P × ℂ => φ q.1 q.2)
      (hs' : ∀ p, ∀ z ∉ K, φ p z = 0),
      ContDiffOn ℝ ∞ (fun p => (EnergyForm.of (chartForm_conj_mem e (ψ := φ p)
        (hφ.comp (contDiff_const.prodMk contDiff_id)) hK hKt (hs' p)) : EnergySpace X)) U :=
    fun φ hφ hs' => contDiffOn_energyForm hU
      (σ := fun p => chartForm e fun z => conj (φ p z)) _
      (isSmoothFamilyOn_chartForm_conj e hφ hK hKt hs')
  refine ((ofRealCLM.contDiff.comp_contDiffOn (hx.inner ℝ (key ψ hψ hs))).add
    ((ofRealCLM.contDiff.comp_contDiffOn (hx.inner ℝ (key (fun p z => -I * ψ p z)
      (contDiff_const.mul hψ) fun p z hz => by simp [hs p z hz]))).mul
        (contDiffOn_const (c := I)))).congr
        fun p _ => ?_
  exact setIntegral_mul_coeff_eq_inner e (hslice p) hK hKt (hs p) (x p)

/-- **The parts of closed forms are smooth curves in the energy space**, when they solve the
Beltrami equation for smooth data. -/
theorem contDiffOn_parts (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1) (hU : IsOpen U)
    {μ σ : P → atlas ℂ X → ℂ → ℂ} (hμ : ∀ p, IsCoefficient (μ p)) (hμs : IsSmoothFamilyOn μ U)
    (hb : ∀ p ∈ U, ∃ c < 1, 0 ≤ c ∧ ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ p e z‖ ≤ c)
    (hσ : ∀ p, σ p ∈ zeroOneForms X) (hσs : IsSmoothFamilyOn σ U)
    (w : P → smoothFunctions X × holomorphicOneForms X)
    (hw : ∀ p ∈ U, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
      μ p e z * (del (w p).1.1 e z + (N (w p).2).1 e z)) :
    ContDiffOn ℝ ∞ (fun p => (parts (w p) : EnergySpace X)) U ∧
      ContDiffOn ℝ ∞ (fun p => (otherPart N (w p) : EnergySpace X)) U := by
  have hx : ContDiffOn ℝ ∞ (fun p => (parts (w p) : EnergySpace X)) U := by
    intro p hp
    obtain ⟨c, hc1, hc, hbp⟩ := hb p hp
    have h := contDiffAt_solution hN
      ((contDiffOn_multiplication hU hμ hμs).contDiffAt (hU.mem_nhds hp))
      ((norm_multiplication_le (hμ p) hc hbp).trans_lt hc1)
      ((contDiffOn_energyForm hU hσ hσs).contDiffAt (hU.mem_nhds hp))
    refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hU.mem_nhds hp] with q hq
    obtain ⟨c, hc1, hc, hbq⟩ := hb q hq
    exact parts_eq_solution hN (hμ q) hc hc1 hbq (w q) (EnergyForm.of (hσ q)) (hw q hq)
  exact ⟨hx, ((reflection N).contDiff.comp_contDiffOn hx).congr
    fun p _ => (reflection_parts hN (w p)).symm⟩

/-- **Closed forms depend smoothly on the data of the Beltrami equation**: the integrals of both
parts against smooth families of test functions are smooth. -/
theorem contDiffOn_integral_parts (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1) (hU : IsOpen U)
    {μ σ : P → atlas ℂ X → ℂ → ℂ} (hμ : ∀ p, IsCoefficient (μ p)) (hμs : IsSmoothFamilyOn μ U)
    (hb : ∀ p ∈ U, ∃ c < 1, 0 ≤ c ∧ ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ p e z‖ ≤ c)
    (hσ : ∀ p, σ p ∈ zeroOneForms X) (hσs : IsSmoothFamilyOn σ U)
    (w : P → smoothFunctions X × holomorphicOneForms X)
    (hw : ∀ p ∈ U, σ p = fun e z => dbar (w p).1.1 e z + conj ((w p).2.1 e z) -
      μ p e z * (del (w p).1.1 e z + (N (w p).2).1 e z))
    (e : atlas ℂ X) {ψ : P → ℂ → ℂ} (hψ : ContDiff ℝ ∞ fun q : P × ℂ => ψ q.1 q.2) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.1.target) (hs : ∀ p, ∀ z ∉ K, ψ p z = 0) :
    ContDiffOn ℝ ∞ (fun p => ∫ z in K, ψ p z *
        (dbar (w p).1.1 e z + conj ((w p).2.1 e z))) U ∧
      ContDiffOn ℝ ∞ (fun p => ∫ z in K, ψ p z * (del (w p).1.1 e z + (N (w p).2).1 e z)) U := by
  obtain ⟨hx, hy⟩ := contDiffOn_parts hN hU hμ hμs hb hσ hσs w hw
  refine ⟨contDiffOn_setIntegral_mul_coeff hU e (x := fun p => parts (w p)) hx hψ hK hKt hs, ?_⟩
  refine (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_setIntegral_mul_coeff hU e (x := fun p => otherPart N (w p)) hy
      (ψ := fun p z => conj (ψ p z)) (conjCLE.toContinuousLinearMap.contDiff.comp hψ) hK hKt
      fun p z hz => by simp [hs p z hz])).congr fun p _ => ?_
  show _ = conj (∫ z in K, conj (ψ p z) * (otherPart N (w p)).coeff e z)
  rw [← integral_conj]
  refine setIntegral_congr_fun hK.measurableSet fun z _ => ?_
  simp

end

end FarTopology.Beltrami
