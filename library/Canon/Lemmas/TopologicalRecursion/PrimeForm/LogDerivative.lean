/-
The logarithmic derivative of a theta function on a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.TopologicalRecursion.MeromorphicForm
import Canon.Lemmas.TopologicalRecursion.PrimeForm.KernelPrimitive
import Canon.Lemmas.TopologicalRecursion.PrimeForm.PrincipalParts
import Canon.Lemmas.TopologicalRecursion.PrimeForm.Zeros

/-!
# The logarithmic derivative of a theta function and the Bergman kernel

Let `a` take the values of the Abel map, and let the theta function `ϑ[μ, ν]` vanish at `0`.  The
logarithmic derivative of `ϑ[μ, ν] (a p - a q)` with respect to `q` is a function of `p` whose only
pole is `q`: the other zeros of the theta function cancel.  So it is a primitive of the Bergman
kernel.

## Main results

* `TopologicalRecursion.sum_residue_logDeriv`: the residues of the logarithmic derivatives.
* `TopologicalRecursion.exists_logDeriv_eq`: the logarithmic derivative as a primitive of the
  Bergman kernel.
-/

noncomputable section

open Set Filter Metric StableMappingClass.Moduli
open RiemannSurface (thetaWithCharacteristic)
open FurtherTheory.RiemannRelations
open Checks.RiemannTheta (differentiable_thetaWithCharacteristic)
open scoped Topology Manifold Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {a : X → Fin g → ℂ} {μ ν w₀ : Fin g → ℂ}

/-- The derivative of a function of several variables along a vector. -/
theorem fderiv_apply_eq_sum (f : (Fin g → ℂ) → ℂ) (w c : Fin g → ℂ) :
    fderiv ℂ f w c = ∑ k, c k * fderiv ℂ f w (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single c, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- The coefficient of a multiple of a form. -/
theorem chartCoeff_mul (u θ : X → ℂ) (y : X) (z : ℂ) :
    chartCoeff (fun p => u p * θ p) y z = u ((chartAt ℂ y).symm z) * chartCoeff θ y z :=
  mul_assoc _ _ _

/-- An entire function of several variables along a holomorphic curve. -/
theorem analyticAt_comp_of_eventually {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {H : ℂ → Fin g → ℂ} {z₀ : ℂ} {h' : Fin g → ℂ → ℂ}
    (hH : ∀ᶠ z in 𝓝 z₀, ∀ k, HasDerivAt (fun z => H z k) (h' k z) z) (w₀ : Fin g → ℂ) :
    AnalyticAt ℂ (fun z => f (H z - w₀)) z₀ := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [hH] with z hz
  exact (hf _).comp z ((differentiableAt_pi.2 fun k => (hz k).differentiableAt).sub_const w₀)

/-- The derivatives of a theta function along vectors are entire. -/
theorem differentiable_fderiv_theta (hτ' : (τ.map Complex.im).PosDef) (μ ν c : Fin g → ℂ) :
    Differentiable ℂ fun w => fderiv ℂ (thetaWithCharacteristic τ μ ν) w c :=
  differentiableOn_univ.1 (differentiableOn_fderiv_apply isOpen_univ
    (differentiable_thetaWithCharacteristic hτ' μ ν).differentiableOn c)

/-- The periodic logarithmic derivative at a value of the Abel map, through a primitive. -/
theorem periodicLog_sub_eq (h : IsPeriodData A B η τ) {l w : Fin g → ℂ} (c : Fin g → ℂ)
    (hl : l - w ∈ periodLattice τ) (hw : thetaWithCharacteristic τ μ ν (w - w₀) ≠ 0) :
    periodicLog τ μ ν c (l - w₀) =
      fderiv ℂ (thetaWithCharacteristic τ μ ν) (w - w₀) c /
        thetaWithCharacteristic τ μ ν (w - w₀) + latticeForm τ c (w - w₀) := by
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  rw [show l - w₀ = w - w₀ + (l - w) by abel, periodicLog_add hτ hτ' c hl hw, periodicLog]

/-- **The residues** of the logarithmic derivatives along the coordinate vectors, times the
normalised forms. -/
theorem sum_residue_logDeriv (h : IsPeriodData A B η τ) {H : X → ℂ → Fin g → ℂ}
    (hH : ∀ y, ∀ᶠ z in 𝓝 (chartAt ℂ y y), (∀ k, HasDerivAt (fun z => H y z k)
      (chartCoeff (η k) y z) z) ∧ a ((chartAt ℂ y).symm z) - H y z ∈ periodLattice τ)
    {Z : Finset X} (hZ : ∀ y, y ∈ Z ↔ thetaWithCharacteristic τ μ ν (a y - w₀) = 0)
    (hne : ∀ y, ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), thetaWithCharacteristic τ μ ν (H y z - w₀) ≠ 0)
    (j l : Fin g) : ∑ y ∈ Z, residue (fun z =>
      fderiv ℂ (thetaWithCharacteristic τ μ ν) (H y z - w₀) (Pi.single j 1) /
        thetaWithCharacteristic τ μ ν (H y z - w₀) * chartCoeff (η l) y z) (chartAt ℂ y y) =
          if j = l then 1 else 0 := by
  classical
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  obtain ⟨K, hK⟩ := FurtherTheory.Marking.exists_isNormalised h.isMarking
  set L : X → Fin g → ℂ → ℂ := fun y k z =>
    fderiv ℂ (thetaWithCharacteristic τ μ ν) (H y z - w₀) (Pi.single k 1) /
      thetaWithCharacteristic τ μ ν (H y z - w₀)
  have hl : ∀ y, AnalyticAt ℂ (chartCoeff (η l) y) (chartAt ℂ y y) := h.holomorphic l
  have hf : ∀ y, AnalyticAt ℂ (fun z => thetaWithCharacteristic τ μ ν (H y z - w₀))
      (chartAt ℂ y y) := fun y => analyticAt_comp_of_eventually
    (differentiable_thetaWithCharacteristic hτ' μ ν) ((hH y).mono fun z hz => hz.1) w₀
  have hN : ∀ y k, AnalyticAt ℂ (fun z => fderiv ℂ (thetaWithCharacteristic τ μ ν) (H y z - w₀)
      (Pi.single k 1)) (chartAt ℂ y y) := fun y k => analyticAt_comp_of_eventually
    (differentiable_fderiv_theta hτ' μ ν _) ((hH y).mono fun z hz => hz.1) w₀
  have hL : ∀ y k, MeromorphicAt (fun z => L y k z * chartCoeff (η l) y z) (chartAt ℂ y y) :=
    fun y k => ((hN y k).meromorphicAt.fun_div (hf y).meromorphicAt).fun_mul (hl y).meromorphicAt
  have hs : ∀ y : X, (chartAt ℂ y).symm (chartAt ℂ y y) = y := fun y =>
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have hLZ : ∀ y ∉ Z, ∀ k, residue (fun z => L y k z * chartCoeff (η l) y z) (chartAt ℂ y y) = 0 :=
    fun y hy k => by
      refine residue_eq_zero_of_analyticAt
        (((hN y k).fun_div (hf y) fun h0 => hy ?_).fun_mul (hl y))
      have h1 := (hH y).self_of_nhds.2
      rw [hs] at h1
      rw [hZ, ← sub_add_cancel (a y) (H y (chartAt ℂ y y)), add_comm, add_sub_right_comm]
      exact (thetaWithCharacteristic_add_eq_zero_iff hτ h1 _).2 h0
  have key : ∀ s ∉ Z, ∑ k, η k s * ∑ y ∈ Z, residue (fun z => L y k z * chartCoeff (η l) y z)
      (chartAt ℂ y y) = η l s := fun s hsZ => by
    obtain ⟨v, hv, hvs⟩ := exists_primitive_bergman h hK s
    set G : X → ℂ := fun p => (periodicLog τ μ ν (fun k => η k s) (a p - w₀) + v p) * η l p
    set b : X → ℂ → ℂ := fun y z => v ((chartAt ℂ y).symm z) +
      latticeForm τ (fun k => η k s) (H y z - w₀)
    have hG : ∀ y, ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), chartCoeff G y z =
        ∑ k, η k s * (L y k z * chartCoeff (η l) y z) + b y z * chartCoeff (η l) y z := fun y => by
      filter_upwards [hne y, mem_nhdsWithin_of_mem_nhds (hH y)] with z hz hz'
      rw [chartCoeff_mul, periodicLog_sub_eq h _ hz'.2 hz, fderiv_apply_eq_sum, Finset.sum_div,
        add_assoc, add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · rw [mul_div_assoc, mul_assoc]
      · rw [add_comm]
    have hsum : ∀ y, _root_.MeromorphicAt
        (fun z => ∑ k, η k s * (L y k z * chartCoeff (η l) y z)) (chartAt ℂ y y) := fun y =>
      MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const _ _).fun_mul (hL y k)
    have hres : ∀ y, residue (fun z => ∑ k, η k s * (L y k z * chartCoeff (η l) y z))
        (chartAt ℂ y y) = ∑ k, η k s *
          residue (fun z => L y k z * chartCoeff (η l) y z) (chartAt ℂ y y) := fun y => by
      rw [residue_sum _ fun k _ => (MeromorphicAt.const _ _).fun_mul (hL y k)]
      exact Finset.sum_congr rfl fun k _ => residue_const_mul (hL y k) _
    have hb : ∀ y ≠ s, AnalyticAt ℂ (b y) (chartAt ℂ y y) := fun y hy => by
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      have h1 := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
      rw [ContinuousAt, hs] at h1
      filter_upwards [hH y, (chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y),
        h1.eventually (isOpen_ne.mem_nhds hy)] with z hz hzt hzs
      exact (hv y (fun k z => H y z k - w₀ k) z hzt hzs fun k =>
        (hz.1 k).sub_const _).differentiableAt
    obtain ⟨F, hF, hbF⟩ := hvs (fun k z => H s z k - w₀ k) ((hH s).mono fun z hz k =>
      (hz.1 k).sub_const _)
    have hbs : ∀ᶠ z in 𝓝[≠] (chartAt ℂ s s), b s z * chartCoeff (η l) s z =
        -(chartCoeff (η l) s z / (z - chartAt ℂ s s)) + F z * chartCoeff (η l) s z := by
      filter_upwards [hbF] with z hz
      refine (congrArg (· * _) hz).trans ?_
      ring
    have hself : chartCoeff (η l) s (chartAt ℂ s s) = η l s :=
      (formOf_eq_chartCoeff _ (mem_chart_target ℂ s)).symm.trans (formOf_self _ _)
    have hp := hasCircleResidue_simplePole (hl s)
      (f := fun z => chartCoeff (η l) s z / (z - chartAt ℂ s s)) (.of_forall fun z => rfl)
    have hbr := ((hp.const_mul (-1)).add (hasCircleResidue_analytic (hF.fun_mul (hl s)))).congr
      (g := fun z => b s z * chartCoeff (η l) s z) (by
        filter_upwards [hbs] with z hz
        rw [hz, neg_one_mul])
    have hbm : ∀ y, _root_.MeromorphicAt (fun z => b y z * chartCoeff (η l) y z) (chartAt ℂ y y) :=
      fun y => by
        obtain rfl | hy := eq_or_ne y s
        · have h1 : AnalyticAt ℂ (fun z => z - chartAt ℂ y y) (chartAt ℂ y y) := by fun_prop
          exact (((hl y).meromorphicAt.fun_div h1.meromorphicAt).fun_neg.fun_add
            (hF.fun_mul (hl y)).meromorphicAt).congr (hbs.mono fun z hz => hz.symm)
        · exact ((hb y hy).fun_mul (hl y)).meromorphicAt
    have hG' : IsMeromorphicForm G := fun y =>
      ((hsum y).fun_add (hbm y)).congr ((hG y).mono fun z hz => hz.symm)
    have hGr : ∀ y, residue (chartCoeff G y) (chartAt ℂ y y) =
        ∑ k, η k s * residue (fun z => L y k z * chartCoeff (η l) y z) (chartAt ℂ y y) +
          residue (fun z => b y z * chartCoeff (η l) y z) (chartAt ℂ y y) := fun y => by
      rw [residue_congr (hG y), residue_add (hsum y) (hbm y), hres]
    have hGr' : ∀ y ≠ s, residue (chartCoeff G y) (chartAt ℂ y y) =
        ∑ k, η k s * residue (fun z => L y k z * chartCoeff (η l) y z) (chartAt ℂ y y) :=
      fun y hy => by
        rw [hGr, residue_eq_zero_of_analyticAt ((hb y hy).fun_mul (hl y)), add_zero]
    have h1 := hG'.sum_residue_chartCoeff (F := insert s Z) fun y hy => by
      rw [Finset.mem_insert, not_or] at hy
      exact (hGr' y hy.1).trans (Finset.sum_eq_zero fun k _ => by rw [hLZ y hy.2, mul_zero])
    have h2 : residue (chartCoeff G s) (chartAt ℂ s s) = -η l s := by
      rw [hGr, hbr.residue_eq, hself, Finset.sum_eq_zero fun k _ => by rw [hLZ s hsZ, mul_zero]]
      ring
    have h3 := (Finset.sum_insert hsZ).symm.trans h1
    have h4 := (congrArg₂ (· + ·) h2 (Finset.sum_congr rfl fun y hy =>
      hGr' y (ne_of_mem_of_not_mem hy hsZ))).symm.trans h3
    rw [neg_add_eq_zero, Finset.sum_comm] at h4
    rw [h4]
    exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  obtain ⟨o⟩ : Nonempty X := inferInstance
  obtain ⟨z, hz, hz'⟩ := ((hne o).and (mem_nhdsWithin_of_mem_nhds (hH o))).exists
  have hp : (chartAt ℂ o).symm z ∉ Z := fun h1 => hz (by
    rw [hZ, ← sub_add_cancel (a _) (H o z), add_comm, add_sub_right_comm] at h1
    exact (thetaWithCharacteristic_add_eq_zero_iff hτ hz'.2 _).1 h1)
  set T : Fin g → ℂ := fun k =>
    ∑ y ∈ Z, residue (fun z => L y k z * chartCoeff (η l) y z) (chartAt ℂ y y)
  have h1 : ∑ k, (T k - if k = l then 1 else 0) • η k = 0 :=
    eq_zero_of_eventually_eq_zero (FurtherTheory.Marking.isHolomorphicForm_sum h.holomorphic _)
      (p := (chartAt ℂ o).symm z) (by
        filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hp] with s hs
        have h2 := key s hs
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [sub_eq_zero, ← h2]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hA := (FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking).isSimpleLoop_A j
  have h2 := FurtherTheory.Marking.integralAlong_sum h.holomorphic
    (fun k => T k - if k = l then 1 else 0) hA.contMDiff
  rw [h1] at h2
  simp only [h.periodA, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h2
  refine sub_eq_zero.1 (h2.symm.trans ?_)
  simp [integralAlong]

/-- **Removable singularities.** A function on the surface that is analytic off isolated points, and
near these up to the value there, is constant. -/
theorem exists_forall_eq_const {G : X → ℂ} {F : X → ℂ → ℂ}
    (hF : ∀ y, AnalyticAt ℂ (F y) (chartAt ℂ y y))
    (hGF : ∀ y, ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), G ((chartAt ℂ y).symm z) = F y z) :
    ∃ C, ∀ y, F y (chartAt ℂ y y) = C := by
  have hs : ∀ y : X, (chartAt ℂ y).symm (chartAt ℂ y y) = y := fun y =>
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have hlim : ∀ y, Tendsto G (𝓝[≠] y) (𝓝 (F y (chartAt ℂ y y))) := fun y => by
    have h1 := ((hF y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((hGF y).mono fun z hz => hz.symm)
    refine (h1.comp (tendsto_nhdsNE _ (mem_chart_source ℂ y))).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))] with p hp
    exact congrArg G ((chartAt ℂ y).left_inv hp)
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y => F y (chartAt ℂ y y) := fun y => by
    refine mdifferentiableAt_of_comp_symm ((hF y).differentiableAt.congr_of_eventuallyEq ?_)
    have h1 := eventually_nhdsNE_eventually_nhds_iff.2 (hGF y)
    filter_upwards [eventually_nhdsWithin_iff.1 h1, (hF y).eventually_analyticAt,
      (chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y)] with z hz hzF hzt
    by_cases hzy : z = chartAt ℂ y y
    · simp only [Function.comp_apply, hzy, hs]
    · refine tendsto_nhds_unique ((hlim _).comp (tendsto_nhdsNE (chartAt ℂ y).symm hzt)) ?_
      refine (hzF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      exact mem_nhdsWithin_of_mem_nhds ((hz hzy).mono fun w hw => hw.symm)
  obtain ⟨C, hC⟩ := hd.exists_eq_const_of_compactSpace
  exact ⟨C, fun y => congrFun hC y⟩

/-- **The logarithmic derivative** of `ϑ[μ, ν] (a p - a q)` with respect to `q` is a primitive of
the Bergman kernel, as a function of `p`. -/
theorem exists_logDeriv_eq (h : IsPeriodData A B η τ) (ha : IsAbelMap η τ a) {K : X → X → ℂ}
    (hK : IsNormalised h.isMarking K) (h0 : thetaWithCharacteristic τ μ ν 0 = 0) {q : X}
    (hq : ∃ p, thetaWithCharacteristic τ μ ν (a p - a q) ≠ 0) : ∃ v : X → ℂ,
      (∀ p, thetaWithCharacteristic τ μ ν (a p - a q) ≠ 0 →
        periodicLog τ μ ν (fun k => η k q) (a p - a q) = v p) ∧
      ∀ (y : X) (H : Fin g → ℂ → ℂ), ∀ z ∈ (chartAt ℂ y).target, (chartAt ℂ y).symm z ≠ q →
        (∀ k, HasDerivAt (H k) (chartCoeff (η k) y z) z) →
          HasDerivAt (fun w => v ((chartAt ℂ y).symm w) -
            latticeForm τ (fun k => η k q) fun k => H k w) (-chartCoeff (K q) y z) z := by
  classical
  obtain ⟨hτ, hτ'⟩ := FurtherTheory.Marking.isSymm_and_posDef h
  obtain ⟨v, hv, hvq⟩ := exists_primitive_bergman h hK q
  have hs : ∀ y : X, (chartAt ℂ y).symm (chartAt ℂ y y) = y := fun y =>
    (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
  have ha' := ha
  choose H' hH' using ha'
  set H : X → ℂ → Fin g → ℂ := fun y z k => H' y k z
  have hH : ∀ y, ∀ᶠ z in 𝓝 (chartAt ℂ y y), (∀ k, HasDerivAt (fun z => H y z k)
      (chartCoeff (η k) y z) z) ∧ a ((chartAt ℂ y).symm z) - H y z ∈ periodLattice τ := hH'
  have hTH : ∀ {l w : Fin g → ℂ}, l - w ∈ periodLattice τ →
      (thetaWithCharacteristic τ μ ν (l - a q) = 0 ↔
        thetaWithCharacteristic τ μ ν (w - a q) = 0) := fun {l w} hl => by
    rw [← thetaWithCharacteristic_add_eq_zero_iff hτ hl (w - a q)]
    refine Eq.congr (congrArg _ ?_) rfl
    abel
  set Z : Finset X := (ha.finite_zeros hτ hτ' hq).toFinset
  have hZ : ∀ y, y ∈ Z ↔ thetaWithCharacteristic τ μ ν (a y - a q) = 0 := fun y =>
    Set.Finite.mem_toFinset _
  have hne : ∀ y, ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y),
      thetaWithCharacteristic τ μ ν (H y z - a q) ≠ 0 := fun y => by
    filter_upwards [ha.eventually_ne hτ hτ' hq y, mem_nhdsWithin_of_mem_nhds (hH y)]
      with z hz hz' hz0
    exact hz ((hTH hz'.2).2 hz0)
  have hqZ : q ∈ Z := (hZ q).2 (by rw [sub_self, h0])
  have hHz : ∀ y, a y - H y (chartAt ℂ y y) ∈ periodLattice τ := fun y => by
    have h1 := (hH y).self_of_nhds.2
    rwa [hs] at h1
  set b : X → ℂ → ℂ := fun y z => v ((chartAt ℂ y).symm z) +
    latticeForm τ (fun k => η k q) (H y z - a q)
  have hb : ∀ y ≠ q, AnalyticAt ℂ (b y) (chartAt ℂ y y) := fun y hy => by
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    have h1 := (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
    rw [ContinuousAt, hs] at h1
    filter_upwards [hH y, (chartAt ℂ y).open_target.mem_nhds (mem_chart_target ℂ y),
      h1.eventually (isOpen_ne.mem_nhds hy)] with z hz hzt hzs
    exact (hv y (fun k z => H y z k - a q k) z hzt hzs fun k =>
      (hz.1 k).sub_const _).differentiableAt
  set L : X → ℂ → ℂ := fun y z =>
    fderiv ℂ (thetaWithCharacteristic τ μ ν) (H y z - a q) (fun k => η k q) /
      thetaWithCharacteristic τ μ ν (H y z - a q)
  set G : X → ℂ := fun p => periodicLog τ μ ν (fun k => η k q) (a p - a q) + v p
  have hG : ∀ y z, a ((chartAt ℂ y).symm z) - H y z ∈ periodLattice τ →
      thetaWithCharacteristic τ μ ν (H y z - a q) ≠ 0 →
        G ((chartAt ℂ y).symm z) = L y z + b y z := fun y z hz hz' => by
    refine (congrArg (· + _) (periodicLog_sub_eq h _ hz hz')).trans ?_
    rw [add_assoc, add_comm (latticeForm _ _ _)]
  have hf : ∀ y, AnalyticAt ℂ (fun z => thetaWithCharacteristic τ μ ν (H y z - a q))
      (chartAt ℂ y y) := fun y => analyticAt_comp_of_eventually
    (differentiable_thetaWithCharacteristic hτ' μ ν) ((hH y).mono fun z hz => hz.1) (a q)
  have hN : ∀ y c, AnalyticAt ℂ (fun z => fderiv ℂ (thetaWithCharacteristic τ μ ν) (H y z - a q) c)
      (chartAt ℂ y y) := fun y c => analyticAt_comp_of_eventually
    (differentiable_fderiv_theta hτ' μ ν _) ((hH y).mono fun z hz => hz.1) (a q)
  have hd : ∀ y, ∀ᶠ z in 𝓝 (chartAt ℂ y y),
      deriv (fun z => thetaWithCharacteristic τ μ ν (H y z - a q)) z =
        ∑ k, fderiv ℂ (thetaWithCharacteristic τ μ ν) (H y z - a q) (Pi.single k 1) *
          chartCoeff (η k) y z := fun y => by
    filter_upwards [hH y] with z hz
    have h1 : HasDerivAt (fun z => H y z - a q) (fun k => chartCoeff (η k) y z) z :=
      hasDerivAt_pi.2 fun k => (hz.1 k).sub_const _
    have h2 := (differentiable_thetaWithCharacteristic hτ' μ ν
      (H y z - a q)).hasFDerivAt.comp_hasDerivAt z h1
    refine h2.deriv.trans ((fderiv_apply_eq_sum _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hF : ∀ y, ∃ F, AnalyticAt ℂ F (chartAt ℂ y y) ∧
      (∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), G ((chartAt ℂ y).symm z) = F z) ∧
        (y ∉ Z → F (chartAt ℂ y y) = G y) := fun y => by
    have hGe : ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y), G ((chartAt ℂ y).symm z) = L y z + b y z := by
      filter_upwards [hne y, mem_nhdsWithin_of_mem_nhds (hH y)] with z hz hz'
      exact hG y z hz'.2 hz
    by_cases hy : y ∈ Z
    · obtain ⟨u, hu, hLu⟩ := exists_analyticAt_of_sum_residue (p := fun y => chartAt ℂ y y)
        (fun y _ => hf y) (fun y _ => hne y) (fun y _ k => hN y (Pi.single k 1))
        (fun y _ k => h.holomorphic k y) (fun y _ => hd y)
        (fun j l => sum_residue_logDeriv h hH hZ hne j l) hqZ
        ((hTH (hHz q)).1 ((hZ q).1 hqZ)) hy
      have hLu' : ∀ᶠ z in 𝓝[≠] (chartAt ℂ y y),
          L y z = (if y = q then (z - chartAt ℂ y y)⁻¹ else 0) + u z := by
        filter_upwards [hLu] with z hz
        rw [← hz]
        refine congrArg (· / _) ((fderiv_apply_eq_sum _ _ _).trans ?_)
        refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
        exact (formOf_self _ _).symm.trans (formOf_eq_chartCoeff _ (mem_chart_target ℂ q))
      obtain rfl | hyq := eq_or_ne y q
      · obtain ⟨F, hF, hbF⟩ := hvq (fun k z => H y z k - a y k) ((hH y).mono fun z hz k =>
          (hz.1 k).sub_const _)
        refine ⟨fun z => u z + F z, hu.fun_add hF, ?_, fun h1 => (h1 hy).elim⟩
        filter_upwards [hGe, hLu', hbF] with z h1 h2 h3
        rw [h1, h2, if_pos rfl]
        refine (congrArg (_ + ·) h3).trans ?_
        ring
      · refine ⟨fun z => u z + b y z, hu.fun_add (hb y hyq), ?_, fun h1 => (h1 hy).elim⟩
        filter_upwards [hGe, hLu'] with z h1 h2
        rw [h1, h2, if_neg hyq, zero_add]
    · have h1 : thetaWithCharacteristic τ μ ν (H y (chartAt ℂ y y) - a q) ≠ 0 := fun h1 =>
        hy ((hZ y).2 ((hTH (hHz y)).2 h1))
      refine ⟨fun z => L y z + b y z, ((hN y _).fun_div (hf y) h1).fun_add
        (hb y fun h2 => hy (h2 ▸ hqZ)), hGe, fun _ => ?_⟩
      have h2 := hG y _ ((hH y).self_of_nhds.2) h1
      rw [hs] at h2
      exact h2.symm
  choose F hFa hFG hFZ using hF
  obtain ⟨C, hC⟩ := exists_forall_eq_const hFa hFG
  refine ⟨fun p => C - v p, fun p hp => ?_, fun y H z hz hzq hH => ?_⟩
  · rw [← hC p, hFZ p fun h1 => hp ((hZ p).1 h1)]
    exact (add_sub_cancel_right _ _).symm
  · refine ((hv y H z hz hzq hH).const_sub C).congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact sub_sub _ _ _

end TopologicalRecursion

end
