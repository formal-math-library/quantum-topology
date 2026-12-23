/-
The closure of the range of the operator `∂̄` on a compact Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# The closure of the range of `∂̄`

A functional on smooth `(0, 1)` forms which is bounded by the energy and kills every `∂̄u` is, by
Weyl's lemma in the charts, the pairing with a holomorphic form. By the theorem of Hahn and Banach
a form pairing to zero with all holomorphic forms is therefore a limit of `∂̄u` in energy.

## Main results

* `exists_eq_formPairing`.
* `exists_seq_tendsto_formEnergy`.
-/

namespace StableMappingClass.Moduli

open Complex MeasureTheory Set Filter RiemannSurface
open scoped Topology ContDiff ComplexConjugate Manifold InnerProductSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- In a chart a functional bounded by the energy which kills every `∂̄u` is the integral against
a holomorphic function. -/
private theorem exists_coeff {Λ : zeroOneForms X →ₗ[ℂ] ℂ} {K : ℝ}
    (hK : ∀ τ, ‖Λ τ‖ ≤ K * Real.sqrt (formEnergy (τ : atlas ℂ X → ℂ → ℂ)))
    (h0 : ∀ u (hu : IsSmoothFunction (X := X) u), Λ ⟨dbar u, dbar_mem hu⟩ = 0) (e : atlas ℂ X) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k e.1.target ∧ EqOn k 0 e.1.targetᶜ ∧
      ∀ φ (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ e.1.target),
        Λ ⟨chartForm e φ, chartForm_mem e hφ hc hs⟩ = ∫ z, k z * φ z := by
  let M : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {φ | φ ∈ testFunctions ∧ tsupport φ ⊆ e.1.target}
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1,
        (tsupport_add a b).trans (union_subset ha.2 hb.2)⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      smul_mem' := fun c φ hφ => ⟨Submodule.smul_mem _ c hφ.1,
        (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2⟩ }
  have hmem : ∀ φ : M, MemLp (φ : ℂ → ℂ) 2 volume := fun φ =>
    φ.2.1.1.continuous.memLp_of_hasCompactSupport φ.2.1.2
  let P : M →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun := fun φ => (hmem φ).toLp _
      map_add' := fun φ ψ => by rw [← MemLp.toLp_add]; rfl
      map_smul' := fun c φ => by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl }
  let L : M →ₗ[ℂ] ℂ :=
    { toFun := fun φ => Λ ⟨chartForm e φ.1, chartForm_mem e φ.2.1.1 φ.2.1.2 φ.2.2⟩
      map_add' := fun φ ψ => by
        rw [← map_add]
        exact congrArg Λ (Subtype.ext (chartForm_add e _ _))
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg Λ (Subtype.ext (chartForm_smul e c _)) }
  have hbound : ∀ φ, ‖L φ‖ ≤ K * ‖P φ‖ := fun φ => by
    refine (hK _).trans_eq (congrArg (K * ·) ?_)
    rw [← Real.sqrt_sq (norm_nonneg (P φ))]
    congr 1
    simp only [formEnergy_chartForm e φ.2.1.1 φ.2.1.2 φ.2.2]
    rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, RCLike.re_to_complex, ← reCLM_apply,
      ← reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [(hmem φ).coeFn_toLp] with z hz
    simp [P, hz, ← ofReal_pow, normSq_eq_norm_sq]
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq _ (L.compLeftInverse P)
  set g := (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure ℂ))).symm G with hg
  set T : ℂ → ℂ := fun z => conj (g z) with hT
  have hrep : ∀ φ : M, L φ = ∫ z, T z * φ.1 z := fun φ => by
    have h1 := hG ⟨P φ, LinearMap.mem_range_self P φ⟩
    rw [LinearMap.compLeftInverse_apply_of_bdd L P ⟨K, hbound⟩ φ (P φ) rfl] at h1
    rw [← h1, ← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem φ).coeFn_toLp] with z hz
    simp [P, hz, T, g, RCLike.inner_apply, mul_comm]
  have hT2 : MemLp T 2 volume := (conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (Lp.memLp g)
  obtain ⟨k, hkd, hk⟩ := exists_differentiableOn_ae_eq e.1.open_target
    ((hT2.locallyIntegrable one_le_two).locallyIntegrableOn _) fun ψ hψ hψc hψs => by
      have hw : wirtingerBar ψ ∈ M := ⟨⟨(contDiff_wirtinger hψ).2,
        (hasCompactSupport_wirtinger hψc).2⟩, (closure_minimal (fun z hz => by_contra fun h =>
          Function.mem_support.1 hz (wirtinger_of_notMem_tsupport h).2) (isClosed_tsupport ψ)).trans
            hψs⟩
      rw [← hrep ⟨_, hw⟩, ← h0 _ (isSmoothFunction_indicator e hψ hψc hψs).1]
      exact congrArg Λ (Subtype.ext (dbar_indicator_eq e hψ hψc hψs).symm)
  refine ⟨e.1.target.indicator k, hkd.congr fun z hz => indicator_of_mem hz _,
    fun z hz => indicator_of_notMem hz _, fun φ hφ hc hs => ?_⟩
  refine (hrep ⟨φ, ⟨hφ, hc⟩, hs⟩).trans (integral_congr_ae ?_)
  filter_upwards [(ae_restrict_iff' e.1.open_target.measurableSet).1 hk] with z hz
  by_cases h : z ∈ e.1.target
  · rw [indicator_of_mem h, hz h]
  · simp [image_eq_zero_of_notMem_tsupport fun hm => h (hs hm)]

/-- A functional bounded by the energy which kills every `∂̄u` is the pairing with a holomorphic
form. -/
theorem exists_eq_formPairing {Λ : zeroOneForms X →ₗ[ℂ] ℂ} {K : ℝ}
    (hK : ∀ τ, ‖Λ τ‖ ≤ K * Real.sqrt (formEnergy (τ : atlas ℂ X → ℂ → ℂ)))
    (h0 : ∀ u (hu : IsSmoothFunction (X := X) u), Λ ⟨dbar u, dbar_mem hu⟩ = 0) :
    ∃ θ ∈ holomorphicOneForms X,
      ∀ τ : zeroOneForms X, Λ τ = formPairing (τ : atlas ℂ X → ℂ → ℂ) θ := by
  choose θ hθd hθz hθ using exists_coeff hK h0
  have hsupp : ∀ (e : atlas ℂ X) (τ : zeroOneForms X) (L : Set X), IsCompact L → L ⊆ e.1.source →
      (∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, e'.1.symm z ∉ L → τ.1 e' z = 0) →
      Λ τ = ∫ z, θ e z * τ.1 e z := fun e τ L hL hLe hzero => by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := chartForm_eq e τ.2 hL hLe hzero
    rw [← hθ e _ h1 h2 h3]
    exact congrArg Λ (Subtype.ext h4.symm)
  have htrans : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
    intro e e'
    set w := e'.1.symm.trans e.1 with hw
    have hws : w.source ⊆ e'.1.target := fun z hz => hz.1
    have hwt : w.target ⊆ e.1.target := fun z hz => hz.1
    have hwd : ∀ z ∈ w.source, DifferentiableAt ℂ w z := fun z hz =>
      differentiableAt_transition e e' hz
    set h : ℂ → ℂ := fun z => θ e (w z) * deriv w z - θ e' z with hh
    have hcont : ContinuousOn h w.source :=
      (((hθd e).continuousOn.comp w.continuousOn fun z hz => hwt (w.map_source hz)).mul
        ((differentiableOn_transition e e').deriv w.open_source).continuousOn).sub
        ((hθd e').continuousOn.mono hws)
    have hzero := w.open_source.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, ℂ)
      (hcont.locallyIntegrableOn (μ := volume) w.open_source.measurableSet) fun t htd htc hts => ?_
    · intro z hz
      exact (sub_eq_zero.1 (Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℂ))
        ((ae_restrict_iff' w.open_source.measurableSet).2 hzero) w.open_source hcont
        continuousOn_const hz)).symm
    set φ : ℂ → ℂ := fun z => (t z : ℂ) with hφ
    have hφd : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp htd.contDiff
    have hφc : HasCompactSupport φ := htc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
    have hφs : tsupport φ ⊆ w.source := by
      refine (closure_mono fun z hz => ?_).trans hts
      simpa [φ] using hz
    set τ : zeroOneForms X := ⟨_, chartForm_mem e' hφd hφc (hφs.trans hws)⟩ with hτ
    set L := e'.1.symm '' tsupport φ with hL
    have hLe : L ⊆ e.1.source := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hφs hy).2
    have hvan : ∀ (e'' : atlas ℂ X), ∀ z ∈ e''.1.target, e''.1.symm z ∉ L → τ.1 e'' z = 0 :=
      fun e'' z _ hz => chartForm_eq_zero_of_notMem e' e'' hz
    have h2 := hsupp e τ L
      (hφc.isCompact.image_of_continuousOn (e'.1.continuousOn_symm.mono (hφs.trans hws))) hLe hvan
    rw [show Λ τ = ∫ z, θ e' z * φ z from hθ e' φ hφd hφc (hφs.trans hws),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := w.source)
        (f := fun z => θ e' z * φ z) (fun z hz => by
          simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hφs hm)]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := w.target)
        (f := fun z => θ e z * τ.1 e z) (fun z hz => ?_),
      ← w.image_source_eq_target, integral_image_eq_integral_abs_det_fderiv_smul volume
        w.open_source.measurableSet
        (fun z hz => ((hwd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) w.injOn] at h2
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := w.source) (fun z hz => by
        simp [show t z = 0 from image_eq_zero_of_notMem_tsupport fun hm => hz (hts hm)])]
      have hi : ∀ f : ℂ → ℂ, ContinuousOn f w.source →
          IntegrableOn (fun z => f z * φ z) w.source := fun f hf =>
        (integrable_mul_of_tsupport_subset w.open_source hf hφd.continuous hφc hφs).integrableOn
      have hval : ∀ z ∈ w.source, |(fderiv ℝ w z).det| • (θ e (w z) * τ.1 e (w z)) =
          θ e (w z) * deriv w z * φ z := fun z hz => by
        have hτz : φ z = τ.1 e (w z) * conj (deriv w z) := by
          rw [← (τ.2 e e').2.2 z hz]
          exact (congrFun (chartForm_self e' (hφs.trans hws)) z).symm
        rw [det_fderiv, (wirtinger_of_differentiableAt (hwd z hz)).1,
          (wirtinger_of_differentiableAt (hwd z hz)).2, map_zero, sub_zero,
          abs_of_nonneg (normSq_nonneg _), Complex.real_smul, normSq_eq_conj_mul_self, hτz]
        ring
      rw [setIntegral_congr_fun w.open_source.measurableSet hval] at h2
      calc ∫ z in w.source, t z • h z
          = ∫ z in w.source, (θ e (w z) * deriv w z * φ z - θ e' z * φ z) :=
            setIntegral_congr_fun w.open_source.measurableSet fun z _ => by
              simp only [h, φ, Complex.real_smul]
              ring
        _ = 0 := by
            rw [integral_sub (hi (fun z => θ e (w z) * deriv w z) (((hθd e).continuousOn.comp
                w.continuousOn fun z hz =>
                hwt (w.map_source hz)).mul
              ((differentiableOn_transition e e').deriv w.open_source).continuousOn))
              (hi (θ e') ((hθd e').continuousOn.mono hws)), h2, sub_self]
    · by_cases ht : z ∈ e.1.target
      · rw [hvan e z ht fun ⟨y, hy, hyz⟩ => hz ?_, mul_zero]
        exact ⟨ht, by simpa [← hyz] using e'.1.map_target (hws (hφs hy))⟩
      · rw [(τ.2 e e).2.1 ht, Pi.zero_apply, mul_zero]
  refine ⟨θ, fun e e' => ⟨hθd e, hθz e, htrans e e'⟩, fun τ => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  set pj : Fin C.num → zeroOneForms X := fun j => ⟨_, mul_mem_zeroOneForms (C.smooth j) τ.2⟩
  have hsum : τ = ∑ j, pj j := by
    refine Subtype.ext (funext fun e => funext fun z => ?_)
    simp [pj, Finset.sum_apply, ← Finset.sum_mul, C.sum_eq_one]
  rw [formPairing, hC, Cutoffs.integral, hsum, map_sum, ← hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsupp (C.chart j) (pj j) (tsupport (C.fn j)) (isClosed_tsupport _).isCompact
    (C.tsupport_subset j) (fun e z _ hz => by simp [pj, image_eq_zero_of_notMem_tsupport hz]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (C.chart j).1.target)
      (fun z hz => by simp [hθz (C.chart j) hz])]
  exact setIntegral_congr_fun (C.chart j).1.open_target.measurableSet fun z _ => by
    simp only [pj]
    ring

/-- A form pairing to zero with the holomorphic forms is a limit of `∂̄u` in energy. -/
theorem exists_seq_tendsto_formEnergy {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hperp : ∀ θ ∈ holomorphicOneForms X, formPairing σ θ = 0) :
    ∃ u : ℕ → X → ℂ, (∀ n, IsSmoothFunction (u n)) ∧
      Tendsto (fun n => formEnergy (dbar (u n) - σ)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  choose t ht0 ht using C.nonneg
  have htc : ∀ j, Continuous fun x => (Real.sqrt (t j x) : ℂ) := fun j => by
    have h := continuous_re.comp (C.smooth j).continuous
    simp only [Function.comp_def, ht, ofReal_re] at h
    exact continuous_ofReal.comp h.sqrt
  set piece : Fin C.num → (atlas ℂ X → ℂ → ℂ) → ℂ → ℂ := fun j τ =>
    (C.chart j).1.target.indicator fun z =>
      (Real.sqrt (t j ((C.chart j).1.symm z)) : ℂ) * τ (C.chart j) z with hpiece
  have hint : ∀ j (τ : zeroOneForms X), IntegrableOn
      (fun z => ‖(Real.sqrt (t j ((C.chart j).1.symm z)) : ℂ) * τ.1 (C.chart j) z‖ ^ 2)
      (C.chart j).1.target := fun j τ => by
    have h := (integrableOn_mul_density (isDensity_normSq_of_mem τ.2) (C.smooth j).continuous
      (C.chart j) (C.tsupport_subset j)).re
    simpa [IntegrableOn, ht, mul_pow, ← ofReal_pow, Real.sq_sqrt (ht0 j _), normSq_eq_norm_sq,
      abs_of_nonneg, Real.sqrt_nonneg] using h
  have hmem : ∀ j (τ : zeroOneForms X), MemLp (piece j τ.1) 2 volume := fun j τ => by
    rw [hpiece, memLp_indicator_iff_restrict (C.chart j).1.open_target.measurableSet,
      memLp_two_iff_integrable_sq_norm]
    · exact hint j τ
    · exact (((htc j).comp_continuousOn (C.chart j).1.continuousOn_symm).mul
        (τ.2 (C.chart j) (C.chart j)).1.continuousOn).aestronglyMeasurable
        (C.chart j).1.open_target.measurableSet
  let ι : zeroOneForms X →ₗ[ℂ] Fin C.num → Lp ℂ 2 (volume : Measure ℂ) :=
    { toFun := fun τ j => (hmem j τ).toLp _
      map_add' := fun τ τ' => funext fun j => by
        rw [Pi.add_apply, ← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ (C.chart j).1.target <;> simp [hpiece, hz, mul_add]
      map_smul' := fun c τ => funext fun j => by
        rw [Pi.smul_apply, RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ (C.chart j).1.target <;> simp [hpiece, hz, mul_left_comm] }
  have hι : ∀ τ : zeroOneForms X, formEnergy τ.1 = ∑ j, ‖ι τ j‖ ^ 2 := fun τ => by
    simp only [formEnergy, hC, Cutoffs.integral, re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← @inner_self_eq_norm_sq ℂ, L2.inner_def, RCLike.re_to_complex, ← reCLM_apply,
      ← reCLM.integral_comp_comm (integrableOn_mul_density (isDensity_normSq_of_mem τ.2)
        (C.smooth j).continuous (C.chart j) (C.tsupport_subset j)),
      ← reCLM_apply, ← reCLM.integral_comp_comm (L2.integrable_inner _ _),
      ← integral_indicator (C.chart j).1.open_target.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [(hmem j τ).coeFn_toLp] with z hz
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, hz]
    by_cases h : z ∈ (C.chart j).1.target
    · simp only [hpiece, indicator_of_mem h, mul_conj, ofReal_re, normSq_mul, normSq_ofReal,
        Real.mul_self_sqrt (ht0 j _), ht, ← ofReal_mul, reCLM_apply]
    · simp [hpiece, h]
  let V : Submodule ℂ (zeroOneForms X) :=
    { carrier := {τ | ∃ u, IsSmoothFunction u ∧ dbar u = τ.1}
      add_mem' := by
        rintro a b ⟨u, hu, hua⟩ ⟨v, hv, hvb⟩
        exact ⟨u + v, hu.add hv, by rw [(dbar_add hu hv).1, hua, hvb]; rfl⟩
      zero_mem' := ⟨_, isSmoothFunction_const 0, dbar_const 0⟩
      smul_mem' := by
        rintro c a ⟨u, hu, hua⟩
        exact ⟨_, (isSmoothFunction_const c).mul hu,
          (dbar_const_mul c hu).1.trans (by rw [hua]; rfl)⟩ }
  set W := (V.map ι).topologicalClosure with hW
  by_cases hin : ι ⟨σ, hσ⟩ ∈ W
  · rw [hW, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, mem_closure_iff_seq_limit] at hin
    obtain ⟨x, hx, hlim⟩ := hin
    choose τ hτV hτx using hx
    choose u hu huτ using hτV
    refine ⟨u, hu, ?_⟩
    have he : ∀ n, formEnergy (dbar (u n) - σ) = ∑ j, ‖x n j - ι ⟨σ, hσ⟩ j‖ ^ 2 := fun n => by
      rw [huτ, show (τ n).1 - σ = (τ n - ⟨σ, hσ⟩ : zeroOneForms X).1 from rfl, hι, map_sub]
      simp [hτx]
    simp only [he]
    have := tendsto_finsetSum Finset.univ fun j _ =>
      ((((tendsto_pi_nhds.1 hlim) j).sub_const (ι ⟨σ, hσ⟩ j)).norm.pow 2)
    simpa using this
  · have : IsClosed (W : Set (Fin C.num → Lp ℂ 2 (volume : Measure ℂ))) :=
      Submodule.isClosed_topologicalClosure _
    obtain ⟨G, -, hG⟩ := exists_dual_vector ℂ (Submodule.Quotient.mk (p := W) (ι ⟨σ, hσ⟩))
      fun h => hin ((Submodule.Quotient.mk_eq_zero W).1 (norm_eq_zero.1 h))
    set F := G.comp W.mkQL with hF
    have hbound : ∀ τ, ‖F (ι τ)‖ ≤ ‖F‖ * Real.sqrt (formEnergy τ.1) := fun τ => by
      refine (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => Real.le_sqrt_of_sq_le ?_
      rw [hι]
      exact Finset.single_le_sum (fun i _ => sq_nonneg ‖ι τ i‖) (Finset.mem_univ j)
    obtain ⟨θ, hθ, hθeq⟩ := exists_eq_formPairing (Λ := F.toLinearMap.comp ι) hbound
      fun v hv => by
        have h : ι ⟨dbar v, dbar_mem hv⟩ ∈ W :=
          Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem ⟨v, hv, rfl⟩)
        simp [hF, (Submodule.Quotient.mk_eq_zero W).2 h]
    have h := (hθeq ⟨σ, hσ⟩).trans (hperp θ hθ)
    refine absurd ?_ hin
    have h0 : G (Submodule.Quotient.mk (ι ⟨σ, hσ⟩)) = 0 := by simpa [hF] using h
    rw [h0] at hG
    exact (Submodule.Quotient.mk_eq_zero W).1 (norm_eq_zero.1 (RCLike.ofReal_eq_zero.1 hG.symm))

end

end StableMappingClass.Moduli
