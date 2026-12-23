/-
Families of forms and coefficients which depend smoothly on a parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Solution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth families in the energy space

Let families of coefficients in the charts be sent linearly to a normed space with a bound by
their values on compact parts of finitely many charts.  A family whose coefficients are smooth in
parameter and point together then gives a smooth curve in the normed space, as its difference
quotients converge uniformly on compact sets.  So smooth families of forms of type `(0, 1)` are
smooth in the energy space and smooth families of Beltrami coefficients give smooth operators.

## Main definitions

* `FarTopology.Beltrami.parameterDeriv`: the derivative of a family in a direction.
* `FarTopology.Beltrami.coefficients`: the space of Beltrami coefficients.

## Main results

* `FarTopology.Beltrami.contDiffOn_realisation`: the general statement.
* `FarTopology.Beltrami.contDiffOn_energyForm`, `FarTopology.Beltrami.contDiffOn_multiplication`.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set UniformSpace MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coefficients of a family are smooth in parameter and point together over `U`. -/
def IsSmoothFamilyOn (φ : P → atlas ℂ X → ℂ → ℂ) (U : Set P) : Prop :=
  ∀ e : atlas ℂ X, ContDiffOn ℝ ∞ (fun q : P × ℂ => φ q.1 e q.2) (U ×ˢ e.1.target)

/-- The derivative in the direction `v` of a family of coefficients. -/
def parameterDeriv (φ : P → atlas ℂ X → ℂ → ℂ) (v : P) (p : P) (e : atlas ℂ X) : ℂ → ℂ :=
  e.1.target.indicator fun z => fderiv ℝ (fun q => φ q e z) p v

/-- The derivative in a direction is the restriction of the derivative in both variables. -/
theorem hasFDerivAt_parameter {φ : P → atlas ℂ X → ℂ → ℂ} {U : Set P}
    (hφ : IsSmoothFamilyOn φ U) (hU : IsOpen U) (e : atlas ℂ X) {p : P} (hp : p ∈ U) {z : ℂ}
    (hz : z ∈ e.1.target) :
    HasFDerivAt (fun q => φ q e z)
      ((fderiv ℝ (fun q : P × ℂ => φ q.1 e q.2) (p, z)).comp (ContinuousLinearMap.inl ℝ P ℂ))
      p := by
  have hd : HasFDerivAt (fun q : P × ℂ => φ q.1 e q.2)
      (fderiv ℝ (fun q : P × ℂ => φ q.1 e q.2) (p, z)) (p, z) :=
    (((hφ e).contDiffAt ((hU.prod e.1.open_target).mem_nhds ⟨hp, hz⟩)).differentiableAt
      (by simp)).hasFDerivAt
  exact hd.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p z)

/-- The derivative of a smooth family is a smooth family. -/
theorem IsSmoothFamilyOn.parameterDeriv {φ : P → atlas ℂ X → ℂ → ℂ} {U : Set P}
    (hφ : IsSmoothFamilyOn φ U) (hU : IsOpen U) (v : P) :
    IsSmoothFamilyOn (parameterDeriv φ v) U := fun e => by
  have h := (((hφ e).fderiv_of_isOpen (hU.prod e.1.open_target) (m := ∞) le_rfl)).clm_apply
    (contDiffOn_const (c := (v, (0 : ℂ))))
  refine h.congr fun q hq => ?_
  simp only [FarTopology.Beltrami.parameterDeriv, indicator_of_mem hq.2]
  rw [(hasFDerivAt_parameter hφ hU e hq.1 hq.2).fderiv]
  rfl

/-- The derivative of a family is linear in the direction. -/
theorem parameterDeriv_add (φ : P → atlas ℂ X → ℂ → ℂ) (v w : P) (p : P) :
    parameterDeriv φ (v + w) p = parameterDeriv φ v p + parameterDeriv φ w p := by
  funext e z
  by_cases hz : z ∈ e.1.target <;> simp [parameterDeriv, hz]

/-- The derivative of a family is homogeneous in the direction. -/
theorem parameterDeriv_smul (φ : P → atlas ℂ X → ℂ → ℂ) (r : ℝ) (v : P) (p : P) :
    parameterDeriv φ (r • v) p = r • parameterDeriv φ v p := by
  funext e z
  by_cases hz : z ∈ e.1.target <;> simp [parameterDeriv, hz]

/-- Difference quotients converge uniformly on a compact part of a chart. -/
theorem eventually_norm_sub_parameterDeriv_le {φ : P → atlas ℂ X → ℂ → ℂ} {U : Set P}
    (hφ : IsSmoothFamilyOn φ U) (hU : IsOpen U) {p : P} (hp : p ∈ U) (e : atlas ℂ X) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.1.target) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ K,
      ‖φ q e z - φ p e z - parameterDeriv φ (q - p) p e z‖ ≤ ε * ‖q - p‖ := by
  set D : P × ℂ → P →L[ℝ] ℂ := fun q =>
    (fderiv ℝ (fun q : P × ℂ => φ q.1 e q.2) q).comp (ContinuousLinearMap.inl ℝ P ℂ)
  have hD : ContinuousOn D (U ×ˢ e.1.target) :=
    ((hφ e).continuousOn_fderiv_of_isOpen (hU.prod e.1.open_target) (by simp)).clm_comp
      continuousOn_const
  have hD₂ : ContinuousOn (fun q => D (p, q.2)) (U ×ˢ e.1.target) :=
    hD.comp (continuous_const.prodMk continuous_snd).continuousOn fun q hq => ⟨hp, hq.2⟩
  obtain ⟨u, w, hu, -, hpu, hKw, huw⟩ := generalized_tube_lemma (isCompact_singleton (x := p)) hK
    ((hD.sub hD₂).norm.isOpen_inter_preimage (hU.prod e.1.open_target) isOpen_Iio
      (t := Iio ε)) (by
      rintro ⟨a, b⟩ ⟨rfl, hb⟩
      exact ⟨⟨hp, hKt hb⟩, by simpa using hε⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu p (singleton_subset_iff.1 hpu)
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq z hz
  have hmem : ∀ x ∈ Metric.ball p δ, (x, z) ∈ U ×ˢ e.1.target ∧ ‖D (x, z) - D (p, z)‖ < ε :=
    fun x hx => huw (mk_mem_prod (hball hx) (hKw hz))
  have hd : ∀ x ∈ Metric.ball p δ, HasFDerivWithinAt (fun q => φ q e z) (D (x, z))
      (Metric.ball p δ) x := fun x hx =>
    (hasFDerivAt_parameter hφ hU e (hmem x hx).1.1 (hKt hz)).hasFDerivWithinAt
  have h := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd
    (fun x hx => (hmem x hx).2.le) (Metric.mem_ball_self hδ) hq
  simp only [parameterDeriv, indicator_of_mem (hKt hz),
    (hasFDerivAt_parameter hφ hU e hp (hKt hz)).fderiv]
  exact h

variable [FiniteDimensional ℝ P]

/-- **Smooth families give smooth curves**: a linear map on a space of coefficient families,
bounded by the values on compact parts of finitely many charts, takes a smooth family in the space
with derivatives there to a smooth function. -/
theorem contDiffOn_realisation {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S : Submodule ℝ (atlas ℂ X → ℂ → ℂ)} (L : S →ₗ[ℝ] Z)
    {ι : Type*} [Finite ι] (c : ι → atlas ℂ X) (K : ι → Set ℂ) (hK : ∀ i, IsCompact (K i))
    (hKt : ∀ i, K i ⊆ (c i).1.target) (C : ℝ)
    (hL : ∀ (φ : S) (b : ℝ), 0 ≤ b → (∀ i, ∀ z ∈ K i, ‖φ.1 (c i) z‖ ≤ b) → ‖L φ‖ ≤ C * b)
    {U : Set P} (hU : IsOpen U)
    (hS : ∀ φ : P → S, IsSmoothFamilyOn (fun p => (φ p).1) U → ∀ p ∈ U, ∀ v,
      parameterDeriv (fun p => (φ p).1) v p ∈ S)
    (φ : P → S) (hφ : IsSmoothFamilyOn (fun p => (φ p).1) U) :
    ContDiffOn ℝ ∞ (fun p => L (φ p)) U := by
  classical
  refine contDiffOn_infty.2 fun n => ?_
  -- the derivative
  have key : ∀ φ : P → S, IsSmoothFamilyOn (fun p => (φ p).1) U → ∀ p ∈ U,
      ∃ D : P →L[ℝ] Z, HasFDerivAt (fun p => L (φ p)) D p ∧
        ∀ v (h : parameterDeriv (fun p => (φ p).1) v p ∈ S), D v = L ⟨_, h⟩ := by
    intro φ hφ p hp
    let D₀ : P →ₗ[ℝ] Z :=
      { toFun v := L ⟨parameterDeriv (fun p => (φ p).1) v p, hS φ hφ p hp v⟩
        map_add' v w := by
          rw [← map_add]
          exact congrArg L (Subtype.ext (parameterDeriv_add _ v w p))
        map_smul' r v := by
          rw [RingHom.id_apply, ← map_smul]
          exact congrArg L (Subtype.ext (parameterDeriv_smul _ r v p)) }
    refine ⟨D₀.toContinuousLinearMap, ?_, fun v h => rfl⟩
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hall := eventually_all.2 fun i => eventually_norm_sub_parameterDeriv_le hφ hU hp (c i)
      (hK i) (hKt i) (div_pos hε (show (0 : ℝ) < |C| + 1 by positivity))
    filter_upwards [hall] with q hq
    show ‖L (φ q) - L (φ p) -
      L ⟨parameterDeriv (fun p => (φ p).1) (q - p) p, hS φ hφ p hp (q - p)⟩‖ ≤ ε * ‖q - p‖
    rw [← map_sub, ← map_sub]
    refine (hL _ (ε / (|C| + 1) * ‖q - p‖) (by positivity) fun i z hz => hq i z hz).trans ?_
    calc C * (ε / (|C| + 1) * ‖q - p‖) ≤ (|C| + 1) * (ε / (|C| + 1) * ‖q - p‖) := by
          gcongr
          linarith [le_abs_self C]
      _ = ε * ‖q - p‖ := by field_simp
  induction n generalizing φ with
  | zero =>
    refine contDiffOn_zero.2 fun p hp => ?_
    obtain ⟨D, hD, -⟩ := key φ hφ p hp
    exact hD.continuousAt.continuousWithinAt
  | succ n ih =>
    push_cast
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨fun p hp => ?_, by simp, ?_⟩
    · obtain ⟨D, hD, -⟩ := key φ hφ p hp
      exact hD.differentiableAt.differentiableWithinAt
    · refine contDiffOn_clm_apply.2 fun v => ?_
      let ψ : P → S := fun p =>
        if h : parameterDeriv (fun p => (φ p).1) v p ∈ S then ⟨_, h⟩ else 0
      have hψ : IsSmoothFamilyOn (fun p => (ψ p).1) U := fun e =>
        (hφ.parameterDeriv hU v e).congr fun q hq => by
          simp only [ψ, dif_pos (hS φ hφ q.1 hq.1 v)]
      refine (ih ψ hψ).congr fun p hp => ?_
      obtain ⟨D, hD, hDv⟩ := key φ hφ p hp
      rw [hD.fderiv, hDv v (hS φ hφ p hp v)]
      simp only [ψ, dif_pos (hS φ hφ p hp v)]

variable [RiemannSurface X]

omit [RiemannSurface X] [FiniteDimensional ℝ P] in
/-- The derivative of a family of forms of type `(0, 1)` is one. -/
theorem parameterDeriv_mem_zeroOneForms {φ : P → atlas ℂ X → ℂ → ℂ} {U : Set P}
    (hU : IsOpen U) (hφ : IsSmoothFamilyOn φ U) (hm : ∀ p, φ p ∈ zeroOneForms X) {p : P}
    (hp : p ∈ U) (v : P) : parameterDeriv φ v p ∈ zeroOneForms X := fun e e' => by
  refine ⟨(hφ.parameterDeriv hU v e).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hp, hz⟩,
    fun z hz => indicator_of_notMem hz _, fun z hz => ?_⟩
  have hz₁ : z ∈ e'.1.target := hz.1
  have hz₂ : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz.2
  simp only [parameterDeriv, indicator_of_mem hz₁, indicator_of_mem hz₂]
  rw [show (fun q => φ q e' z) = fun q =>
      φ q e ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z) from
    funext fun q => (hm q e e').2.2 z hz,
    fderiv_mul_const (hasFDerivAt_parameter hφ hU e hp hz₂).differentiableAt]
  exact mul_comm _ _

omit [RiemannSurface X] [FiniteDimensional ℝ P] in
/-- The derivative of a family of Beltrami coefficients is one. -/
theorem parameterDeriv_isCoefficient {φ : P → atlas ℂ X → ℂ → ℂ} {U : Set P}
    (hU : IsOpen U) (hφ : IsSmoothFamilyOn φ U) (hm : ∀ p, IsCoefficient (φ p)) {p : P}
    (hp : p ∈ U) (v : P) : IsCoefficient (parameterDeriv φ v p) := fun e e' => by
  refine ⟨(hφ.parameterDeriv hU v e).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hp, hz⟩, fun z hz => ?_⟩
  have hz₁ : z ∈ e'.1.target := hz.1
  have hz₂ : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz.2
  have hd₁ := (hasFDerivAt_parameter hφ hU e' hp hz₁).differentiableAt
  have hd₂ := (hasFDerivAt_parameter hφ hU e hp hz₂).differentiableAt
  have h := congrArg (fun f => fderiv ℝ f p v) (funext fun q => (hm q e e').2 z hz)
  rw [fderiv_mul_const hd₁, fderiv_mul_const hd₂] at h
  simp only [parameterDeriv, indicator_of_mem hz₁, indicator_of_mem hz₂]
  simpa [mul_comm] using h

variable (X) in
/-- The Beltrami coefficients, as a space. -/
def coefficients : Submodule ℝ (atlas ℂ X → ℂ → ℂ) where
  carrier := {μ | IsCoefficient μ}
  zero_mem' _ _ := ⟨contDiffOn_const, fun _ _ => by simp⟩
  add_mem' {a b} ha hb e e' := ⟨(ha e e').1.add (hb e e').1, fun z hz => by
    simp only [Pi.add_apply, add_mul, (ha e e').2 z hz, (hb e e').2 z hz]⟩
  smul_mem' r a ha e e' := ⟨(ha e e').1.const_smul r, fun z hz => by
    simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, (ha e e').2 z hz]⟩

/-- The absolute value of a coefficient does not depend on the chart. -/
theorem IsCoefficient.norm_eq {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ) (e e' : atlas ℂ X)
    {z : ℂ} (hz : z ∈ (e'.1.symm.trans e.1).source) :
    ‖μ e' z‖ = ‖μ e ((e'.1.symm.trans e.1) z)‖ := by
  have h := congrArg norm ((hμ e e').2 z hz)
  rw [norm_mul, norm_mul, Complex.norm_conj] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 (deriv_transition_ne_zero e e' hz)) h

variable [CompactSpace X]

variable (X) in
/-- Compact parts of finitely many charts, which cover the surface, and the bound which they give
for the energy. -/
theorem exists_compactParts : ∃ (n : ℕ) (c : Fin n → atlas ℂ X) (K : Fin n → Set ℂ) (C : ℝ),
    0 ≤ C ∧ (∀ i, IsCompact (K i) ∧ K i ⊆ (c i).1.target) ∧
    (∀ x, ∃ i, x ∈ (c i).1.source ∧ (c i).1 x ∈ K i) ∧
    ∀ (x : EnergyForm X) (b : ℝ), 0 ≤ b → (∀ i, ∀ z ∈ K i, ‖x.coeff (c i) z‖ ≤ b) →
      ‖x‖ ≤ C * b := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Cutoffs X, ∀ D, integralForm D = Q.integral D := ⟨_, fun _ => rfl⟩
  set K : Fin Q.num → Set ℂ := fun i => (Q.chart i).1 '' tsupport (Q.fn i) with hKdef
  have hKc : ∀ i, IsCompact (K i) := fun i => (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((Q.chart i).1.continuousOn.mono (Q.tsupport_subset i))
  have hKt : ∀ i, K i ⊆ (Q.chart i).1.target := by
    rintro i _ ⟨x, hx, rfl⟩
    exact (Q.chart i).1.map_source (Q.tsupport_subset i hx)
  have hle : ∀ i x, ‖Q.fn i x‖ ≤ 1 := fun i x => by
    choose t ht0 ht using fun j => Q.nonneg j x
    have hs : ∑ j, t j = 1 := by
      have := Q.sum_eq_one x
      simp only [ht] at this
      exact_mod_cast this
    rw [ht, Complex.norm_of_nonneg (ht0 i)]
    exact (Finset.single_le_sum (fun j _ => ht0 j) (Finset.mem_univ i)).trans_eq hs
  refine ⟨Q.num, Q.chart, K, Real.sqrt (∑ i, volume.real (K i)), Real.sqrt_nonneg _,
    fun i => ⟨hKc i, hKt i⟩, fun x => ?_, fun x b hb hx => ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, Q.fn i x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simpa [hcon] using Q.sum_eq_one x
    exact ⟨i, Q.tsupport_subset i (subset_tsupport _ hi), x, subset_tsupport _ hi, rfl⟩
  · have h0 : ∀ i, (∫ z in (Q.chart i).1.target, Q.fn i ((Q.chart i).1.symm z) *
        (normSq (x.coeff (Q.chart i) z) : ℂ)).re ≤ b ^ 2 * volume.real (K i) := fun i => by
      refine (Complex.re_le_norm _).trans ?_
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Q.chart i).1.open_target.measurableSet
        (hKt i) fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hz.2 ⟨_, h, (Q.chart i).1.right_inv hz.1⟩,
            zero_mul]]
      refine norm_setIntegral_le_of_norm_le_const (hKc i).measure_lt_top fun z hz => ?_
      rw [norm_mul, Complex.norm_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq]
      calc ‖Q.fn i ((Q.chart i).1.symm z)‖ * ‖x.coeff (Q.chart i) z‖ ^ 2
          ≤ 1 * b ^ 2 := mul_le_mul (hle i _) (pow_le_pow_left₀ (norm_nonneg _) (hx i z hz) 2)
            (sq_nonneg _) zero_le_one
        _ = b ^ 2 := one_mul _
    rw [EnergyForm.norm_eq, formEnergy, hQ, Cutoffs.integral, re_sum]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h0 i)).trans_eq ?_
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb, mul_comm]

/-- Every coefficient is bounded. -/
theorem IsCoefficient.exists_bound {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ) :
    ∃ b, 0 ≤ b ∧ ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ e z‖ ≤ b := by
  obtain ⟨n, c, K, -, -, hK, hcov, -⟩ := exists_compactParts X
  choose b hb using fun i => (hK i).1.exists_bound_of_continuousOn
    ((hμ (c i) (c i)).1.continuousOn.mono (hK i).2)
  refine ⟨∑ i, max (b i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun e z hz => ?_⟩
  obtain ⟨i, hi, hiK⟩ := hcov (e.1.symm z)
  rw [hμ.norm_eq (c i) e (by simp [hz, hi])]
  exact ((hb i _ hiK).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun j _ => le_max_right (b j) 0) (Finset.mem_univ i))

variable (X) in
/-- The smooth forms of type `(0, 1)` in the energy space, as a linear map. -/
def energyEmbedding : (zeroOneForms X).restrictScalars ℝ →ₗ[ℝ] EnergySpace X where
  toFun σ := (EnergyForm.of σ.2 : EnergySpace X)
  map_add' σ τ := Completion.coe_add (EnergyForm.of σ.2) (EnergyForm.of τ.2)
  map_smul' r σ := Completion.coe_smul r (EnergyForm.of σ.2)

omit [CompactSpace X] [RiemannSurface X] in
/-- An element of the space of coefficients is one. -/
theorem isCoefficient_coe (μ : coefficients X) : IsCoefficient μ.1 :=
  μ.2

variable (X) in
/-- The operators of the coefficients, as a linear map. -/
def multiplicationMap : coefficients X →ₗ[ℝ] EnergySpace X →L[ℝ] EnergySpace X where
  toFun μ := multiplication (isCoefficient_coe μ)
  map_add' μ ν := by
    obtain ⟨a, ha, hμ⟩ := (isCoefficient_coe μ).exists_bound
    obtain ⟨b, hb, hν⟩ := (isCoefficient_coe ν).exists_bound
    obtain ⟨d, hd, hs⟩ := (isCoefficient_coe (μ + ν)).exists_bound
    refine ContinuousLinearMap.ext fun x => ?_
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih x =>
      rw [add_apply, multiplication_coe _ hd hs, multiplication_coe _ ha hμ,
        multiplication_coe _ hb hν, ← Completion.coe_add]
      congr 1
      refine EnergyForm.ext (funext fun e => funext fun z => ?_)
      simp [multiplicationAux, add_mul]
  map_smul' r μ := by
    obtain ⟨a, ha, hμ⟩ := (isCoefficient_coe μ).exists_bound
    obtain ⟨d, hd, hs⟩ := (isCoefficient_coe (r • μ)).exists_bound
    refine ContinuousLinearMap.ext fun x => ?_
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
    | ih x =>
      rw [RingHom.id_apply, smul_apply, multiplication_coe _ hd hs,
        multiplication_coe _ ha hμ, ← Completion.coe_smul]
      congr 1
      refine EnergyForm.ext (funext fun e => funext fun z => ?_)
      simp [multiplicationAux, Complex.real_smul, mul_assoc]

variable {U : Set P}

/-- **A smooth family of forms of type `(0, 1)` is smooth in the energy space.** -/
theorem contDiffOn_energyForm (hU : IsOpen U) {σ : P → atlas ℂ X → ℂ → ℂ}
    (hm : ∀ p, σ p ∈ zeroOneForms X) (hσ : IsSmoothFamilyOn σ U) :
    ContDiffOn ℝ ∞ (fun p => (EnergyForm.of (hm p) : EnergySpace X)) U := by
  obtain ⟨n, c, K, C, -, hK, -, hb⟩ := exists_compactParts X
  exact contDiffOn_realisation (energyEmbedding X) c K (fun i => (hK i).1) (fun i => (hK i).2) C
    (fun φ b hb0 hφ => (Completion.norm_coe (EnergyForm.of φ.2)).trans_le (hb _ b hb0 hφ)) hU
    (fun φ hφ p hp v => parameterDeriv_mem_zeroOneForms hU hφ (fun q => (φ q).2) hp v)
    (fun p => ⟨σ p, hm p⟩) hσ

/-- **A smooth family of Beltrami coefficients gives smooth operators.** -/
theorem contDiffOn_multiplication (hU : IsOpen U) {μ : P → atlas ℂ X → ℂ → ℂ}
    (hm : ∀ p, IsCoefficient (μ p)) (hμ : IsSmoothFamilyOn μ U) :
    ContDiffOn ℝ ∞ (fun p => multiplication (hm p)) U := by
  obtain ⟨n, c, K, C, -, hK, hcov, -⟩ := exists_compactParts X
  refine contDiffOn_realisation (Z := EnergySpace X →L[ℝ] EnergySpace X) (multiplicationMap X) c K
    (fun i => (hK i).1) (fun i => (hK i).2) 1
    (fun φ b hb0 hφ => ?_) hU
    (fun φ hφ p hp v => parameterDeriv_isCoefficient hU hφ (fun q => (φ q).2) hp v)
    (fun p => (⟨μ p, hm p⟩ : coefficients X)) hμ
  rw [one_mul]
  refine norm_multiplication_le (isCoefficient_coe φ) hb0 fun e z hz => ?_
  obtain ⟨i, hi, hiK⟩ := hcov (e.1.symm z)
  rw [(isCoefficient_coe φ).norm_eq (c i) e (by simp [hz, hi])]
  exact hφ i _ hiK

end

end FarTopology.Beltrami
