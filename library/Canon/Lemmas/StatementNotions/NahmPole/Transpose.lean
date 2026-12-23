/-
The weak form of the linearised equations.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.ChartCover
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Canon.Lemmas.Gauge.NahmPole.WeakChain
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Chart
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Coframe

/-!
# Moving the derivatives of the linearised operator to a test function

In a chart the operator is `L u = B u + ∑ S^μ ∂_μ u`; its transpose sends a test function `χ` to
`χ B - ∑ ∂_μ (χ S^μ)`.

## Main results

* `KapustinWitten.WeakEquation.integrableOn_transpose`: the weak equation has honest integrals.
* `KapustinWitten.WeakEquation.integral_transpose`: integration by parts.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten.WeakEquation

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x))
  (F : Fields P) (𝒰 : Atlas P o) (lam : ℝ) (c : Fin 𝒰.size)

/-- The part of the operator on the derivatives along one coordinate. -/
def principal (μ : Fin 4) (z : Coord) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →ₗ[ℝ] Target 𝔸 :=
  linearizationMap (gram g (𝒰.chart c) z) (divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z)
      (F.connectionIn (𝒰.chart c) (𝒰.triv c) z) (F.higgsIn (𝒰.chart c) (𝒰.triv c) z) ∘ₗ
    derivJet ∘ₗ LinearMap.single ℝ (fun _ : Fin 4 => (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) μ

/-- The part of the operator on the values. -/
def zeroth (z : Coord) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →ₗ[ℝ] Target 𝔸 :=
  linearizationMap (gram g (𝒰.chart c) z) (divCoeff (gram g (𝒰.chart c)) (domain (𝒰.chart c)) z)
      (F.connectionIn (𝒰.chart c) (𝒰.triv c) z) (F.higgsIn (𝒰.chart c) (𝒰.triv c) z) ∘ₗ valueJet

/-- The operator on a jet with one derivative is the principal part. -/
theorem linearization_principal (μ : Fin 4) (z : Coord) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearization g F (𝒰.chart c) (𝒰.triv c) z ((0, Pi.single μ p.1), (0, Pi.single μ p.2)) =
      principal g F 𝒰 c μ z p := by
  change _ = linearization g F (𝒰.chart c) (𝒰.triv c) z (derivJet (Pi.single μ p))
  refine congrArg _
    (Prod.ext (Prod.ext rfl (funext fun ρ => ?_)) (Prod.ext rfl (funext fun ρ => ?_)))
  all_goals
    rcases eq_or_ne ρ μ with rfl | h
    · simp [derivJet]
    · simp [derivJet, h]

/-- The operator on a jet without derivatives is the zeroth-order part. -/
theorem linearization_zeroth (z : Coord) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearization g F (𝒰.chart c) (𝒰.triv c) z ((p.1, 0), (p.2, 0)) =
      zeroth g F 𝒰 c z p :=
  rfl

/-- The transposed expression in terms of the two parts of the operator. -/
theorem transpose_eq (χ : Coord → ℝ) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (z : Coord) :
    (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z ((p.1, 0), (p.2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ p.1), (0, Pi.single μ p.2))) z (Pi.single μ 1)) =
    χ z • zeroth g F 𝒰 c z p -
      ∑ μ, fderiv ℝ (fun v => χ v • principal g F 𝒰 c μ v p) z (Pi.single μ 1) := by
  simp only [linearization_zeroth, linearization_principal]

/-- The principal part is smooth on the region of the chart. -/
theorem contDiffOn_principal (μ : Fin 4) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    ContDiffOn ℝ ∞ (fun z => principal g F 𝒰 c μ z p) (𝒰.region c) := by
  have hsub : 𝒰.region c ⊆ domain (𝒰.chart c) := fun z hz => hz.1.1
  exact contDiffOn_linearization
    ((contDiffOn_sqrt_det g (𝒰.isOrientedChart c)).mono hsub)
    (fun a b => (contDiffOn_gram_inv g (𝒰.isOrientedChart c) a b).mono hsub)
    (fun a => (contDiffOn_divCoeff g (𝒰.isOrientedChart c) a).mono hsub)
    (fun a z hz => ((contDiffAt_connectionIn_higgsIn F (𝒰.isOrientedChart c).1
      (𝒰.source_subset c) hz.1.1 hz.2 a).1).contDiffWithinAt)
    (fun a z hz => ((contDiffAt_connectionIn_higgsIn F (𝒰.isOrientedChart c).1
      (𝒰.source_subset c) hz.1.1 hz.2 a).2).contDiffWithinAt) contDiffOn_const

/-- The zeroth-order part is smooth on the region of the chart. -/
theorem contDiffOn_zeroth (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    ContDiffOn ℝ ∞ (fun z => zeroth g F 𝒰 c z p) (𝒰.region c) := by
  have hsub : 𝒰.region c ⊆ domain (𝒰.chart c) := fun z hz => hz.1.1
  exact contDiffOn_linearization
    ((contDiffOn_sqrt_det g (𝒰.isOrientedChart c)).mono hsub)
    (fun a b => (contDiffOn_gram_inv g (𝒰.isOrientedChart c) a b).mono hsub)
    (fun a => (contDiffOn_divCoeff g (𝒰.isOrientedChart c) a).mono hsub)
    (fun a z hz => ((contDiffAt_connectionIn_higgsIn F (𝒰.isOrientedChart c).1
      (𝒰.source_subset c) hz.1.1 hz.2 a).1).contDiffWithinAt)
    (fun a z hz => ((contDiffAt_connectionIn_higgsIn F (𝒰.isOrientedChart c).1
      (𝒰.source_subset c) hz.1.1 hz.2 a).2).contDiffWithinAt) contDiffOn_const

variable [FiniteDimensional ℝ 𝔸]

/-- The principal part as a smooth family of continuous linear maps. -/
theorem contDiffOn_principalMap (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (principal g F 𝒰 c μ z).toContinuousLinearMap) (𝒰.region c) :=
  contDiffOn_clm_apply.2 fun p => contDiffOn_principal g F 𝒰 c μ p

/-- The derivatives moved to a test function: the product rule. -/
theorem fderiv_smul_principal {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ) {z : Coord}
    (hz : z ∈ 𝒰.region c) (μ : Fin 4) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (v : Coord) :
    fderiv ℝ (fun w => χ w • principal g F 𝒰 c μ w p) z v =
      fderiv ℝ χ z v • principal g F 𝒰 c μ z p +
      χ z • fderiv ℝ (fun w => (principal g F 𝒰 c μ w).toContinuousLinearMap) z v p := by
  have hS := ((contDiffOn_principalMap g F 𝒰 c μ).contDiffAt
    ((𝒰.isOpen_region c).mem_nhds hz)).differentiableAt (by simp)
  have h := ((hχ.differentiable (by simp) z).hasFDerivAt.smul
    (hS.hasFDerivAt.clm_apply (hasFDerivAt_const p z)))
  rw [show fderiv ℝ (fun w => χ w • principal g F 𝒰 c μ w p) z = _ from h.fderiv]
  simp [add_comm]

variable [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
/-- The integrands of the weak equation are integrable for square integrable `y^{-λ} ψ`: the
condition is about honest integrals. -/
theorem integrableOn_transpose {ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hψ : MemLp (fun z => z 3 ^ (-lam) • ψ z) 2 (volume.restrict (𝒰.region c))) {χ : Coord → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ 𝒰.region c) :
    IntegrableOn (fun z => (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((ψ z).1, 0), ((ψ z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (ψ z).1), (0, Pi.single μ (ψ z).2))) z (Pi.single μ 1)))
      (𝒰.region c) := by
  have hO := 𝒰.isOpen_region c
  set S := fun μ z => (principal g F 𝒰 c μ z).toContinuousLinearMap
  set B := fun z => (zeroth g F 𝒰 c z).toContinuousLinearMap
  have hS : ∀ μ, ContDiffOn ℝ ∞ (S μ) (𝒰.region c) := contDiffOn_principalMap g F 𝒰 c
  have hB : ContinuousOn B (𝒰.region c) :=
    (contDiffOn_clm_apply.2 fun p => contDiffOn_zeroth g F 𝒰 c p : ContDiffOn ℝ ∞ B _).continuousOn
  have hψl : LocallyIntegrableOn ψ (𝒰.region c) := by
    refine (locallyIntegrableOn_iff hO.isLocallyClosed).2 fun K hK hKc => ?_
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
    have h0 : IntegrableOn (fun z => z 3 ^ (-lam) • ψ z) K :=
      (hψ.mono_measure (Measure.restrict_mono hK le_rfl)).integrable (by norm_num)
    have hy : ContinuousOn (fun z : Coord => z 3 ^ lam) K :=
      (continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (hK hz).2.ne'
    refine (h0.continuousOn_smul hy hKc).congr_fun (fun z hz => ?_) hKc.measurableSet
    simp only [smul_smul, ← Real.rpow_add (hK hz).2, add_neg_cancel, Real.rpow_zero, one_smul]
  have e : ∀ z ∈ 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((ψ z).1, 0), ((ψ z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (ψ z).1), (0, Pi.single μ (ψ z).2))) z (Pi.single μ 1)) =
      χ z • (B z - ∑ μ, fderiv ℝ (S μ) z (Pi.single μ 1)) (ψ z) -
        ∑ μ, fderiv ℝ χ z (Pi.single μ 1) • S μ z (ψ z) := fun z hz => by
    simp only [transpose_eq, fderiv_smul_principal g F 𝒰 c hχ hz, Finset.sum_add_distrib,
      sub_apply, sum_apply, smul_sub, Finset.smul_sum,
      LinearMap.coe_toContinuousLinearMap', B, S]
    abel
  refine IntegrableOn.congr_fun ?_ (fun z hz => (e z hz).symm) hO.measurableSet
  refine Integrable.sub ?_ (integrable_finsetSum _ fun μ _ => ?_)
  · exact (integrable_test_smul hχ.continuous hc hs (locallyIntegrableOn_clm_apply hO
      (hB.sub (continuousOn_finsetSum _ fun μ _ =>
        ((hS μ).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)) hψl)
      ).integrableOn
  · exact (integrable_test_smul ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)
      (locallyIntegrableOn_clm_apply hO (hS μ).continuousOn hψl)).integrableOn

omit [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The jets of a differentiable pair split into values and derivatives. -/
theorem linearization_jet {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} {z : Coord}
    (hu : DifferentiableAt ℝ u z) :
    linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => (u v).1) z, jet (fun v => (u v).2) z) =
      zeroth g F 𝒰 c z (u z) + ∑ μ, principal g F 𝒰 c μ z (fderiv ℝ u z (Pi.single μ 1)) := by
  simp only [zeroth, principal, LinearMap.comp_apply, ← map_sum, ← map_add]
  refine congrArg (linearizationMap _ _ _ _) ?_
  have hd : ∑ μ, LinearMap.single ℝ (fun _ : Fin 4 => (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) μ
      (fderiv ℝ u z (Pi.single μ 1)) = fun μ => fderiv ℝ u z (Pi.single μ 1) := by
    simpa using Finset.univ_sum_single fun μ => fderiv ℝ u z (Pi.single μ 1)
  rw [hd]
  have h1 : ∀ ν, HasFDerivAt (fun v => (u v).1 ν) (((ContinuousLinearMap.proj ν).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).comp (fderiv ℝ u z)) z := fun ν =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).hasFDerivAt.comp z hu.hasFDerivAt
  have h2 : ∀ ν, HasFDerivAt (fun v => (u v).2 ν) (((ContinuousLinearMap.proj ν).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).comp (fderiv ℝ u z)) z := fun ν =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸))).hasFDerivAt.comp z hu.hasFDerivAt
  refine Prod.ext ?_ ?_ <;> refine Prod.ext ?_ (funext₂ fun μ ν => ?_) <;>
    simp [valueJet, derivJet, jet, (h1 _).fderiv, (h2 _).fderiv]

omit [CompleteSpace 𝔸] in
/-- The operator on the jets of a continuously differentiable pair is continuous. -/
theorem continuousOn_linearization_jet {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hu : ContDiffOn ℝ 1 u (𝒰.region c)) :
    ContinuousOn (fun z => linearization g F (𝒰.chart c) (𝒰.triv c) z
      (jet (fun v => (u v).1) z, jet (fun v => (u v).2) z)) (𝒰.region c) := by
  have hO := 𝒰.isOpen_region c
  refine ContinuousOn.congr ?_ fun z hz => linearization_jet g F 𝒰 c
    ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero)
  exact (((contDiffOn_clm_apply.2 fun p => contDiffOn_zeroth g F 𝒰 c p : ContDiffOn ℝ ∞
        (fun z => (zeroth g F 𝒰 c z).toContinuousLinearMap) _)).continuousOn.clm_apply
          hu.continuousOn).add (continuousOn_finsetSum _ fun μ _ =>
      (contDiffOn_principalMap g F 𝒰 c μ).continuousOn.clm_apply
        ((hu.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const))

/-- **Integration by parts.**  Against a test function the transposed expression at a continuously
differentiable pair has the same integral as the operator on the jets of the pair. -/
theorem integral_transpose {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hu : ContDiffOn ℝ 1 u (𝒰.region c)) {χ : Coord → ℝ} (h1 : ContDiff ℝ ∞ χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ 𝒰.region c) :
    ∫ z in 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((u z).1, 0), ((u z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (u z).1), (0, Pi.single μ (u z).2))) z (Pi.single μ 1)) =
      ∫ z in 𝒰.region c, χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => (u v).1) z, jet (fun v => (u v).2) z) := by
  have hO := 𝒰.isOpen_region c
  set L := fun z => zeroth g F 𝒰 c z (u z) +
    ∑ μ, principal g F 𝒰 c μ z (fderiv ℝ u z (Pi.single μ 1))
  have hdiff : ∀ z ∈ 𝒰.region c, DifferentiableAt ℝ u z := fun z hz =>
    (hu.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hcont : ContinuousOn L (𝒰.region c) := (continuousOn_linearization_jet g F 𝒰 c hu).congr
    fun z hz => (linearization_jet g F 𝒰 c (hdiff z hz)).symm
  set H := fun μ z => (principal g F 𝒰 c μ z).toContinuousLinearMap (u z)
  have hH : ∀ μ, ContDiffOn ℝ 1 (H μ) (𝒰.region c) := fun μ =>
    ((contDiffOn_principalMap g F 𝒰 c μ).of_le (by simp)).clm_apply hu
  have e : ∀ z ∈ 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((u z).1, 0), ((u z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (u z).1), (0, Pi.single μ (u z).2))) z (Pi.single μ 1)) =
      χ z • L z - ∑ μ, (fderiv ℝ χ z (Pi.single μ 1) • H μ z +
        χ z • fderiv ℝ (H μ) z (Pi.single μ 1)) := fun z hz => by
    have hd : ∀ μ, fderiv ℝ (H μ) z (Pi.single μ 1) =
        fderiv ℝ (fun w => (principal g F 𝒰 c μ w).toContinuousLinearMap) z (Pi.single μ 1)
          (u z) + principal g F 𝒰 c μ z (fderiv ℝ u z (Pi.single μ 1)) := fun μ => by
      have h := ((((contDiffOn_principalMap g F 𝒰 c μ).contDiffAt
        (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).clm_apply
          (hdiff z hz).hasFDerivAt
      rw [show fderiv ℝ (H μ) z = _ from h.fderiv]
      simp [add_comm]
    simp only [transpose_eq, fderiv_smul_principal g F 𝒰 c h1 hz, hd]
    simp only [L, H, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
      LinearMap.coe_toContinuousLinearMap']
    abel
  rw [setIntegral_congr_fun hO.measurableSet e]
  have i1 : IntegrableOn (fun z => χ z • L z) (𝒰.region c) :=
    (integrable_test_smul h1.continuous h2 h3
      (hcont.locallyIntegrableOn hO.measurableSet)).integrableOn
  have i2 : ∀ μ, IntegrableOn (fun z => fderiv ℝ χ z (Pi.single μ 1) • H μ z) (𝒰.region c) :=
    fun μ => (integrable_test_smul ((h1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (h2.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans h3)
      ((hH μ).continuousOn.locallyIntegrableOn hO.measurableSet)).integrableOn
  have i3 : ∀ μ, IntegrableOn (fun z => χ z • fderiv ℝ (H μ) z (Pi.single μ 1)) (𝒰.region c) :=
    fun μ => (integrable_test_smul h1.continuous h2 h3
      ((((hH μ).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply
        continuousOn_const).locallyIntegrableOn hO.measurableSet)).integrableOn
  have i4 : ∀ μ, IntegrableOn (fun z => fderiv ℝ χ z (Pi.single μ 1) • H μ z +
      χ z • fderiv ℝ (H μ) z (Pi.single μ 1)) (𝒰.region c) := fun μ => (i2 μ).add (i3 μ)
  rw [integral_sub i1 (integrable_finsetSum _ fun μ _ => i4 μ),
    integral_finsetSum _ fun μ _ => i4 μ, Finset.sum_eq_zero, sub_zero]
  · refine setIntegral_congr_fun hO.measurableSet fun z hz => ?_
    rw [linearization_jet g F 𝒰 c (hdiff z hz)]
  intro μ _
  rw [integral_add (i2 μ) (i3 μ), integral_fderiv_smul_eq_neg hO h1 h2 h3 (hH μ),
    neg_add_cancel]

omit [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- A component of the derivative of the operator on a fixed jet. -/
theorem fderiv_smul_linearization_apply {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ) {z : Coord}
    (hz : z ∈ 𝒰.region c) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) (μ : Fin 4) (v : Coord) (a b : Fin 4) :
    (fderiv ℝ (fun w => χ w • linearization g F (𝒰.chart c) (𝒰.triv c) w
        ((0, Pi.single μ p.1), (0, Pi.single μ p.2))) z v).1 a b =
      fderiv ℝ (fun w => χ w • (linearization g F (𝒰.chart c) (𝒰.triv c) w
        ((0, Pi.single μ p.1), (0, Pi.single μ p.2))).1 a b) z v := by
  simp only [linearization_principal]
  have hd : DifferentiableAt ℝ (fun w => χ w • principal g F 𝒰 c μ w p) z :=
    ((hχ.contDiffAt).smul ((contDiffOn_principal g F 𝒰 c μ p).contDiffAt
      ((𝒰.isOpen_region c).mem_nhds hz))).differentiableAt (by simp)
  have h := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) b).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) a).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → Fin 4 → 𝔸) (𝔸 × 𝔸)))).hasFDerivAt.comp z
        hd.hasFDerivAt).fderiv
  exact (congrArg (fun L : Coord →L[ℝ] 𝔸 => L v) h).symm

end KapustinWitten.WeakEquation

end
