/-
The Weitzenböck inequality of the monopole map.
-/
import Canon.Lemmas.Analysis.DiracSystem.KatoSobolev
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.GraphCompact
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.IndexBound
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.LocalEstimate
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Weitzenböck inequality of the monopole map

For every one-form `a` and spinor `ψ` the square of the norm of `ψ` in `L⁴` and the pairing of
`d⁺a` with the quadratic map of `ψ` are bounded by the square mean of `D ψ + i a ψ` and of `ψ`.
The twisted derivatives bound the norm in `L⁴` by the inequality of Sobolev and Kato in each frame.

## Main result

* `Manifold.SpincStructureFour.SpinorAtlas.exists_weitzenbock_le`.
-/

open Bundle Module Set Function Filter MeasureTheory SeibergWitten
open DiracSystem (twistDeriv)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {F : Type*} [NormedAddCommGroup F]

/-- The seminorm of `Lᵖ`, for a natural exponent, of a continuous function of compact support. -/
theorem toReal_eLpNorm_pow {f : X → F} (hf : Continuous f) (hs : HasCompactSupport f) {p : ℕ}
    (hp : p ≠ 0) : (eLpNorm f (p : ℝ≥0∞) μ).toReal ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have hint : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun x => by positivity
  rw [(hf.memLp_of_hasCompactSupport hs).eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hp)
    (ENNReal.natCast_ne_top p), ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint _), ← Real.rpow_natCast, ← Real.rpow_mul hint,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hp), Real.rpow_one]

end MeasureTheory

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The square of the norm in `L⁴` of a continuous function. -/
theorem norm_toLp_four_sq (v : C(X, F)) :
    ‖ContinuousMap.toLp 4 μ ℝ v‖ ^ 2 = Real.sqrt (∫ x, ‖v x‖ ^ 4 ∂μ) := by
  have h := toReal_eLpNorm_pow (μ := μ) v.continuous (HasCompactSupport.of_compactSpace _)
    (p := 4) (by norm_num)
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) v), ← h,
    Nat.cast_ofNat, show (eLpNorm (⇑v) 4 μ).toReal ^ 4 = ((eLpNorm (⇑v) 4 μ).toReal ^ 2) ^ 2 by
      ring, Real.sqrt_sq (sq_nonneg _)]

/-- The inner product in `L²` of continuous functions. -/
theorem inner_toLp_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v w : C(X, H)) :
    ⟪ContinuousMap.toLp 2 μ ℝ v, ContinuousMap.toLp 2 μ ℝ w⟫ = ∫ x, ⟪v x, w x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) v,
    ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) w] with x h₁ h₂
  rw [h₁, h₂]

omit [SecondCountableTopology X] in
/-- Finitely many inequalities for the components of fields add up to the inequality for the
fields. -/
theorem weitzenbock_of_components {ι : Type*} [Fintype ι] {U V W : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Φ : C(X, PiLp 2 fun _ : ι => U))
    (r : C(X, PiLp 2 fun _ : ι => V)) (η q : C(X, PiLp 2 fun _ : ι => W)) (K C : ι → ℝ)
    (hK : ∀ k, 0 ≤ K k) (hK₀ : 0 ≤ Real.sqrt (Fintype.card ι) * ∑ k, K k)
    (hle : ∀ k, 0 ≤ 4 * (∫ x, ‖r x k‖ ^ 2 ∂μ) + C k * (∫ x, ‖Φ x‖ ^ 2 ∂μ) -
        ∫ x, 4 * ⟪η x k, q x k⟫ ∂μ ∧
      Real.sqrt (∫ x, ‖Φ x k‖ ^ 4 ∂μ) ≤ K k * (4 * (∫ x, ‖r x k‖ ^ 2 ∂μ) +
        C k * (∫ x, ‖Φ x‖ ^ 2 ∂μ) - ∫ x, 4 * ⟪η x k, q x k⟫ ∂μ)) :
    1 / (4 * (Real.sqrt (Fintype.card ι) * ∑ k, K k + 1)) * Real.sqrt (∫ x, ‖Φ x‖ ^ 4 ∂μ) +
        ∫ x, ⟪η x, q x⟫ ∂μ ≤
      ∫ x, ‖r x‖ ^ 2 ∂μ + (∑ k, C k) / 4 * ∫ x, ‖Φ x‖ ^ 2 ∂μ := by
  have hint : ∀ f : X → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  set E := fun k => 4 * (∫ x, ‖r x k‖ ^ 2 ∂μ) + C k * (∫ x, ‖Φ x‖ ^ 2 ∂μ) -
    ∫ x, 4 * ⟪η x k, q x k⟫ ∂μ with hE
  have hsum : ∑ k, E k = 4 * (∫ x, ‖r x‖ ^ 2 ∂μ) + (∑ k, C k) * (∫ x, ‖Φ x‖ ^ 2 ∂μ) -
      4 * ∫ x, ⟪η x, q x⟫ ∂μ := by
    have h1 : ∑ k, ∫ x, ‖r x k‖ ^ 2 ∂μ = ∫ x, ‖r x‖ ^ 2 ∂μ := by
      refine (integral_finsetSum (f := fun k x => ‖r x k‖ ^ 2) _ fun k _ =>
        hint _ (((PiLp.continuous_apply 2 _ k).comp r.continuous).norm.pow 2)).symm.trans ?_
      exact integral_congr_ae (Eventually.of_forall fun x => (PiLp.norm_sq_eq_of_L2 _ _).symm)
    have h2 : ∑ k, ∫ x, 4 * ⟪η x k, q x k⟫ ∂μ = 4 * ∫ x, ⟪η x, q x⟫ ∂μ := by
      refine (integral_finsetSum (f := fun k x => 4 * ⟪η x k, q x k⟫) _ fun k _ =>
        hint _ ((((PiLp.continuous_apply 2 _ k).comp η.continuous).inner
          ((PiLp.continuous_apply 2 _ k).comp q.continuous)).const_mul 4)).symm.trans ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [PiLp.inner_apply, Finset.mul_sum])
    simp only [hE, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, h1, h2]
  set I := fun k => ∫ x, ‖Φ x k‖ ^ 4 ∂μ with hI
  have hI0 : ∀ k, 0 ≤ I k := fun k => integral_nonneg fun x => by positivity
  have hle4 : ∫ x, ‖Φ x‖ ^ 4 ∂μ ≤ (Fintype.card ι : ℝ) * ∑ k, I k := by
    have hc : ∀ k, Continuous fun x => ‖Φ x k‖ ^ 4 := fun k =>
      ((PiLp.continuous_apply 2 _ k).comp Φ.continuous).norm.pow 4
    rw [hI, ← integral_finsetSum _ fun k _ => hint _ (hc k), ← integral_const_mul]
    refine integral_mono (hint _ (Φ.continuous.norm.pow 4))
      ((hint _ (continuous_finsetSum _ fun k _ => hc k)).const_mul _) fun x => ?_
    calc ‖Φ x‖ ^ 4 = (∑ k, ‖Φ x k‖ ^ 2) ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]; ring
      _ ≤ (Fintype.card ι : ℝ) * ∑ k, (‖Φ x k‖ ^ 2) ^ 2 :=
          (sq_sum_le_card_mul_sum_sq).trans_eq (by simp)
      _ = _ := by simp only [← pow_mul]
  have hsq : ∑ k, I k ≤ (∑ k, Real.sqrt (I k)) ^ 2 := by
    refine le_trans (le_of_eq ?_) (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ =>
      Real.sqrt_nonneg (I k))
    exact Finset.sum_congr rfl fun k _ => (Real.sq_sqrt (hI0 k)).symm
  have hroot : Real.sqrt (∫ x, ‖Φ x‖ ^ 4 ∂μ) ≤
      Real.sqrt (Fintype.card ι) * (∑ k, K k) * ∑ k, E k := by
    calc Real.sqrt (∫ x, ‖Φ x‖ ^ 4 ∂μ)
        ≤ Real.sqrt ((Fintype.card ι : ℝ) * (∑ k, Real.sqrt (I k)) ^ 2) :=
          Real.sqrt_le_sqrt (hle4.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)))
      _ = Real.sqrt (Fintype.card ι) * ∑ k, Real.sqrt (I k) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)]
      _ ≤ _ := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ => (hle k).2.trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun l _ => hK l) (Finset.mem_univ k)) (hle k).1)
  have hE0 : 0 ≤ ∑ k, E k := Finset.sum_nonneg fun k _ => (hle k).1
  have hfin : 1 / (4 * (Real.sqrt (Fintype.card ι) * ∑ k, K k + 1)) *
      Real.sqrt (∫ x, ‖Φ x‖ ^ 4 ∂μ) ≤ (∑ k, E k) / 4 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [hsum] at hfin
  linarith

end SeibergWitten

namespace Manifold.SpincStructureFour.SpinorAtlas

attribute [local instance] holderTriple_four fact_one_le_four

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The fourth powers of a cut-off reading are bounded by the twisted derivatives. -/
theorem exists_sqrt_integral_cutReading_le (k : Fin 𝔄.count) :
    ∃ C, 0 ≤ C ∧ ∀ (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections),
      Real.sqrt (∫ y, ‖𝔄.cutReading k ψ y‖ ^ 4) ≤
        C * ∑ i, ∫ y, ‖twistDeriv (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI
          (fun j => formComponent (𝔄.center k) a.1 j) (𝔄.cutReading k ψ) i y‖ ^ 2 := by
  set bas := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hbas : (bas : Fin 4 → EuclideanSpace ℝ (Fin 4)) = fun i => EuclideanSpace.single i (1 : ℝ) :=
    funext fun i => by simp [bas]
  obtain ⟨C, hC⟩ := DiracSystem.exists_eLpNorm_four_le_twistDeriv (J := spinorI)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) finrank_euclideanSpace_fin bas
    inner_spinorI
  obtain ⟨χ, hχ, -, hχU, -, W, -, hKW, hW1⟩ := DiracSystem.exists_cutoff
    (𝔄.isCompact_cutSupport k) (𝔄.isOpen_image k) (𝔄.cutSupport_subset k)
  refine ⟨4 * (C : ℝ) ^ 2, by positivity, fun a ψ => ?_⟩
  set u := 𝔄.cutReading k ψ
  set α := fun j => formComponent (𝔄.center k) a.1 j
  set P := twistDeriv (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI α u with hP
  have hu := 𝔄.contDiff_cutReading k ψ
  have hus : HasCompactSupport u := (𝔄.isCompact_cutSupport k).of_isClosed_subset
    (isClosed_tsupport _) (𝔄.tsupport_cutReading k ψ)
  set α' := fun j y => χ y • α j y with hα'
  have hα'c : ∀ j, Continuous (α' j) := fun j =>
    (DiracSystem.contDiff_smul_of_contDiffOn (𝔄.isOpen_image k) hχ hχU
      ((contDiffOn_formComponent (𝔄.center k) a.2 j).mono inter_subset_left)).continuous
  have hPeq : ∀ i, twistDeriv bas spinorI α' u i = P i := fun i => funext fun y => by
    rw [hP, hbas]
    by_cases hy : y ∈ tsupport u
    · simp [twistDeriv, hα', hW1 y (hKW (𝔄.tsupport_cutReading k ψ hy))]
    · rw [DiracSystem.twistDeriv_eq_zero hy, DiracSystem.twistDeriv_eq_zero hy]
  have hPc : ∀ i, Continuous (P i) := fun i => by
    rw [← hPeq]
    exact DiracSystem.continuous_twistDeriv hα'c (hu.of_le ENat.LEInfty.out) i
  have hPs : ∀ i, HasCompactSupport (P i) := fun i => HasCompactSupport.intro hus fun y hy =>
    DiracSystem.twistDeriv_eq_zero hy i
  have h := hC u (hu.of_le ENat.LEInfty.out) hus α' hα'c
  simp only [hPeq] at h
  have hfin : ∀ i, eLpNorm (P i) 2 volume ≠ ⊤ := fun i =>
    ((hPc i).memLp_of_hasCompactSupport (hPs i)).eLpNorm_lt_top.ne
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.sum_ne_top.2 fun i _ => hfin i)) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_sum fun i _ => hfin i] at h'
  set z := fun i => (eLpNorm (P i) 2 volume).toReal
  have h4 := toReal_eLpNorm_pow (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) hu.continuous
    hus (p := 4) (by norm_num)
  have h2 : ∀ i, z i ^ 2 = ∫ y, ‖P i y‖ ^ 2 := fun i =>
    toReal_eLpNorm_pow (hPc i) (hPs i) (p := 2) two_ne_zero
  rw [Nat.cast_ofNat] at h4
  rw [← h4, show ∀ r : ℝ, r ^ 4 = (r ^ 2) ^ 2 from fun r => by ring, Real.sqrt_sq (sq_nonneg _)]
  simp only [← h2]
  calc _ ≤ ((C : ℝ) * ∑ i, z i) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h' 2
    _ ≤ (C : ℝ) ^ 2 * (4 * ∑ i, z i ^ 2) := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ((sq_sum_le_card_mul_sum_sq).trans_eq ?_) (sq_nonneg _)
        simp
    _ = _ := by ring

/-- The fourth powers of a component of a spinor field are bounded by those of its cut-off
reading. -/
theorem exists_integral_component_le [T2Space M] (k : Fin 𝔄.count) :
    ∃ C, 0 ≤ C ∧ ∀ ψ : S.plusSections,
      ∫ x, ‖𝔄.plusField ψ x k‖ ^ 4 ∂(Riemannian.volumeMeasure g) ≤
        C * ∫ y, ‖𝔄.cutReading k ψ y‖ ^ 4 := by
  obtain ⟨R, hR⟩ := (𝔄.isCompact_cutSupport k).exists_bound_of_continuousOn
    ((Riemannian.Coord.contDiffOn_volDensity (Riemannian.isMetricOn_chartMetric g
      (chart_mem_atlas (EuclideanSpace ℝ (Fin 4)) (𝔄.center k)))).continuousOn.mono
        ((𝔄.cutSupport_subset k).trans inter_subset_left))
  refine ⟨|R|, abs_nonneg _, fun ψ => ?_⟩
  have h0 : ∀ x ∉ tsupport (𝔄.cut k), ‖𝔄.plusField ψ x k‖ ^ 4 = 0 := fun x hx => by
    simp [𝔄.plusField_eq_zero ψ hx]
  have hc : Continuous fun x => ‖𝔄.plusField ψ x k‖ ^ 4 :=
    ((PiLp.continuous_apply 2 _ k).comp (𝔄.plusField ψ).continuous).norm.pow 4
  have hsub := (𝔄.tsupport_cut k).trans inter_subset_left
  obtain ⟨hd, hds⟩ := continuous_density_mul_chartExtend g (𝔄.center k)
    (isClosed_tsupport _).isCompact hsub h0 hc
  rw [← integral_density_mul_chartExtend g (𝔄.center k) hsub h0 hc, ← integral_const_mul]
  have hus : HasCompactSupport (𝔄.cutReading k ψ) := (𝔄.isCompact_cutSupport k).of_isClosed_subset
    (isClosed_tsupport _) (𝔄.tsupport_cutReading k ψ)
  have hv : Continuous fun y => ‖𝔄.cutReading k ψ y‖ ^ 4 :=
    (𝔄.contDiff_cutReading k ψ).continuous.norm.pow 4
  have hvs : HasCompactSupport fun y => ‖𝔄.cutReading k ψ y‖ ^ 4 :=
    HasCompactSupport.intro hus fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  refine integral_mono (hd.integrable_of_hasCompactSupport hds)
    ((hv.integrable_of_hasCompactSupport hvs).const_mul _) fun y => ?_
  by_cases hy : y ∈ 𝔄.cutSupport k
  · have hy' := (𝔄.cutSupport_subset k hy).1
    rw [chartExtend_chartAt _ _ hy', ← 𝔄.cutReading_apply k ψ hy']
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact ((le_abs_self _).trans (hR y hy)).trans (le_abs_self R)
  · rw [SobolevEmbedding.chartExtend_eq_zero _ h0 hy, mul_zero]
    positivity

/-- **The inequality in one frame, for the norm in `L⁴`.** -/
theorem exists_sqrt_integral_component_le [T2Space M] {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (k : Fin 𝔄.count) :
    ∃ K C : ℝ, 0 ≤ K ∧ ∀ (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections),
      let E := 4 * (∫ x, ‖(𝔄.minusField (D ψ) x +
          𝔄.cliffordField x (𝔄.formField a x) (𝔄.plusField ψ x)) k‖ ^ 2
            ∂(Riemannian.volumeMeasure g)) +
        C * (∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g)) -
        ∫ x, 4 * ⟪𝔄.curvatureField a x k,
          𝔄.quadField x (𝔄.plusField ψ x) (𝔄.plusField ψ x) k⟫ ∂(Riemannian.volumeMeasure g)
      0 ≤ E ∧ Real.sqrt (∫ x, ‖𝔄.plusField ψ x k‖ ^ 4 ∂(Riemannian.volumeMeasure g)) ≤ K * E := by
  obtain ⟨c, C, hc, -, hle⟩ := 𝔄.exists_local_le hD k
  obtain ⟨C₁, hC₁, h₁⟩ := 𝔄.exists_sqrt_integral_cutReading_le k
  obtain ⟨C₂, hC₂, h₂⟩ := 𝔄.exists_integral_component_le k
  refine ⟨Real.sqrt C₂ * C₁ / c, C, by positivity, fun a ψ => ?_⟩
  intro E
  set P₀ := ∑ i, ∫ y, ‖twistDeriv (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) spinorI
    (fun j => formComponent (𝔄.center k) a.1 j) (𝔄.cutReading k ψ) i y‖ ^ 2 with hP₀
  have hpos : 0 ≤ P₀ := Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
  have hE : c * P₀ ≤ E := le_sub_iff_add_le.2 (hle a ψ)
  refine ⟨(mul_nonneg hc.le hpos).trans hE, ?_⟩
  calc Real.sqrt (∫ x, ‖𝔄.plusField ψ x k‖ ^ 4 ∂(Riemannian.volumeMeasure g))
      ≤ Real.sqrt (C₂ * ∫ y, ‖𝔄.cutReading k ψ y‖ ^ 4) := Real.sqrt_le_sqrt (h₂ ψ)
    _ ≤ Real.sqrt C₂ * (C₁ * P₀) := by
        rw [Real.sqrt_mul hC₂]
        exact mul_le_mul_of_nonneg_left (h₁ a ψ) (Real.sqrt_nonneg _)
    _ = Real.sqrt C₂ * C₁ / c * (c * P₀) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

/-- **The Weitzenböck inequality of the monopole map.** -/
theorem exists_weitzenbock_le [T2Space M] [SecondCountableTopology M]
    [IsFiniteMeasure (Riemannian.volumeMeasure g)] {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) :
    ∃ c₀ s : ℝ, 0 < c₀ ∧ ∀ (a : smoothForms (𝓡 4) M 1) (ψ : S.plusSections),
      c₀ * ‖classes 4 (Riemannian.volumeMeasure g) 𝔄.plusField ψ‖ ^ 2 +
          ⟪classes 2 (Riemannian.volumeMeasure g) 𝔄.curvatureField a,
            fieldMul (Riemannian.volumeMeasure g) 𝔄.quadField
              (classes 4 (Riemannian.volumeMeasure g) 𝔄.plusField ψ)
              (classes 4 (Riemannian.volumeMeasure g) 𝔄.plusField ψ)⟫ ≤
        ‖classes 2 (Riemannian.volumeMeasure g) 𝔄.minusField (D ψ) +
            fieldMul (Riemannian.volumeMeasure g) 𝔄.cliffordField
              (classes 4 (Riemannian.volumeMeasure g) 𝔄.formField a)
              (classes 4 (Riemannian.volumeMeasure g) 𝔄.plusField ψ)‖ ^ 2 +
          s * ‖classes 2 (Riemannian.volumeMeasure g) 𝔄.plusField ψ‖ ^ 2 := by
  set μ := Riemannian.volumeMeasure g
  choose K C hK hle using fun k => 𝔄.exists_sqrt_integral_component_le hD k
  have hK0 : 0 ≤ Real.sqrt 𝔄.count * ∑ k, K k :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun k _ => hK k)
  refine ⟨1 / (4 * (Real.sqrt 𝔄.count * ∑ k, K k + 1)), (∑ k, C k) / 4, by positivity,
    fun a ψ => ?_⟩
  let Φ := 𝔄.plusField ψ
  let r : C(M, 𝔄.Fields) := 𝔄.minusField (D ψ) +
    ⟨fun x => 𝔄.cliffordField x (𝔄.formField a x) (Φ x),
      (𝔄.cliffordField.continuous.clm_apply (𝔄.formField a).continuous).clm_apply Φ.continuous⟩
  let q : C(M, 𝔄.Coords) := ⟨fun x => 𝔄.quadField x (Φ x) (Φ x),
    (𝔄.quadField.continuous.clm_apply Φ.continuous).clm_apply Φ.continuous⟩
  have e4 : ‖classes 4 μ 𝔄.plusField ψ‖ ^ 2 = Real.sqrt (∫ x, ‖Φ x‖ ^ 4 ∂μ) :=
    norm_toLp_four_sq Φ
  have e2 : ‖classes 2 μ 𝔄.plusField ψ‖ ^ 2 = ∫ x, ‖Φ x‖ ^ 2 ∂μ := norm_toLp_sq μ Φ
  have er : ‖classes 2 μ 𝔄.minusField (D ψ) + fieldMul μ 𝔄.cliffordField
      (classes 4 μ 𝔄.formField a) (classes 4 μ 𝔄.plusField ψ)‖ ^ 2 = ∫ x, ‖r x‖ ^ 2 ∂μ := by
    rw [← norm_toLp_sq μ r]
    congr 2
    refine (congrArg (classes 2 μ 𝔄.minusField (D ψ) + ·) (fieldMul_toLp μ _ _ _)).trans ?_
    exact (map_add (ContinuousMap.toLp 2 μ ℝ) _ _).symm
  have eq : ⟪classes 2 μ 𝔄.curvatureField a, fieldMul μ 𝔄.quadField (classes 4 μ 𝔄.plusField ψ)
      (classes 4 μ 𝔄.plusField ψ)⟫ = ∫ x, ⟪𝔄.curvatureField a x, q x⟫ ∂μ := by
    refine (congrArg (inner ℝ _) (fieldMul_toLp μ _ _ _)).trans ?_
    exact inner_toLp_two (𝔄.curvatureField a) q
  rw [e4, e2, er, eq]
  have h := weitzenbock_of_components Φ r (𝔄.curvatureField a) q K C hK (by simpa using hK0)
    fun k => hle k a ψ
  rwa [Fintype.card_fin] at h

end Manifold.SpincStructureFour.SpinorAtlas
