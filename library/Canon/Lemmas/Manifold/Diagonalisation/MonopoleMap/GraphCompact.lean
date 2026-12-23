/-
Bounded sets of the graph norm of a Dirac operator are totally bounded in square mean.
-/
import Canon.Lemmas.Analysis.DiracSystem.Compact
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.IndexBound
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.LocalEstimate

/-!
# Compactness of the graph of a Dirac operator

With the one-form zero, the inequality in a frame bounds the first derivatives of the cut-off
readings of a spinor by the spinor and its image in square mean, so the compactness of Rellich in
the charts makes bounded sets of the graph norm totally bounded in square mean.

## Main results

* `Manifold.SpincStructureFour.SpinorAtlas.totallyBounded_graph`: the compactness.
-/

open Bundle MeasureTheory Module Set Function Filter SeibergWitten
open Manifold.SobolevEmbedding (chartExtend chartExtend_eq_zero)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open DiracSystem (twistDeriv)
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- A set in which every sequence has a Cauchy subsequence is totally bounded. -/
theorem totallyBounded_of_exists_subseq_cauchy {α : Type*} [PseudoMetricSpace α] {s : Set α}
    (h : ∀ x : ℕ → α, (∀ j, x j ∈ s) → ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (x ∘ σ)) :
    TotallyBounded s := by
  classical
  by_contra hs
  rw [Metric.totallyBounded_iff] at hs
  push Not at hs
  obtain ⟨ε, hε, hfin⟩ := hs
  have hstep : ∀ t : Finset α, ∃ y ∈ s, ∀ z ∈ t, ε ≤ dist y z := fun t => by
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.1 (hfin t t.finite_toSet)
    exact ⟨y, hy, fun z hz => le_of_not_gt fun hlt => hy' (mem_iUnion₂.2 ⟨z, hz, hlt⟩)⟩
  obtain ⟨x, hxs, hx⟩ := exists_seq_of_forall_finset_exists (fun y => y ∈ s)
    (fun z y => ε ≤ dist y z)
    fun t _ => hstep t
  obtain ⟨σ, hσ, hc⟩ := h x hxs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hc ε hε
  exact absurd (hN (N + 1) N.le_succ) (not_lt.2 (hx _ _ (hσ N.lt_succ_self)))

/-- The square of the norm in square mean of the class of a continuous function. -/
theorem norm_toLp_sq {X V : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [SecondCountableTopologyEither X V]
    (μ : Measure X) [IsFiniteMeasure μ] (v : C(X, V)) :
    ‖ContinuousMap.toLp 2 μ ℝ v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) v] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

end SeibergWitten

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F]

/-- The reading of a continuous function supported in a chart is continuous. -/
theorem continuous_chartExtend (x₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) {q : M → F}
    (h0 : ∀ x ∉ S, q x = 0) (hq : Continuous q) : Continuous (chartExtend (𝓡 n) x₀ q) := by
  refine continuous_of_tsupport fun y hy => ?_
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have hy' : y ∈ φ.target :=
    chart_image_subset x₀ hsub (tsupport_chartExtend x₀ hS hsub h0 hy)
  refine ((hq.comp_continuousOn φ.continuousOn_symm).continuousAt
    (φ.open_target.mem_nhds hy')).congr ?_
  filter_upwards [φ.open_target.mem_nhds hy'] with z hz
  exact (chartExtend_chartAt x₀ q hz).symm

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Square means on a compact part of a chart bound those on the manifold. -/
theorem exists_integral_sq_le_chartExtend (x₀ : M) {S : Set M} (hS : IsCompact S)
    (hsub : S ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : M → F, Continuous q → (∀ x ∉ S, q x = 0) →
      ∫ x, ‖q x‖ ^ 2 ∂(Riemannian.volumeMeasure g) ≤
        C * ∫ y, ‖chartExtend (𝓡 n) x₀ q y‖ ^ 2 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  set ρ := Riemannian.Coord.volDensity (chartMetric g.inner φ)
  have hg := Riemannian.isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x₀)
  have hK : IsCompact (φ '' S) := isCompact_chart_image x₀ hS hsub
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((Riemannian.Coord.contDiffOn_volDensity hg).continuousOn.mono (chart_image_subset x₀ hsub))
  refine ⟨|R|, abs_nonneg R, fun q hq h0 => ?_⟩
  set u := chartExtend (𝓡 n) x₀ q
  have h0' : ∀ x ∉ S, ‖q x‖ ^ 2 = 0 := fun x hx => by simp [h0 x hx]
  have hu0 : ∀ y ∉ φ '' S, u y = 0 := fun y hy => chartExtend_eq_zero x₀ h0 hy
  have hi : Integrable fun y => ‖u y‖ ^ 2 :=
    ((continuous_chartExtend x₀ hS hsub h0 hq).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => by simp [u, hu0 y hy])
  obtain ⟨hc, hs⟩ := continuous_density_mul_chartExtend g x₀ hS hsub h0' (hq.norm.pow 2)
  rw [← integral_density_mul_chartExtend g x₀ hsub h0' (hq.norm.pow 2), ← integral_const_mul]
  refine integral_mono (hc.integrable_of_hasCompactSupport hs) (hi.const_mul _) fun y => ?_
  by_cases hy : y ∈ φ '' S
  · show ρ y * _ ≤ _
    rw [chartExtend_chartAt x₀ _ (chart_image_subset x₀ hsub hy),
      show u y = q (φ.symm y) from chartExtend_chartAt x₀ _ (chart_image_subset x₀ hsub hy)]
    exact mul_le_mul_of_nonneg_right (((le_abs_self _).trans (hR y hy)).trans (le_abs_self R))
      (sq_nonneg _)
  · show ρ y * _ ≤ _
    rw [chartExtend_eq_zero x₀ h0' hy, mul_zero]
    positivity

namespace SpincStructureFour.SpinorAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

/-- The cut-off reading is linear in the spinor. -/
theorem cutReading_sub (k : Fin 𝔄.count) (ψ ψ' : S.plusSections) (y : EuclideanSpace ℝ (Fin 4)) :
    𝔄.cutReading k (ψ - ψ') y = 𝔄.cutReading k ψ y - 𝔄.cutReading k ψ' y := by
  simp only [cutReading, SobolevEmbedding.chartExtend, map_sub]
  exact congrFun (indicator_sub' _ _ _) y

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The derivatives of a cut-off reading are bounded by the spinor and its image. -/
theorem exists_sum_integral_fderiv_cutReading_le {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (k : Fin 𝔄.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : S.plusSections,
      ∑ m, ∫ y, ‖fderiv ℝ (𝔄.cutReading k ψ) y (EuclideanSpace.single m 1)‖ ^ 2 ≤
        C * (∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g) +
          ∫ x, ‖𝔄.minusField (D ψ) x‖ ^ 2 ∂(Riemannian.volumeMeasure g)) := by
  obtain ⟨c, C, hc, hC, h⟩ := 𝔄.exists_local_le hD k
  refine ⟨(4 + C) / c, by positivity, fun ψ => ?_⟩
  have h0 := h 0 ψ
  have hform : ∀ j y, formComponent (𝔄.center k) (0 : smoothForms (𝓡 4) M 1).1 j y = 0 :=
    fun _ _ => rfl
  simp only [twistDeriv, hform, zero_smul, add_zero, map_zero, ContinuousMap.zero_apply,
    PiLp.zero_apply, inner_zero_left, mul_zero, integral_zero, _root_.zero_apply] at h0
  set P := ∫ x, ‖𝔄.plusField ψ x‖ ^ 2 ∂(Riemannian.volumeMeasure g)
  set Q := ∫ x, ‖𝔄.minusField (D ψ) x‖ ^ 2 ∂(Riemannian.volumeMeasure g)
  have hQ : ∫ x, ‖𝔄.minusField (D ψ) x k‖ ^ 2 ∂(Riemannian.volumeMeasure g) ≤ Q :=
    integral_mono (Riemannian.Global.integrable_of_continuous g
        (((PiLp.continuous_apply 2 _ k).comp (𝔄.minusField (D ψ)).continuous).norm.pow 2))
      (Riemannian.Global.integrable_of_continuous g ((𝔄.minusField (D ψ)).continuous.norm.pow 2))
      fun x => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ k) 2
  have hP0 : 0 ≤ P := integral_nonneg fun x => sq_nonneg _
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀' hc]
  nlinarith [mul_nonneg hC hQ0]

variable [SecondCountableTopology M] [IsFiniteMeasure (Riemannian.volumeMeasure g)]

/-- **Bounded sets of the graph norm of the Dirac operator are totally bounded in square mean.** -/
theorem totallyBounded_graph {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (R : ℝ) :
    TotallyBounded (classes 2 (Riemannian.volumeMeasure g) 𝔄.plusField ''
      {ψ | ‖classes 2 (Riemannian.volumeMeasure g) 𝔄.plusField ψ‖ ≤ R ∧
        ‖classes 2 (Riemannian.volumeMeasure g) 𝔄.minusField (D ψ)‖ ≤ R}) := by
  classical
  set μ := Riemannian.volumeMeasure g
  refine totallyBounded_of_exists_subseq_cauchy fun z hz => ?_
  choose ψ hψ hψz using hz
  choose C hC0 hC using fun k => 𝔄.exists_sum_integral_fderiv_cutReading_le hD k
  choose c hc0 hc using fun k => exists_integral_sq_le_chartExtend g (F := Spinor) (𝔄.center k)
    (isClosed_tsupport (𝔄.cut k)).isCompact ((𝔄.tsupport_cut k).trans inter_subset_left)
  choose c' hc'0 hc' using fun k => 𝔄.integral_sq_cutReading_le k
  set K := ⋃ k, 𝔄.cutSupport k
  have hK : IsCompact K := isCompact_iUnion 𝔄.isCompact_cutSupport
  set U : ℕ → EuclideanSpace ℝ (Fin 4) → 𝔄.Fields := fun j y =>
    WithLp.toLp 2 fun k => 𝔄.cutReading k (ψ j) y with hU
  have hUs : ∀ j, ContDiff ℝ ∞ (U j) := fun j =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 𝔄.count => Spinor).symm.contDiff.comp
      (contDiff_pi.2 fun k => 𝔄.contDiff_cutReading k (ψ j))
  have hU0 : ∀ j, ∀ y ∉ K, U j y = 0 := fun j y hy => PiLp.ext fun k =>
    image_eq_zero_of_notMem_tsupport (f := 𝔄.cutReading k (ψ j)) fun h =>
      hy (mem_iUnion.2 ⟨k, 𝔄.tsupport_cutReading k (ψ j) h⟩)
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintU : ∀ {v : EuclideanSpace ℝ (Fin 4) → Spinor}, Continuous v →
      (∀ y ∉ K, v y = 0) → Integrable fun y => ‖v y‖ ^ 2 := fun hv h0 =>
    (hv.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => by simp [h0 y hy])
  have hqc : ∀ (f : C(M, 𝔄.Fields)) (k : Fin 𝔄.count), Continuous fun x => f x k := fun f k =>
    (PiLp.continuous_apply 2 _ k).comp f.continuous
  have hbound : ∀ j, ∫ x, ‖𝔄.plusField (ψ j) x‖ ^ 2 ∂μ ≤ R ^ 2 ∧
      ∫ x, ‖𝔄.minusField (D (ψ j)) x‖ ^ 2 ∂μ ≤ R ^ 2 := fun j => by
    rw [← norm_toLp_sq, ← norm_toLp_sq]
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) (hψ j).1 2,
      pow_le_pow_left₀ (norm_nonneg _) (hψ j).2 2⟩
  have hsq : ∀ p : 𝔄.Fields, ‖p‖ ^ 2 = ∑ k, ‖p k‖ ^ 2 := fun p => PiLp.norm_sq_eq_of_L2 _ p
  set B := ∑ k, (c' k * R ^ 2 + C k * (R ^ 2 + R ^ 2))
  have hz0 : ∀ k j, ∀ y ∉ K, 𝔄.cutReading k (ψ j) y = 0 := fun k j y hy =>
    congrArg (fun p : 𝔄.Fields => p k) (hU0 j y hy)
  have h2 : ∀ j, ∫ y, ‖U j y‖ ^ 2 ≤ B := fun j => by
    simp only [hsq, hU]
    rw [integral_finsetSum _ fun k _ =>
      hintU (𝔄.contDiff_cutReading k (ψ j)).continuous (hz0 k j)]
    exact Finset.sum_le_sum fun k _ => le_add_of_le_of_nonneg
      ((hc' k (ψ j)).trans (mul_le_mul_of_nonneg_left (hbound j).1 (hc'0 k)))
      (mul_nonneg (hC0 k) (by positivity))
  have hproj : ∀ j k y v, fderiv ℝ (U j) y v k = fderiv ℝ (𝔄.cutReading k (ψ j)) y v :=
    fun j k y v => by
    have h := ((PiLp.proj 2 (fun _ : Fin 𝔄.count => Spinor) k :
      𝔄.Fields →L[ℝ] Spinor).hasFDerivAt.comp y
        ((hUs j).differentiable (by simp) y).hasFDerivAt).fderiv
    exact (congrArg (fun L : _ →L[ℝ] Spinor => L v) h).symm
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hD2 : ∀ j, ∑ m, ∫ y, ‖fderiv ℝ (U j) y (e.toBasis m)‖ ^ 2 ≤ B := fun j => by
    simp only [OrthonormalBasis.coe_toBasis, e, EuclideanSpace.basisFun_apply, hsq, hproj]
    have hi : ∀ m k, Integrable fun y =>
        ‖fderiv ℝ (𝔄.cutReading k (ψ j)) y (EuclideanSpace.single m 1)‖ ^ 2 := fun m k =>
      hintU ((((𝔄.contDiff_cutReading k (ψ j)).continuous_fderiv (by simp))).clm_apply
        continuous_const) fun y hy => by
        rw [fderiv_of_notMem_tsupport ℝ fun h => hy
          (mem_iUnion.2 ⟨k, 𝔄.tsupport_cutReading k (ψ j) h⟩)]
        rfl
    simp only [fun m => integral_finsetSum Finset.univ (fun k _ => hi m k)]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ =>
      le_add_of_nonneg_of_le (mul_nonneg (hc'0 k) (sq_nonneg R)) ?_
    exact (hC k (ψ j)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hbound j).1 (hbound j).2) (hC0 k))
  obtain ⟨σ, hσ, hcau⟩ := DiracSystem.exists_subseq_cauchy_integral_norm_sq_of_basis
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) e.toBasis hK
    (fun j => (hUs j).of_le (WithTop.coe_le_coe.2 le_top)) hU0 h2 hD2
  refine ⟨σ, hσ, Metric.cauchySeq_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (∑ k, c k) * δ < ε ^ 2 := by
    have h0 : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc0 k
    refine ⟨ε ^ 2 / ((∑ k, c k) + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨N, hN⟩ := hcau δ hδ
  refine ⟨N, fun i hi j hj => ?_⟩
  set v := ψ (σ i) - ψ (σ j)
  have hdist : dist ((z ∘ σ) i) ((z ∘ σ) j) ^ 2 = ∫ x, ‖𝔄.plusField v x‖ ^ 2 ∂μ := by
    rw [Function.comp_apply, Function.comp_apply, ← hψz, ← hψz, dist_eq_norm, ← map_sub]
    exact norm_toLp_sq μ _
  refine lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt ?_ hδε)
  rw [hdist]
  simp only [hsq]
  have hvi : ∀ k, Integrable (fun x => ‖𝔄.plusField v x k‖ ^ 2) μ := fun k =>
    hint ((hqc _ k).norm.pow 2)
  rw [integral_finsetSum _ fun k _ => hvi k, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (hc k _ (hqc _ k) fun x hx => 𝔄.plusField_eq_zero v hx).trans
    (mul_le_mul_of_nonneg_left ?_ (hc0 k))
  refine le_trans ?_ (hN i hi j hj).le
  refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) ?_ (ae_of_all _ fun y => ?_)
  · exact (((hUs _).continuous.sub (hUs _).continuous).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun y hy => by simp [hU0 _ y hy])
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine le_of_eq_of_le ?_ (PiLp.norm_apply_le (U (σ i) y - U (σ j) y) k)
    exact congrArg norm (𝔄.cutReading_sub k _ _ y)

end SpincStructureFour.SpinorAtlas

end Manifold
