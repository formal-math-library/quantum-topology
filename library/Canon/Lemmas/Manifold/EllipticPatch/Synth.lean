/-
Smooth sections in a patch from families of Fourier coefficients.
-/
import Canon.Geometry.Manifold.DifferentialOperator
import Canon.Lemmas.Analysis.EllipticTorus.Compact
import Canon.Lemmas.Analysis.EllipticTorus.RealCutoff
import Canon.Lemmas.Analysis.EllipticTorus.RealLinear
import Canon.Lemmas.Manifold.EllipticPatch.LocalCoeff

/-!
# Synthesis in a patch

A rapidly decreasing coefficient family and a cut-off supported in a patch give a smooth section
supported there, whose coefficients are bounded by the family in every natural order and which
recovers a section from its own coefficients.

## Main definitions

* `EllipticPatch.Patch.chartFun`: a function in the patch.
* `EllipticPatch.Patch.synth`: the section of a coefficient family.

## Main results

* `EllipticPatch.Patch.coeffs_smulFun`: cut-offs act on coefficients by convolution.
* `EllipticPatch.Patch.exists_sobNorm_coeffs_synth_le`: the bound.
* `EllipticPatch.Patch.synth_coeffs`: synthesis inverts the coefficients.
* `EllipticTorus.exists_seq_tendsto_of_sobNorm`: density of rapidly decreasing families.
-/

open Bundle Set Function Filter MeasureTheory EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]

/-- A family of finite norm is the limit of rapidly decreasing families. -/
theorem exists_seq_tendsto_of_sobNorm {s : ℤ} {c : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) :
    ∃ d : ℕ → (ι → ℤ) → V, (∀ j r, kerNorm r (d j) ≠ ⊤) ∧
      Tendsto (fun j => sobNorm s (c - d j)) atTop (𝓝 0) := by
  classical
  let S : ℕ → Finset (ι → ℤ) := fun j => (finite_setOf_weight_le (j : ℝ)).toFinset
  have hS : Tendsto S atTop atTop := tendsto_atTop_finset_of_monotone (fun i j hij n hn => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hn ⊢
    exact hn.trans (Nat.cast_le.2 hij)) fun n => ⟨⌈weight n⌉₊, by simp [S, Nat.le_ceil]⟩
  refine ⟨fun j => ∑ p ∈ S j, Pi.single p (c p), fun j r => ?_,
    (tendsto_sobNorm_sub_sum_single hc).comp hS⟩
  rw [kerNorm, tsum_eq_sum (s := S j) fun k hk => by
    simp [Finset.sum_apply, Finset.sum_pi_single, hk]]
  exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top

/-- The series of a difference. -/
theorem fourierSeries_sub [NormedSpace ℂ V] [CompleteSpace V] {c d : (ι → ℤ) → V}
    (hc : kerNorm 0 c ≠ ⊤) (hd : kerNorm 0 d ≠ ⊤) :
    fourierSeries (c - d) = fourierSeries c - fourierSeries d := funext fun x => by
  simp only [fourierSeries, Pi.sub_apply, smul_sub]
  exact (summable_character_smul hc x).tsum_sub (summable_character_smul hd x)

end EllipticTorus

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {P : Patch n M} {θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯}

/-- A function in the patch, zero outside the image. -/
def Patch.chartFun (P : Patch n M) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) : (Fin n → ℝ) → ℝ :=
  P.chart.target.indicator fun y => θ (P.chart.symm y)

/-- The value at the image of a point. -/
theorem Patch.chartFun_chart {x : M} (hx : x ∈ P.chart.source) :
    P.chartFun θ (P.chart x) = θ x := by
  rw [Patch.chartFun, indicator_of_mem (P.chart.map_source hx), P.chart.left_inv hx]

variable [CompactSpace M]

/-- The support in the patch lies in the image of the support. -/
theorem Patch.tsupport_chartFun_subset (hθ : tsupport θ ⊆ P.chart.source) :
    HasCompactSupport (P.chartFun θ) ∧ tsupport (P.chartFun θ) ⊆ P.chart '' tsupport θ ∧
      tsupport (P.chartFun θ) ⊆ P.chart.target ∧
        tsupport (P.chartFun θ) ⊆ openCube (Fin n) := by
  have hK : IsCompact (P.chart '' tsupport θ) :=
    (isClosed_tsupport θ).isCompact.image_of_continuousOn (P.chart.continuousOn.mono hθ)
  have hsub : tsupport (P.chartFun θ) ⊆ P.chart '' tsupport θ :=
    closure_minimal (fun y hy => by
      obtain ⟨hyt, hy⟩ := indicator_apply_ne_zero.1 hy
      exact ⟨_, subset_tsupport θ hy, P.chart.right_inv hyt⟩) hK.isClosed
  have ht : tsupport (P.chartFun θ) ⊆ P.chart.target := hsub.trans fun y ⟨x, hx, he⟩ =>
    he ▸ P.chart.map_source (hθ hx)
  exact ⟨hK.of_isClosed_subset isClosed_closure hsub, hsub, ht, ht.trans P.target_subset⟩

/-- The function in the patch is smooth. -/
theorem Patch.contDiff_chartFun (hθ : tsupport θ ⊆ P.chart.source) :
    ContDiff ℝ ∞ (P.chartFun θ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ tsupport (P.chartFun θ)
  · have hyt := (P.tsupport_chartFun_subset hθ).2.2.1 hy
    refine ((contMDiffOn_iff_contDiffOn.1 (θ.contMDiff.comp_contMDiffOn P.contMDiffOn_symm)
      ).contDiffAt (P.chart.open_target.mem_nhds hyt)).congr_of_eventuallyEq ?_
    exact (P.chart.open_target.eventually_mem hyt).mono fun z hz => indicator_of_mem hz _
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hy)

variable {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {e : Trivialization F (π F V)} [MemTrivializationAtlas e]

variable (𝕜) (e) in
/-- The section of a coefficient family in the patch, cut off by a function. -/
def Patch.synth (P : Patch n M) (θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (c : (Fin n → ℤ) → CoordSpace 𝕜 F) : ∀ x, V x :=
  P.unread e fun y => P.chartFun θ y • uncplx 𝕜 F (fourierSeries c y)

variable [T2Space M] (he : P.chart.source ⊆ e.baseSet) (hθ : tsupport θ ⊆ P.chart.source)
include he hθ

/-- A cut-off of a supported section acts on the coefficients by convolution. -/
theorem Patch.coeffs_smulFun {s : contMDiffSections (𝓡 n) 𝕜 F V} (hs : P.SupportedIn s.1) :
    P.coeffs 𝕜 e (contMDiffSections.smulFun θ s).1 =
      conv (scalarKer (CoordSpace 𝕜 F) (cutKer (P.chartFun θ))) (P.coeffs 𝕜 e s.1) := by
  have e1 : P.cread 𝕜 e (contMDiffSections.smulFun θ s).1 =
      fun y => (P.chartFun θ y : ℂ) • P.cread 𝕜 e s.1 y := funext fun y => by
    by_cases hy : y ∈ P.chart.target
    · simp only [Patch.cread, P.read_of_mem _ hy, contMDiffSections.smulFun_apply, Patch.chartFun,
        indicator_of_mem hy]
      rw [(e.linear 𝕜 (he (P.chart.map_target hy))).map_smul, cplx_smul, toC_ofReal]
    · simp [Patch.cread, Patch.read, Patch.chartFun, hy]
  rw [Patch.coeffs, e1]
  exact coeff_cut_smul (P.tsupport_chartFun_subset hθ).2.2.2 (P.contDiff_chartFun hθ)
    (integrableOn_unitCube (P.contDiff_cread (𝕜 := 𝕜) he s.2 hs).1.continuous)

/-- The section of a rapidly decreasing family is smooth. -/
theorem Patch.contMDiff_synth {c : (Fin n → ℤ) → CoordSpace 𝕜 F}
    (hc : ∀ r, kerNorm r c ≠ ⊤) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      fun x => TotalSpace.mk' F x (P.synth 𝕜 e θ c x) := by
  obtain ⟨hcs, -, ht, -⟩ := P.tsupport_chartFun_subset hθ
  have hsub : tsupport (fun y => P.chartFun θ y • uncplx 𝕜 F (fourierSeries c y)) ⊆
      tsupport (P.chartFun θ) := tsupport_smul_subset_left _ _
  exact P.contMDiff_unread he ((P.contDiff_chartFun hθ).smul
    ((uncplx 𝕜 F).contDiff.comp (contDiff_infty_fourierSeries hc))).contDiffOn
      (hcs.of_isClosed_subset isClosed_closure hsub) (hsub.trans ht)

omit [CompactSpace M] [T2Space M] hθ in
/-- The section of a family vanishes where the cut-off does. -/
theorem Patch.synth_eq_zero (c : (Fin n → ℤ) → CoordSpace 𝕜 F) {x : M} (hx : θ x = 0) :
    P.synth 𝕜 e θ c x = 0 := by
  by_cases hs : x ∈ P.chart.source
  · rw [Patch.synth, P.unread_of_mem _ hs, P.chartFun_chart hs, hx, zero_smul,
      ← e.symmL_apply (R := ℝ) (he hs), map_zero]
  · exact P.unread_of_notMem _ hs

/-- The section of a family is supported in the patch. -/
theorem Patch.supportedIn_synth (c : (Fin n → ℤ) → CoordSpace 𝕜 F) :
    P.SupportedIn (P.synth 𝕜 e θ c) :=
  ⟨tsupport θ, (isClosed_tsupport _).isCompact, hθ, fun _ hx =>
    P.synth_eq_zero he c (image_eq_zero_of_notMem_tsupport hx)⟩

/-- The coefficients of the section of a family are bounded by the family. -/
theorem Patch.exists_sobNorm_coeffs_synth_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ c : (Fin n → ℤ) → CoordSpace 𝕜 F, (∀ r, kerNorm r c ≠ ⊤) →
      sobNorm k (P.coeffs 𝕜 e (P.synth 𝕜 e θ c)) ≤ C * sobNorm k c := by
  obtain ⟨-, -, -, hc4⟩ := P.tsupport_chartFun_subset hθ
  obtain ⟨C, hC, hT⟩ := exists_sobNorm_coeff_comp_le (ι := Fin n)
    ((cplx 𝕜 F).comp (uncplx 𝕜 F)) k
  refine ⟨kerNorm (k : ℤ).natAbs (scalarKer (CoordSpace 𝕜 F) (cutKer (P.chartFun θ))) * C,
    ENNReal.mul_ne_top (kerNorm_scalarKer_ne_top
      (kerNorm_cutKer_ne_top hc4 (P.contDiff_chartFun hθ) _)) hC, fun c hc => ?_⟩
  have hfd : ContDiff ℝ ∞ (fourierSeries c) := contDiff_infty_fourierSeries hc
  set T : CoordSpace 𝕜 F →L[ℝ] CoordSpace 𝕜 F := (cplx 𝕜 F).comp (uncplx 𝕜 F)
  have e1 : P.cread 𝕜 e (P.synth 𝕜 e θ c) =
      fun y => (P.chartFun θ y : ℂ) • T (fourierSeries c y) := funext fun y => by
    by_cases hy : y ∈ P.chart.target
    · rw [Patch.cread, Patch.synth, P.read_unread he _ hy]
      simp only [T, ContinuousLinearMap.comp_apply, map_smul, Complex.coe_smul]
    · simp [Patch.cread, Patch.read, Patch.chartFun, hy]
  have hint : IntegrableOn (fun y => T (fourierSeries c y)) (unitCube (Fin n)) :=
    integrableOn_unitCube (T.continuous.comp hfd.continuous)
  rw [Patch.coeffs, e1, coeff_cut_smul hc4 (P.contDiff_chartFun hθ) hint, mul_assoc]
  refine (sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl ?_)
  exact (hT _ (isPeriodic_fourierSeries c) hfd).trans_eq (by rw [coeff_fourierSeries (hc 0)])

omit [CompactSpace M] [T2Space M] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] hθ in
/-- Synthesis respects differences. -/
theorem Patch.synth_sub {c d : (Fin n → ℤ) → CoordSpace 𝕜 F} (hc : kerNorm 0 c ≠ ⊤)
    (hd : kerNorm 0 d ≠ ⊤) :
    P.synth 𝕜 e θ (c - d) = P.synth 𝕜 e θ c - P.synth 𝕜 e θ d := funext fun x => by
  by_cases hs : x ∈ P.chart.source
  · simp only [Pi.sub_apply, Patch.synth, P.unread_of_mem _ hs, fourierSeries_sub hc hd,
      map_sub, smul_sub, ← e.symmL_apply (R := ℝ) (he hs)]
  · simp [Patch.synth, P.unread_of_notMem _ hs]

omit [CompactSpace M] hθ in
/-- Synthesis inverts the coefficients where the cut-off is one. -/
theorem Patch.synth_coeffs {s : contMDiffSections (𝓡 n) 𝕜 F V} (hs : P.SupportedIn s.1)
    (h : ∀ x, θ x = 1 ∨ s.1 x = 0) : P.synth 𝕜 e θ (P.coeffs 𝕜 e s.1) = s.1 := by
  obtain ⟨hd, -, hcube⟩ := P.contDiff_cread (𝕜 := 𝕜) he s.2 hs
  have hp := contDiff_periodize hcube hd
  have hfs : fourierSeries (P.coeffs 𝕜 e s.1) = periodize (P.cread 𝕜 e s.1) := by
    rw [Patch.coeffs, ← coeff_periodize hcube]
    exact (eq_fourierSeries (isPeriodic_periodize _) hp.continuous
      (kerNorm_coeff_ne_top 0 (isPeriodic_periodize _) hp)).symm
  funext x
  by_cases hx : x ∈ P.chart.source
  · rw [Patch.synth, P.unread_of_mem _ hx, hfs,
      periodize_of_mem_openCube _ (P.target_subset (P.chart.map_source hx)), P.chartFun_chart hx,
      Patch.cread, uncplx_cplx]
    rcases h x with h1 | h0
    · rw [h1, one_smul, ← P.unread_of_mem _ hx, P.unread_read he _ hx]
    · rw [← e.symmL_apply (R := ℝ) (he hx), map_smul, e.symmL_apply (R := ℝ) (he hx),
        ← P.unread_of_mem _ hx, P.unread_read he _ hx, h0, smul_zero]
  · obtain ⟨K, -, hKP, h0⟩ := hs
    rw [Patch.synth, P.unread_of_notMem _ hx, h0 x fun hK => hx (hKP hK)]

end EllipticPatch
