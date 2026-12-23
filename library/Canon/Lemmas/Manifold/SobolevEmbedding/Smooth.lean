/-
Functions of every Sobolev class on a manifold with a frame are smooth.
-/
import Canon.Lemmas.Analysis.DiracSystem.Smooth
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra
import Canon.Lemmas.Manifold.SobolevEmbedding.Reading
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smoothness from all Sobolev classes

A function of class `L²_k` cut off in a chart reads as a function with square integrable weak
derivatives of order `k` along the vectors of a basis.  So a function whose cut-offs with compact
support are of every class, such as a function of every class on a closed manifold, is almost
everywhere equal to a smooth one.

## Main results

* `Manifold.SobolevEmbedding.memSobolevOn_chartExtend`: the reading of a cut-off function.
* `Manifold.SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_smul_memFrameL2Sobolev`: smoothness.
* `Manifold.SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev`: the closed case.
-/

open MeasureTheory Set Module Function Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

noncomputable section

namespace Manifold.SobolevEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

omit [SigmaCompactSpace M] in
/-- The reading in a chart of a cut-off function of class `L²_k` has `k` square integrable weak
derivatives along the vectors of a basis. -/
theorem memSobolevOn_chartExtend (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) (k : ℕ)
    {K : Set E} {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) (hχK : extChartAt I x₀ '' tsupport χ ⊆ K)
    (hK : IsCompact K) (hχc : HasCompactSupport χ) {f : M → ℝ}
    (hf : MemFrameL2Sobolev he k f) :
    DiracSystem.MemSobolevOn (finBasis ℝ E).addHaar (finBasis ℝ E) K k
      (chartExtend I x₀ fun x => χ x * f x) := by
  induction k generalizing χ f with
  | zero =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hχc.isCompact hχs
      (p := 2) ENNReal.ofNat_ne_top
    have h0 : ∀ x ∉ tsupport χ, χ x * f x = 0 := fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨D, hD⟩ := exists_eLpNorm_mul_le (frameVolume e) hχ.continuous
      hχc 2
    obtain ⟨hm, hle⟩ := hD f hf.1
    obtain ⟨hm', hle', -⟩ := hC _ hm h0
    exact ⟨⟨hm', hle'.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)))⟩,
      fun y hy => chartExtend_eq_zero x₀ h0 fun h => hy (hχK h)⟩
  | succ k ih =>
    refine ⟨(ih hχ hχs hχK hχc hf.of_succ).memLp_and_eq_zero, fun j => ?_⟩
    obtain ⟨g, hg⟩ := hf.2
    obtain ⟨c, C, hc, -, hread⟩ := exists_reading he x₀ hχ hχc
      hχs (finBasis ℝ E j)
    obtain ⟨-, -, -, hint⟩ := hread f g hf.memLp (fun i => (hg i).2.memLp) fun i => (hg i).1
    refine ⟨fun y => ∑ i, c i y * chartExtend I x₀ (cutoffDeriv e χ f g i) y, fun ψ hψ hψc => ?_,
      DiracSystem.MemSobolevOn.sum _ fun i _ => ?_⟩
    · simpa [mul_comm] using hint ψ hψ hψc
    · have hsum : chartExtend I x₀ (cutoffDeriv e χ f g i) = fun y =>
          chartExtend I x₀ (fun x => χ x * g i x) y +
            chartExtend I x₀ (fun x => frameDeriv e i χ x * f x) y := by
        funext y
        by_cases hy : y ∈ (extChartAt I x₀).target
        · rw [chartExtend_apply _ _ hy, chartExtend_apply _ _ hy, chartExtend_apply _ _ hy,
            cutoffDeriv]
        · simp only [chartExtend, indicator_of_notMem hy, add_zero]
      have hts : tsupport (frameDeriv e i χ) ⊆ tsupport χ :=
        closure_minimal (fun x hx => by_contra fun hx' =>
          hx (frameDeriv_eq_zero_of_notMem_tsupport e i hx')) (isClosed_tsupport χ)
      have hmem := (ih hχ hχs hχK hχc (hg i).2).add
        (ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hχ)
          (hts.trans hχs) ((image_mono hts).trans hχK) (hasCompactSupport_frameDeriv e i hχc)
          hf.of_succ)
      rw [← hsum] at hmem
      exact hmem.clm_apply hK (a := fun y => c i y • ContinuousLinearMap.id ℝ ℝ)
        ((hc i).1.smul contDiff_const)

omit [SigmaCompactSpace M] in
/-- A real function of every class `L²_k` cut off in a chart is almost everywhere equal to a
smooth one. -/
theorem exists_contMDiff_ae_eq_cutoff (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) {f : M → ℝ}
    (hf : ∀ k, MemFrameL2Sobolev he k f) :
    ∃ q : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ q ∧ (fun x => χ x * f x) =ᵐ[frameVolume e] q := by
  set S := tsupport χ
  have hSs' : S ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set K := extChartAt I x₀ '' S
  have hK : IsCompact K := hχc.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt _).mono hSs')
  have hKT : K ⊆ (extChartAt I x₀).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hSs' hx)
  obtain ⟨w, hw, hwe⟩ := DiracSystem.exists_contDiff_ae_eq (finBasis ℝ E) hK fun k =>
    memSobolevOn_chartExtend he x₀ k hχ hχs subset_rfl hK hχc (hf k)
  obtain ⟨θ, hθ, hθc, hθT, -, W, -, hKW, hθW⟩ :=
    DiracSystem.exists_cutoff hK (isOpen_extChartAt_target_of_boundaryless x₀) hKT
  obtain ⟨q, hq, hqc, hqs, hqw⟩ := exists_test_function x₀ (hθ.mul hw) hθc.mul_right
    ((tsupport_mul_subset_left (f := θ) (g := w)).trans hθT)
  refine ⟨q, hq, ?_⟩
  set S' := S ∪ tsupport q
  have hS' : IsCompact S' := hχc.isCompact.union hqc.isCompact
  have hS's : S' ⊆ (chartAt H x₀).source :=
    union_subset hχs (hqs.trans (extChartAt_source I x₀).subset)
  obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS' hS's (p := 2)
    ENNReal.ofNat_ne_top
  have hd0 : ∀ x ∉ S', χ x * f x - q x = 0 := fun x hx => by
    simp only [S', mem_union, not_or] at hx
    simp [image_eq_zero_of_notMem_tsupport hx.1, image_eq_zero_of_notMem_tsupport hx.2]
  have hdm : AEStronglyMeasurable (fun x => χ x * f x - q x) (frameVolume e) :=
    (hχ.continuous.aestronglyMeasurable.mul (hf 0).1).sub hq.continuous.aestronglyMeasurable
  obtain ⟨-, -, hle⟩ := hC _ hdm hd0
  have hz : chartExtend I x₀ (fun x => χ x * f x - q x) =ᵐ[(finBasis ℝ E).addHaar] 0 := by
    filter_upwards [hwe] with y hy
    by_cases hyT : y ∈ (extChartAt I x₀).target
    · rw [chartExtend_apply _ _ hyT] at hy ⊢
      rw [hqw y hyT, Pi.zero_apply, ← hy]
      by_cases hyK : y ∈ K
      · rw [hθW y (hKW hyK), one_mul, sub_self]
      · have hf0 : χ ((extChartAt I x₀).symm y) * f ((extChartAt I x₀).symm y) = 0 := by
          rw [image_eq_zero_of_notMem_tsupport (f := χ) fun h =>
            hyK ⟨_, h, (extChartAt I x₀).right_inv hyT⟩, zero_mul]
        rw [hy, hf0, mul_zero, sub_self]
    · exact indicator_of_notMem hyT _
  rw [eLpNorm_congr_ae hz, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
    eLpNorm_eq_zero_iff hdm two_ne_zero] at hle
  filter_upwards [hle] with x hx using sub_eq_zero.1 hx

/-- A real function whose cut-offs with compact support are of every class `L²_k` is almost
everywhere equal to a smooth one. -/
theorem exists_contMDiff_ae_eq_of_forall_smul_memFrameL2Sobolev_real
    (he : IsLocalFrameOn I E ∞ e univ) {f : M → ℝ}
    (hf : ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ → HasCompactSupport θ →
      ∀ k, MemFrameL2Sobolev he k fun x => θ x • f x) :
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ f =ᵐ[frameVolume e] f₀ := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := isOpenPosMeasure_frameVolume he
  choose L hL hxL hLs using fun x : M =>
    exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x => interior (L x)) (fun x => isOpen_interior) fun x _ => mem_iUnion.2 ⟨x, hxL x⟩
  have hρL : ∀ c, tsupport (ρ c) ⊆ L c := fun c => (hρ c).trans interior_subset
  have hρc : ∀ c, HasCompactSupport (ρ c) := fun c =>
    (hL c).of_isClosed_subset (isClosed_tsupport _) (hρL c)
  have hlocal : ∀ c, ∃ q : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ q ∧
      (fun x => ρ c x * f x) =ᵐ[frameVolume e] q ∧ support q ⊆ tsupport (ρ c) := by
    intro c
    obtain ⟨L', hL', hLL'⟩ := exists_compact_superset (hL c)
    obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
      (n := (⊤ : ℕ∞)) (hL c).isClosed hLL'
    obtain ⟨q, hq, hqe⟩ := exists_contMDiff_ae_eq_cutoff he c (ρ c).contMDiff (hρc c)
      ((hρL c).trans (hLs c)) (hf θ θ.contMDiff (HasCompactSupport.intro hL' hθ0))
    have hqe' : (fun x => ρ c x * f x) =ᵐ[frameVolume e] q := by
      refine (EventuallyEq.of_eq (funext fun x => ?_)).trans hqe
      by_cases hx : x ∈ tsupport (ρ c)
      · rw [(hθ1.filter_mono (nhds_le_nhdsSet (hρL c hx))).self_of_nhds, one_smul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    refine ⟨q, hq, hqe', fun x hx => by_contra fun hx' => hx ?_⟩
    refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) (g := fun _ => (0 : ℝ)) ?_
      (isClosed_tsupport _).isOpen_compl hq.continuous.continuousOn continuousOn_const hx'
    filter_upwards [ae_restrict_of_ae hqe',
      ae_restrict_mem (isClosed_tsupport (ρ c)).isOpen_compl.measurableSet] with y hy hys
    rw [← hy, image_eq_zero_of_notMem_tsupport (f := ρ c) hys, zero_mul]
  choose q hq hqe hqs using hlocal
  refine ⟨fun x => ∑ᶠ c, q c x,
    contMDiff_finsum hq (ρ.locallyFinite.closure.subset hqs), ?_⟩
  rw [← Measure.restrict_univ (μ := frameVolume e), ← iUnion_compactCovering M]
  refine ae_restrict_iUnion_iff _ _ |>.2 fun n => ?_
  have hfin : {c | (closure (support (ρ c)) ∩ compactCovering M n).Nonempty}.Finite :=
    ρ.locallyFinite.closure.finite_nonempty_inter_compact (isCompact_compactCovering M n)
  filter_upwards [ae_restrict_of_ae ((hfin.toFinset.eventually_all).2 fun c _ => hqe c),
    ae_restrict_mem (isCompact_compactCovering M n).measurableSet] with x hx hxn
  have hc : ∀ {c}, x ∈ closure (support (ρ c)) → c ∈ hfin.toFinset := fun {c} h =>
    hfin.mem_toFinset.2 ⟨x, h, hxn⟩
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc' => hc (hqs c hc'),
    ← Finset.sum_congr rfl hx, ← Finset.sum_mul, ← finsum_eq_sum_of_support_subset
      (s := hfin.toFinset) _ fun c hc' => hc (subset_closure hc'),
    ρ.sum_eq_one (mem_univ x), one_mul]

/-- **Smoothness.**  A function with values in a finite-dimensional space on a manifold with a
frame whose cut-offs with compact support are of every class `L²_k` is almost everywhere equal to
a smooth one. -/
theorem exists_contMDiff_ae_eq_of_forall_smul_memFrameL2Sobolev {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) {f : M → V}
    (hf : ∀ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ → HasCompactSupport θ →
      ∀ k, MemFrameL2Sobolev he k fun x => θ x • f x) :
    ∃ f₀ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f₀ ∧ f =ᵐ[frameVolume e] f₀ := by
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun j => (b.coord j).toContinuousLinearMap
  choose q hq hqe using fun j =>
    exists_contMDiff_ae_eq_of_forall_smul_memFrameL2Sobolev_real he (f := fun x => L j (f x))
      fun θ hθ hθc k => by simpa using (hf θ hθ hθc k).clm_comp (L j)
  refine ⟨fun x => ∑ j, q j x • b j, ContMDiff.sum fun j _ => (hq j).smul contMDiff_const, ?_⟩
  filter_upwards [eventually_all.2 hqe] with x hx
  simp only [← hx]
  exact (b.sum_repr (f x)).symm

omit [SigmaCompactSpace M] in
/-- **Smoothness on a closed manifold.**  On a closed manifold with a frame a function with values
in a finite-dimensional space of every class `L²_k` is almost everywhere equal to a smooth one. -/
theorem exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev [CompactSpace M] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) {f : M → V} (hf : ∀ k, MemFrameL2Sobolev he k f) :
    ∃ f₀ : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f₀ ∧ f =ᵐ[frameVolume e] f₀ :=
  exists_contMDiff_ae_eq_of_forall_smul_memFrameL2Sobolev he fun θ hθ _ k =>
    (hf k).clm_field (A := fun x => θ x • ContinuousLinearMap.id ℝ V) (hθ.smul contMDiff_const)

end Manifold.SobolevEmbedding
