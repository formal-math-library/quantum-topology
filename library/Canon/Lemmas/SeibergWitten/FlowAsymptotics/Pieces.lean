/-
Covers of a closed manifold by small cells.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.SobolevEmbedding.Density
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.CellCover
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Cells
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Covers of a closed manifold by small cells

A closed manifold of dimension `d` is covered by cells of size `1 / n` and of volume at least
`1 / (C nᵈ)` on which a function with mean zero is at most `C / n` times its derivatives, in mean
square.  The cells are the preimages of small convex cells in finitely many charts: on each of them
a smooth function is close to a constant by the inequality of Poincaré, whose constant is the size
of the cell, and smooth functions are dense among those with weak derivatives.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_norm_fderiv_le`: the differential in a chart is bounded by
  the derivatives along a frame.
* `SeibergWitten.FlowAsymptotics.exists_isCellCover`: the covers.
* `SeibergWitten.FlowAsymptotics.exists_eLpNorm_sub_average_le`: the inequality of Poincaré on the
  cells.
* `SeibergWitten.FlowAsymptotics.exists_pieces`: functions with mean zero on all the cells.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter MeasureTheory Module Manifold

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The differential in a chart is bounded by the derivatives along the frame. -/
theorem exists_norm_fderiv_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ y ∈ K,
      ‖fderiv ℝ (f ∘ (extChartAt I x₀).symm) y‖ ≤
        C * ‖fun i => frameDeriv e i f ((extChartAt I x₀).symm y)‖ := by
  choose c hc hcv using fun j => SobolevEmbedding.exists_coordinates he x₀ (finBasis ℝ E j)
  choose A hA using fun j i => hK.exists_bound_of_continuousOn ((hc j i).continuousOn.mono hKT)
  obtain ⟨B, hB0, hB⟩ := (finBasis ℝ E).exists_opNorm_le (F := ℝ)
  have hA0 : 0 ≤ ∑ j, ∑ i, |A j i| := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    abs_nonneg _
  refine ⟨(B * ∑ j, ∑ i, |A j i|).toNNReal, fun f hf y hy => ?_⟩
  rw [Real.coe_toNNReal _ (mul_nonneg hB0.le hA0), mul_assoc]
  refine hB (mul_nonneg hA0 (norm_nonneg _)) fun j => ?_
  set g : ι → ℝ := fun i => frameDeriv e i f ((extChartAt I x₀).symm y)
  have h1 : fderiv ℝ (f ∘ (extChartAt I x₀).symm) y (finBasis ℝ E j) = ∑ i, c j i y * g i := by
    conv_lhs => rw [← hcv j y (hKT hy), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact congrArg _ (fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ (hKT hy)
      ((hf _).mdifferentiableAt (by simp)))
  rw [h1]
  calc ‖∑ i, c j i y * g i‖ ≤ ∑ i, |A j i| * ‖g‖ := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((hA j i y hy).trans (le_abs_self _)) (norm_le_pi_norm g i)
          (norm_nonneg _) (abs_nonneg _)
    _ = (∑ i, |A j i|) * ‖g‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ∑ i, |A j i|)
        (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- An inequality of integrals of squares as one of norms. -/
private theorem eLpNorm_le_of_integral_sq_le {X F G : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [NormedAddCommGroup G] {f : X → F} {g : X → G} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) {C : ℝ≥0} (h : ∫ x, ‖f x‖ ^ 2 ∂ν ≤ (C : ℝ) ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂ν) :
    eLpNorm f 2 ν ≤ C * eLpNorm g 2 ν := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),
    hg.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal (p := C),
    ← ENNReal.ofReal_mul C.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq C.coe_nonneg]

private theorem eLpNorm_two_sq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} (f : X → V) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := ν) (p := 2) two_ne_zero

private theorem eLpNorm_two_le_mul {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ ν : Measure X} {D : ℝ≥0} (h : μ ≤ (D ^ 2 : ℝ≥0∞) • ν) (f : X → V) :
    eLpNorm f 2 μ ≤ D * eLpNorm f 2 ν := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq, ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' h le_rfl

variable (I) in
/-- The part of the domain of a chart which goes to a set. -/
private def piece (x₀ : M) (B : Set E) : Set M := (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem measurableSet_piece (x₀ : M) {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet (piece I x₀ B) := by
  have h := ((continuousOn_extChartAt (I := I) x₀).domRestrict.measurable hB)
  convert (isOpen_extChartAt_source (I := I) x₀).measurableSet.subtype_image h using 1
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨y, hy⟩, hys, rfl⟩
  · rintro ⟨⟨z, hz⟩, hzs, rfl⟩
    exact ⟨hz, hzs⟩

/-- Norms on a piece of the manifold and in the chart. -/
private theorem exists_eLpNorm_piece {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopology V] (he : IsLocalFrameOn I E ∞ e univ)
    (x₀ : M) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ {B : Set E}, MeasurableSet B → B ⊆ K → ∀ q : M → V, Continuous q →
      eLpNorm (q ∘ (extChartAt I x₀).symm) 2 ((finBasis ℝ E).addHaar.restrict B) ≤
          C * eLpNorm q 2 ((frameVolume e).restrict (piece I x₀ B)) ∧
      eLpNorm q 2 ((frameVolume e).restrict (piece I x₀ B)) ≤
          C * eLpNorm (q ∘ (extChartAt I x₀).symm) 2 ((finBasis ℝ E).addHaar.restrict B) := by
  have hS : IsCompact ((extChartAt I x₀).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)
  have hSs : (extChartAt I x₀).symm '' K ⊆ (chartAt H x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target (hKT hy)
  obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_chartExtend (V := V) he x₀ hS hSs
    (p := 2) (by simp)
  refine ⟨C, fun {B} hB hBK q hq => ?_⟩
  have hA := measurableSet_piece (I := I) x₀ hB
  obtain ⟨-, h1, h2⟩ := hC ((piece I x₀ B).indicator q) (hq.aestronglyMeasurable.indicator hA)
    fun x hx => indicator_of_notMem (fun h => hx
      ⟨extChartAt I x₀ x, hBK h.2, (extChartAt I x₀).left_inv h.1⟩) _
  have h3 : SobolevEmbedding.chartExtend I x₀ ((piece I x₀ B).indicator q) =
      B.indicator (q ∘ (extChartAt I x₀).symm) := by
    funext y
    by_cases hy : y ∈ (extChartAt I x₀).target
    · rw [SobolevEmbedding.chartExtend_apply x₀ _ hy]
      have hiff : (extChartAt I x₀).symm y ∈ piece I x₀ B ↔ y ∈ B := by
        rw [piece, mem_inter_iff, mem_preimage, (extChartAt I x₀).right_inv hy]
        exact and_iff_right ((extChartAt I x₀).map_target hy)
      by_cases hb : y ∈ B
      · rw [indicator_of_mem (hiff.2 hb), indicator_of_mem hb, Function.comp_apply]
      · rw [indicator_of_notMem (mt hiff.1 hb), indicator_of_notMem hb]
    · rw [SobolevEmbedding.chartExtend, indicator_of_notMem hy, indicator_of_notMem fun h =>
        hy (hKT (hBK h))]
  rw [h3, eLpNorm_indicator_eq_eLpNorm_restrict hA, eLpNorm_indicator_eq_eLpNorm_restrict hB]
    at h1 h2
  exact ⟨h1, h2⟩

/-- **The inequality of Poincaré on a convex piece of a chart**, with a constant which depends only
on the size of the piece. -/
private theorem exists_eLpNorm_sub_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ {B : Set E}, Convex ℝ B → (interior B).Nonempty → MeasurableSet B → B ⊆ K →
      ∀ {R : ℝ≥0}, (∀ a ∈ B, ∀ x ∈ B, ‖x - a‖ ≤ R) → ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
        ∃ c : ℝ, eLpNorm (fun x => f x - c) 2 ((frameVolume e).restrict (piece I x₀ B)) ≤
          C * R * eLpNorm (fun x i => frameDeriv e i f x) 2
            ((frameVolume e).restrict (piece I x₀ B)) := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_fderiv_le he x₀ hK hKT
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_piece (V := ℝ) he x₀ hK hKT
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_piece (V := ι → ℝ) he x₀ hK hKT
  set μ := (finBasis ℝ E).addHaar
  set D : ℝ≥0 := NNReal.sqrt (2 ^ finrank ℝ E)
  refine ⟨C₁ * D * C₀ * C₂, fun {B} hBc hBi hBm hBK {R} hR f hf => ?_⟩
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hg : Continuous fun x i => frameDeriv e i f x :=
    continuous_pi fun i => (contMDiff_frameDeriv (hei i) hf).continuous
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  have hfS : ContDiffOn ℝ ∞ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  obtain ⟨c, hc⟩ := AveragedPoincare.exists_constant μ hT isOpen_interior hBi
    (hK.isBounded.subset (interior_subset.trans hBK)) hBc.interior
    ((closure_mono interior_subset).trans ((hK.isClosed.closure_subset_iff.2 hBK).trans hKT))
    (fun a ha x hx => hR a (interior_subset ha) x (interior_subset hx)) (hfS.of_le (by simp))
  have hres : μ.restrict (interior B) = μ.restrict B :=
    Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hBc.addHaar_frontier μ))
  rw [hres] at hc
  have hfin : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.2 ((measure_mono hBK).trans_lt hK.measure_lt_top).ne
  have hmem {V : Type} [NormedAddCommGroup V] {g : E → V}
      (hg : ContinuousOn g (extChartAt I x₀).target) : MemLp g 2 (μ.restrict B) := by
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hg.mono hKT)
    exact MemLp.of_bound ((hg.mono (hBK.trans hKT)).aestronglyMeasurable hBm) A
      ((ae_restrict_mem hBm).mono fun y hy => hA y (hBK hy))
  have k1 : eLpNorm (fun y => f ((extChartAt I x₀).symm y) - c) 2 (μ.restrict B) ≤
      (R * D : ℝ≥0) * eLpNorm (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) 2 (μ.restrict B) := by
    refine eLpNorm_le_of_integral_sq_le (hmem (hfS.continuousOn.sub continuousOn_const))
      (hmem (hfS.continuousOn_fderiv_of_isOpen hT (by simp))) (hc.trans_eq ?_)
    rw [NNReal.coe_mul, mul_pow, ← NNReal.coe_pow D, NNReal.sq_sqrt, NNReal.coe_pow,
      NNReal.coe_ofNat]
  have k2 : eLpNorm (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) 2 (μ.restrict B) ≤
      C₀ * eLpNorm ((fun x i => frameDeriv e i f x) ∘ (extChartAt I x₀).symm) 2
        (μ.restrict B) :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((ae_restrict_mem hBm).mono fun y hy => hC₀ f hf y (hBK hy)) 2
  refine ⟨c, ((hC₁ hBm hBK _ (hf.continuous.sub continuous_const)).2.trans (mul_le_mul' le_rfl
    (k1.trans (mul_le_mul' le_rfl (k2.trans (mul_le_mul' le_rfl (hC₂ hBm hBK _ hg).1)))))).trans_eq
      ?_⟩
  push_cast
  ring

/-- **Small cells near a point**, on which smooth functions are nearly constant. -/
private theorem exists_cells_nhds (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) :
    ∃ W ∈ 𝓝 x₀, ∃ C : ℝ≥0, ∀ n : ℕ, n ≠ 0 → ∃ s : Finset (Set M),
      (s : Set (Set M)).PairwiseDisjoint id ∧ W ⊆ ⋃ A ∈ s, A ∧ ∀ A ∈ s, MeasurableSet A ∧
        1 ≤ C * n ^ finrank ℝ E * frameVolume e A ∧ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
          (∀ L : ℝ, (∀ x, ‖fun i => frameDeriv e i f x‖ ≤ L) → ∀ x ∈ A, ∀ y ∈ A,
            |f x - f y| ≤ C * L / n) ∧
          ∃ c : ℝ, eLpNorm (fun x => f x - c) 2 ((frameVolume e).restrict A) ≤ (C / n : ℝ≥0) *
            eLpNorm (fun x i => frameDeriv e i f x) 2 ((frameVolume e).restrict A) := by
  classical
  set p := extChartAt I x₀ x₀
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  obtain ⟨r, hr, hrT⟩ : ∃ r > 0, Metric.closedBall p (2 * r) ⊆ (extChartAt I x₀).target := by
    obtain ⟨r, hr, hrT⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds (mem_extChartAt_target x₀))
    exact ⟨r / 2, half_pos hr, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  have hK := isCompact_closedBall p (2 * r)
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_sub_le he x₀ hK hrT
  obtain ⟨C₂, hC₂⟩ := exists_cells p hr
  obtain ⟨C₃, hC₃⟩ := exists_norm_fderiv_le he x₀ hK hrT
  obtain ⟨C₄, hC₄⟩ := exists_eLpNorm_piece (V := ℝ) he x₀ hK hrT
  obtain ⟨C, h1, h2, h3⟩ : ∃ C, C₁ * C₂ ≤ C ∧ C₂ * C₄ ^ 2 ≤ C ∧ C₃ * C₂ ≤ C :=
    ⟨max (C₁ * C₂) (max (C₂ * C₄ ^ 2) (C₃ * C₂)), by simp⟩
  refine ⟨piece I x₀ (Metric.ball p r), Filter.inter_mem (extChartAt_source_mem_nhds x₀)
    ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds p hr)), C,
    fun n hn => ?_⟩
  obtain ⟨s, -, hsd, hsb, hsB⟩ := hC₂ n hn
  refine ⟨s.image (piece I x₀), ?_, fun x hx => ?_, Finset.forall_mem_image.2 fun B hB => ?_⟩
  · intro A hA A' hA' hne
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hA'
    exact ((hsd hB hB' fun h => hne (congrArg _ h)).preimage _).mono inter_subset_right
      inter_subset_right
  · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.1 (hsb hx.2)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hB, hx.1, hxB⟩
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := hsB B hB
  refine ⟨measurableSet_piece x₀ hB3, ?_, fun f hf => ⟨fun L hL x hx y hy => ?_, ?_⟩⟩
  · have h4 := pow_le_pow_left' (hC₄ hB3 hB4 (fun _ => 1) continuous_const).1 2
    rw [mul_pow, eLpNorm_two_sq, eLpNorm_two_sq] at h4
    simp only [Function.comp_apply, enorm_one, one_pow, setLIntegral_one] at h4
    refine hB6.trans ((mul_le_mul' le_rfl h4).trans ?_)
    rw [← mul_assoc, mul_right_comm (C₂ : ℝ≥0∞)]
    exact mul_le_mul' (mul_le_mul' (by exact_mod_cast h2) le_rfl) le_rfl
  · have hfT : DifferentiableOn ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn.differentiableOn (by simp)
    have h4 := hB1.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := C₃ * L)
      (fun z hz => hfT.differentiableAt (hT.mem_nhds (hrT (hB4 hz))))
      (fun z hz => (hC₃ f hf z (hB4 hz)).trans (mul_le_mul_of_nonneg_left (hL _) C₃.coe_nonneg))
      hy.2 hx.2
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x₀).left_inv hx.1,
      (extChartAt I x₀).left_inv hy.1, Real.norm_eq_abs] at h4
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x)
    refine h4.trans ((mul_le_mul_of_nonneg_left (hB5 _ hy.2 _ hx.2) (by positivity)).trans ?_)
    rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_assoc', mul_right_comm]
    gcongr
    exact_mod_cast h3
  · obtain ⟨c, hc⟩ := hC₁ hB1 hB2 hB3 hB4 hB5 f hf
    refine ⟨c, hc.trans (mul_le_mul' ?_ le_rfl)⟩
    rw [← ENNReal.coe_mul, ← mul_div_assoc]
    exact ENNReal.coe_le_coe.2 (div_le_div_of_nonneg_right h1 (by positivity))

/-- Subtracting a constant from a function with mean zero makes it larger. -/
private theorem eLpNorm_le_eLpNorm_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {v : X → ℝ} (hv : MemLp v 2 ν) (h0 : ∫ x, v x ∂ν = 0) (c : ℝ) :
    eLpNorm v 2 ν ≤ eLpNorm (fun x => v x - c) 2 ν := by
  have hc : MemLp (fun x => v x - c) 2 ν := hv.sub (memLp_const c)
  have h1 : Integrable v ν := hv.integrable one_le_two
  have h2 : Integrable (fun x => v x ^ 2) ν := hv.integrable_sq
  refine (eLpNorm_le_of_integral_sq_le (C := 1) hv hc ?_).trans_eq (one_mul _)
  have h3 (x : X) : (v x - c) ^ 2 = v x ^ 2 + (c ^ 2 - 2 * c * v x) := by ring
  simp only [h3, Real.norm_eq_abs, sq_abs, NNReal.coe_one, one_pow, one_mul]
  have h4 : Integrable (fun x => c ^ 2 - 2 * c * v x) ν := (integrable_const _).sub (h1.const_mul _)
  rw [integral_add h2 h4, integral_sub (integrable_const _) (h1.const_mul _), integral_const_mul,
    h0, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg c)

/-- The norm of a vector of functions. -/
private theorem eLpNorm_pi_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {h : ι → X → ℝ} (hh : ∀ i, AEStronglyMeasurable (h i) ν) :
    eLpNorm (fun x i => h i x) 2 ν ≤ ∑ i, eLpNorm (h i) 2 ν := by
  calc eLpNorm (fun x i => h i x) 2 ν ≤ eLpNorm (∑ i, fun x => ‖h i x‖) 2 ν := by
        refine eLpNorm_mono fun x => ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
        exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2 fun i =>
          Finset.single_le_sum (f := fun i => ‖h i x‖) (fun i _ => norm_nonneg _)
            (Finset.mem_univ i)
    _ ≤ ∑ i, eLpNorm (fun x => ‖h i x‖) 2 ν := eLpNorm_sum_le (fun i _ => (hh i).norm) one_le_two
    _ = _ := Finset.sum_congr rfl fun i _ => eLpNorm_norm _

variable [CompactSpace M]

/-- The volume of a frame in terms of another frame. -/
theorem frameVolume_le_smul (he : IsLocalFrameOn I E ∞ e univ)
    {e' : ι → (x : M) → TangentSpace I x} (he' : IsLocalFrameOn I E ∞ e' univ) {K : ℝ}
    (hK : ∀ x i j, |frameMatrix he e' x i j| ≤ K) :
    frameVolume e ≤
      ENNReal.ofReal ((Fintype.card ι).factorial • K ^ Fintype.card ι) • frameVolume e' := by
  classical
  have hm : Measurable fun x => ENNReal.ofReal (frameRatio he e' x) :=
    (contMDiff_frameRatio he he').continuous.measurable.ennreal_ofReal
  rw [frameVolume_eq_withDensity_frameRatio he he', ← withDensity_smul _ hm]
  nth_rw 1 [← withDensity_one (μ := frameVolume e)]
  refine withDensity_mono (ae_of_all _ fun x => ?_)
  have h1 := Matrix.det_le (A := frameMatrix he e' x) (abv := AbsoluteValue.abs) (hK x)
  have h2 : 0 < |(frameMatrix he e' x).det| :=
    abs_pos.2 (isUnit_det_frameMatrix he he' x).ne_zero
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (h2.le.trans h1), Pi.one_apply,
    ENNReal.one_le_ofReal, frameRatio, ← div_eq_mul_inv]
  exact (one_le_div h2).2 h1

/-- The total volume of a frame in terms of another frame. -/
theorem frameVolume_real_univ_le (he : IsLocalFrameOn I E ∞ e univ)
    {e' : ι → (x : M) → TangentSpace I x} (he' : IsLocalFrameOn I E ∞ e' univ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x i j, |frameMatrix he e' x i j| ≤ K) :
    (frameVolume e).real univ ≤
      (Fintype.card ι).factorial • K ^ Fintype.card ι * (frameVolume e').real univ := by
  have := isLocallyFiniteMeasure_frameVolume he'
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (frameVolume_le_smul he he' hK univ)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

variable [T2Space M]

/-- Functions with mean zero on a piece on which smooth functions are close to constants. -/
private theorem eLpNorm_le_of_integral_eq_zero (he : IsLocalFrameOn I E ∞ e univ) {A : Set M}
    {κ : ℝ≥0} (h : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∃ c : ℝ,
      eLpNorm (fun x => f x - c) 2 ((frameVolume e).restrict A) ≤
        κ * eLpNorm (fun x i => frameDeriv e i f x) 2 ((frameVolume e).restrict A))
    {v : M → ℝ} {g : ι → M → ℝ} (hv : MemLp v 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hvg : ∀ i, IsWeakFrameDeriv he i v (g i))
    (h0 : ∫ x in A, v x ∂frameVolume e = 0) :
    eLpNorm v 2 ((frameVolume e).restrict A) ≤
      κ * eLpNorm (fun x i => g i x) 2 ((frameVolume e).restrict A) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨w, hw, hw1, hw2⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hv hg hvg
  choose c hc using fun m => h (w m) (hw m)
  set ν := frameVolume e
  set G := eLpNorm (fun x i => g i x) 2 (ν.restrict A)
  have hwm (m : ℕ) : MemLp (w m) 2 ν :=
    (hw m).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 (m : ℕ) : eLpNorm v 2 (ν.restrict A) ≤ eLpNorm (w m - v) 2 ν +
      κ * (G + ∑ i, eLpNorm (frameDeriv e i (w m) - g i) 2 ν) := by
    have hm : AEStronglyMeasurable (v - w m) (ν.restrict A) := (hv.sub (hwm m)).1.restrict
    have hd (i : ι) : MemLp (frameDeriv e i (w m) - g i) 2 ν :=
      ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hw m)).continuous
        |>.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub (hg i)
    calc eLpNorm v 2 (ν.restrict A) ≤ eLpNorm (fun x => v x - c m) 2 (ν.restrict A) :=
          eLpNorm_le_eLpNorm_sub (hv.restrict A) h0 (c m)
      _ = eLpNorm ((v - w m) + fun x => w m x - c m) 2 (ν.restrict A) := by
          congr 1
          ext x
          simp
      _ ≤ eLpNorm (v - w m) 2 (ν.restrict A) + eLpNorm (fun x => w m x - c m) 2 (ν.restrict A) :=
          eLpNorm_add_le hm ((hwm m).sub (memLp_const (c m))).1.restrict one_le_two
      _ ≤ _ := by
          refine add_le_add ?_ ((hc m).trans (mul_le_mul' le_rfl ?_))
          · rw [eLpNorm_sub_comm]
            exact eLpNorm_mono_measure _ Measure.restrict_le_self
          · calc eLpNorm (fun x i => frameDeriv e i (w m) x) 2 (ν.restrict A)
                = eLpNorm ((fun x i => g i x) + fun x i => (frameDeriv e i (w m) - g i) x) 2
                    (ν.restrict A) := by
                  congr 1
                  ext x i
                  simp
              _ ≤ G + eLpNorm (fun x i => (frameDeriv e i (w m) - g i) x) 2 (ν.restrict A) :=
                  eLpNorm_add_le (memLp_pi_iff.2 fun i => hg i).1.restrict
                    (memLp_pi_iff.2 fun i => hd i).1.restrict one_le_two
              _ ≤ _ := add_le_add le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
                  (eLpNorm_pi_le fun i => (hd i).1))
  have h2 : Tendsto (fun m => eLpNorm (w m - v) 2 ν +
      κ * (G + ∑ i, eLpNorm (frameDeriv e i (w m) - g i) 2 ν)) atTop
        (𝓝 (0 + κ * (G + ∑ _i : ι, 0))) :=
    hw1.add (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add
      (tendsto_finsetSum _ fun i _ => hw2 i)) (.inr ENNReal.coe_ne_top))
  simpa using ge_of_tendsto' h2 h1

/-- **Covers by small cells exist**, with one constant for comparable frames. -/
theorem exists_isCellCover (he : IsLocalFrameOn I E ∞ e univ) (K : ℝ) :
    ∃ C : ℝ≥0, ∀ {e'} (he' : IsLocalFrameOn I E ∞ e' univ), IsComparable he he' K → ∀ n ≠ 0,
      ∃ s, IsCellCover he' C n s := by
  classical
  choose W hW C₁ hC₁ using exists_cells_nhds he
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun x _ => hW x
  set D : ℝ≥0 := NNReal.sqrt ((Fintype.card ι).factorial • K ^ Fintype.card ι).toNNReal
  set P : ℝ≥0 := Fintype.card ι * K.toNNReal
  set C₀ := ∑ x ∈ t, C₁ x
  obtain ⟨C, h1, h2, h3, h4⟩ :
      ∃ C : ℝ≥0, C₀ * D ^ 2 ≤ C ∧ t.card ≤ C ∧ C₀ * P ≤ C ∧ D * (C₀ * (P * D)) ≤ C :=
    ⟨max (C₀ * D ^ 2) (max t.card (max (C₀ * P) (D * (C₀ * (P * D))))), by simp⟩
  refine ⟨C, fun {e'} he' h n hn => ?_⟩
  choose s hsd hsW hs using fun x => hC₁ x n hn
  have hD : ENNReal.ofReal ((Fintype.card ι).factorial • K ^ Fintype.card ι) = (D : ℝ≥0∞) ^ 2 := by
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
    rfl
  have hu := (frameVolume_le_smul he he' h.matrix_le).trans_eq (congrArg (· • _) hD)
  have hu' := (frameVolume_le_smul he' he h.matrix_symm_le).trans_eq (congrArg (· • _) hD)
  have hP (f : M → ℝ) (x : M) :
      ‖fun i => frameDeriv e i f x‖ ≤ P * ‖fun i => frameDeriv e' i f x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [frameDeriv_eq_sum_frameMatrix_smul he' e i f x]
    refine (norm_sum_le_of_le Finset.univ fun j _ => (norm_smul _ _).trans_le (mul_le_mul
      ((h.matrix_symm_le x i j).trans (Real.le_coe_toNNReal K))
      (norm_le_pi_norm (fun i => frameDeriv e' i f x) j) (norm_nonneg _)
      (NNReal.coe_nonneg _))).trans_eq ?_
    simp [P, mul_assoc]
  have hC₀ {x} (hx : x ∈ t) : C₁ x ≤ C₀ := Finset.single_le_sum (fun _ _ => zero_le) hx
  refine ⟨t.biUnion s, fun hA => ?_, fun y => ?_, fun hA => ?_, fun g => ?_,
    fun {f} hf {L} hL0 hL {A} hA {x y} hx hy => ?_, fun {v g} hv hg hvg {A} hA h0 => ?_⟩
  · obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hA
    exact (hs x _ hx).1
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    obtain ⟨A, hA, hyA⟩ := mem_iUnion₂.1 (hsW x hyx)
    exact ⟨A, Finset.mem_biUnion.2 ⟨x, hx, hA⟩, hyA⟩
  · obtain ⟨x, hx, hxA⟩ := Finset.mem_biUnion.1 hA
    refine (hs x _ hxA).2.1.trans ((mul_le_mul' le_rfl (hu _)).trans ?_)
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, mul_right_comm (C₁ x : ℝ≥0∞)]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    exact_mod_cast (mul_le_mul' (hC₀ hx) le_rfl).trans h1
  · set F : Set M → ℝ≥0∞ := fun A => ∫⁻ y in A, g y ∂frameVolume e'
    have h5 := ENNReal.tsum_biUnion_le F t fun x => (s x : Set (Set M))
    rw [← Finset.set_biUnion_coe, ← Finset.coe_biUnion] at h5
    calc ∑ A ∈ t.biUnion s, F A ≤ ∑ x ∈ t, ∑ A ∈ s x, F A :=
          (Finset.tsum_subtype' _ F).symm.trans_le (h5.trans_eq
            (Finset.sum_congr rfl fun x _ => Finset.tsum_subtype' _ F))
      _ = ∑ x ∈ t, ∫⁻ y in ⋃ A ∈ s x, A, g y ∂frameVolume e' := Finset.sum_congr rfl fun x _ =>
          (lintegral_biUnion_finset (hsd x) (fun A hA => (hs x A hA).1) _).symm
      _ ≤ t.card • ∫⁻ y, g y ∂frameVolume e' :=
          Finset.sum_le_card_nsmul _ _ _ fun x _ => setLIntegral_le_lintegral _ _
      _ ≤ _ := by
          rw [nsmul_eq_mul]
          exact mul_le_mul' (by exact_mod_cast h2) le_rfl
  · obtain ⟨z, hz, hzA⟩ := Finset.mem_biUnion.1 hA
    refine (((hs z A hzA).2.2 f hf).1 (P * L) (fun w => (hP f w).trans ?_) x hx y hy).trans ?_
    · exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hL0).2 fun i => hL i w)
        P.coe_nonneg
    · rw [← mul_assoc]
      gcongr
      exact_mod_cast (mul_le_mul' (hC₀ hz) le_rfl).trans h3
  · obtain ⟨x, hx, hxA⟩ := Finset.mem_biUnion.1 hA
    refine eLpNorm_le_of_integral_eq_zero he' (fun f hf => ?_) hv hg hvg h0
    obtain ⟨c, hc⟩ := ((hs x A hxA).2.2 f hf).2
    have r1 := Measure.restrict_mono_measure hu' A
    have r2 := Measure.restrict_mono_measure hu A
    rw [Measure.restrict_smul] at r1 r2
    refine ⟨c, (eLpNorm_two_le_mul r1 _).trans ((mul_le_mul' le_rfl (hc.trans (mul_le_mul' le_rfl
      ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ (hP f)) 2).trans
        (mul_le_mul' le_rfl (eLpNorm_two_le_mul r2 _)))))).trans ?_)⟩
    simp only [← mul_assoc, ← ENNReal.coe_mul]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
    rw [mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ h4) zero_le
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' (hC₀ hx) le_rfl)

/-- **The inequality of Poincaré on the cells** of a cover, for functions with values in a space of
finite dimension. -/
theorem exists_eLpNorm_sub_average_le (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (C : ℝ≥0) : ∃ C' : ℝ≥0, ∀ {e : ι → (x : M) → TangentSpace I x}
      {he : IsLocalFrameOn I E ∞ e univ} {n : ℕ} {s : Finset (Set M)}, IsCellCover he C n s →
      ∀ {v : M → V} {g : ι → M → V}, MemLp v 2 (frameVolume e) →
        (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i v (g i)) → ∀ A ∈ s,
          eLpNorm (fun x => v x - ⨍ y in A, v y ∂frameVolume e) 2 ((frameVolume e).restrict A) ≤
            (C' / n : ℝ≥0) * eLpNorm (fun x i => g i x) 2 ((frameVolume e).restrict A) := by
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun k => (b.coord k).toContinuousLinearMap
  set D : ℝ≥0 := ∑ k, ‖b k‖₊ * ‖L k‖₊
  refine ⟨C * D, fun {e he n s} h {v g} hv hg hvg A hA => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set ν := (frameVolume e).restrict A
  set w : M → V := fun x => v x - ⨍ y, v y ∂ν
  have hw : MemLp w 2 (frameVolume e) := hv.sub (memLp_const _)
  have hwg (i : ι) : IsWeakFrameDeriv he i w (g i) :=
    ((hvg i).add (isWeakFrameDeriv_frameDeriv he i (contMDiff_const (c := -⨍ y, v y ∂ν)))).congr
      (.of_forall fun x => (sub_eq_add_neg _ _).symm)
      (.of_forall fun x => by simp [frameDeriv_fun_const])
  set G := eLpNorm (fun x i => g i x) 2 ν
  have h1 (k : Fin (finrank ℝ V)) :
      eLpNorm (fun x => L k (w x)) 2 ν ≤ (C / n : ℝ≥0) * (‖L k‖₊ * G) := by
    refine (h.eLpNorm_le ((L k).comp_memLp' hw) (fun i => (L k).comp_memLp' (hg i))
      (fun i => (hwg i).clm_comp (L k)) hA ?_).trans (mul_le_mul' le_rfl ?_)
    · exact ((L k).integral_comp_comm ((hw.restrict A).integrable one_le_two)).trans
        ((congrArg (L k) (integral_sub_average ν v)).trans (map_zero _))
    · refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
      refine (pi_nnnorm_le_iff).2 fun i => ((L k).le_opNNNorm (g i x)).trans ?_
      exact mul_le_mul' le_rfl (nnnorm_le_pi_nnnorm (fun i => g i x) i)
  have h2 : w = ∑ k, fun x => L k (w x) • b k := by
    funext x
    rw [Finset.sum_apply]
    exact (b.sum_repr (w x)).symm
  calc eLpNorm w 2 ν = eLpNorm (∑ k, fun x => L k (w x) • b k) 2 ν := congrArg (eLpNorm · 2 ν) h2
    _ ≤ ∑ k, eLpNorm (fun x => L k (w x) • b k) 2 ν :=
        eLpNorm_sum_le (fun k _ => ((L k).comp_memLp' (hw.restrict A)).1.smul_const _) one_le_two
    _ ≤ ∑ k, ‖b k‖₊ * ((C / n : ℝ≥0) * (‖L k‖₊ * G)) := Finset.sum_le_sum fun k _ => by
        refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun x => L k (w x))
          (c := ‖b k‖₊) (ae_of_all _ fun x => ?_) 2).trans (mul_le_mul' le_rfl (h1 k))
        rw [nnnorm_smul, mul_comm]
    _ = _ := by
        simp only [D, Finset.mul_sum, Finset.sum_div, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show C * (‖b k‖₊ * ‖L k‖₊) / n = ‖b k‖₊ * (C / n * ‖L k‖₊) by ring, ENNReal.coe_mul,
          ENNReal.coe_mul, mul_assoc, mul_assoc]

/-- **Functions with mean zero on few small pieces** of a closed manifold of dimension `d`: there
are at most `C nᵈ` sets such that every function with mean zero on each of them is bounded in mean
square by `C / n` times its derivatives. -/
theorem exists_pieces (he : IsLocalFrameOn I E ∞ e univ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ≥0, ∀ n : ℕ, n ≠ 0 → ∃ s : Finset (Set M),
      (s.card : ℝ) ≤ C * n ^ finrank ℝ E ∧ (∀ A ∈ s, MeasurableSet A) ∧
        ∀ {v : M → V} {g : ι → M → V}, MemLp v 2 (frameVolume e) →
          (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i v (g i)) →
            (∀ A ∈ s, ∫ x in A, v x ∂frameVolume e = 0) →
              eLpNorm v 2 (frameVolume e) ≤
                (C / n : ℝ≥0) * eLpNorm (fun x i => g i x) 2 (frameVolume e) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x (i j k : ι) =>
    (frameMatrix he e x i j, structureFunction he i j k x)) (continuous_pi fun i => continuous_pi
      fun j => continuous_pi fun k => (contMDiff_frameMatrix he he i j).continuous.prodMk
        (contMDiff_structureFunction he i j k).continuous).continuousOn
  have hK' (x i j k) : ‖(frameMatrix he e x i j, structureFunction he i j k x)‖ ≤ K :=
    (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      (hK x (mem_univ x))))
  obtain ⟨C, hC⟩ := exists_isCellCover he K
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_sub_average_le (I := I) (M := M) (ι := ι) V C
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set m := (frameVolume e univ).toNNReal
  refine ⟨max (C * (C * m)) (C₁ * (C + 1)), fun n hn => ?_⟩
  obtain ⟨s, hs⟩ := hC he ⟨fun x i j => (norm_fst_le _).trans (hK' x i j j),
    fun x i j => (norm_fst_le _).trans (hK' x i j j),
    fun x i j k => (norm_snd_le _).trans (hK' x i j k)⟩ n hn
  refine ⟨s, ?_, fun A => hs.measurableSet, fun {v g} hv hg hvg h0 => ?_⟩
  · have h1 : (s.card : ℝ≥0∞) ≤ C * n ^ finrank ℝ E * (C * m) := by
      calc (s.card : ℝ≥0∞) = ∑ A ∈ s, 1 := by simp
        _ ≤ ∑ A ∈ s, C * n ^ finrank ℝ E * frameVolume e A :=
            Finset.sum_le_sum fun A hA => hs.one_le hA
        _ = C * n ^ finrank ℝ E * ∑ A ∈ s, ∫⁻ x in A, 1 ∂frameVolume e := by
            simp [Finset.mul_sum]
        _ ≤ _ := mul_le_mul' le_rfl ((hs.sum_lintegral_le _).trans_eq (by simp [m]))
    have h2 : (s.card : ℝ≥0) ≤ max (C * (C * m)) (C₁ * (C + 1)) * n ^ finrank ℝ E := by
      refine le_trans (b := C * n ^ finrank ℝ E * (C * m)) (by exact_mod_cast h1) ?_
      rw [mul_right_comm]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    exact_mod_cast h2
  · have h1 : ⋃ A : s, (A : Set M) = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨A, hA, hx⟩ := hs.exists_mem x
      exact mem_iUnion.2 ⟨⟨A, hA⟩, hx⟩
    have h2 {A} (hA : A ∈ s) : eLpNorm v 2 ((frameVolume e).restrict A) ≤
        (C₁ / n : ℝ≥0) * eLpNorm (fun x i => g i x) 2 ((frameVolume e).restrict A) := by
      simpa [setAverage_eq, h0 A hA] using hC₁ hs hv hg hvg A hA
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, eLpNorm_two_sq (fun x i => g i x)]
    set F : Set M → ℝ≥0∞ := fun A => ∫⁻ x in A, ‖fun i => g i x‖ₑ ^ 2 ∂frameVolume e
    calc eLpNorm v 2 (frameVolume e) ^ 2
        = ∫⁻ x in ⋃ A : s, (A : Set M), ‖v x‖ₑ ^ 2 ∂frameVolume e := by
          rw [eLpNorm_two_sq, h1, Measure.restrict_univ]
      _ ≤ ∑ A ∈ s, ∫⁻ x in A, ‖v x‖ₑ ^ 2 ∂frameVolume e :=
          (lintegral_iUnion_le _ _).trans_eq ((tsum_fintype _).trans
            (Finset.sum_coe_sort s fun A => ∫⁻ x in A, ‖v x‖ₑ ^ 2 ∂frameVolume e))
      _ ≤ ∑ A ∈ s, (C₁ / n : ℝ≥0) ^ 2 * F A := Finset.sum_le_sum fun A hA => by
          rw [← eLpNorm_two_sq]
          exact (pow_le_pow_left' (h2 hA) 2).trans_eq (by rw [mul_pow, eLpNorm_two_sq])
      _ ≤ (C₁ / n : ℝ≥0) ^ 2 * (C * ∫⁻ x, ‖fun i => g i x‖ₑ ^ 2 ∂frameVolume e) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl (hs.sum_lintegral_le _)
      _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
          refine (mul_le_mul' le_rfl ((le_self_add (a := C)).trans
            (le_self_pow₀ (le_add_self (a := 1)) two_ne_zero))).trans ?_
          rw [← mul_pow, div_mul_eq_mul_div]
          exact pow_le_pow_left' (div_le_div_of_nonneg_right (le_max_right _ _) zero_le) 2

end SeibergWitten.FlowAsymptotics
