/-
The gauge transformations of class `L²_2` of a closed three-manifold form a group.
-/
import Canon.SeibergWitten.Gauge
import Canon.Lemmas.Manifold.SobolevEmbedding.Product
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# The gauge group of a closed three-manifold

On a closed three-manifold with a frame a gauge transformation `γ` of class `L²_2` has weak
derivatives of class `L²_1`, hence of class `L⁴`, and is bounded; so the products of two gauge
transformations are gauge transformations again.

## Main results

* `SeibergWitten.memLp_four_of_memFrameL2Sobolev`:
  functions of class `L²_1` are of class `L⁴`.
* `SeibergWitten.memLp_two_bilin_of_memLp_four`, `SeibergWitten.memLp_bilin_of_ae_norm_le`: the
  two cases of Hölder's inequality that are used.
* `SeibergWitten.memFrameL2Sobolev_one_bilin`: bounded functions with `L⁴` derivatives multiply
  in `L²_1`.
* `SeibergWitten.isGaugeTransformation_one`, `SeibergWitten.IsGaugeTransformation.mul`: the
  group.
-/

open Set Manifold MeasureTheory Module
open scoped Manifold ContDiff ENNReal NNReal ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

section Holder

variable {μ : Measure M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- A bilinear expression in two functions of class `L⁴` is square integrable. -/
theorem memLp_two_bilin_of_memLp_four (B : V →L[ℝ] V' →L[ℝ] W) {a : M → V} {b : M → V'}
    (ha : MemLp a 4 μ) (hb : MemLp b 4 μ) : MemLp (fun x => B (a x) (b x)) 2 μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  exact MemLp.of_bilin (fun v w => B v w) ‖B‖₊ ha hb (B.aestronglyMeasurable_comp₂ ha.1 hb.1)
    (ae_of_all _ fun x => NNReal.coe_le_coe.1 (by simpa using B.le_opNorm₂ (a x) (b x)))

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- A bilinear expression in a bounded function and one of class `Lᵖ` is of class `Lᵖ`. -/
theorem memLp_bilin_of_ae_norm_le (B : V →L[ℝ] V' →L[ℝ] W) {p : ℝ≥0∞} {a : M → V} {b : M → V'}
    {C : ℝ} (ha : AEStronglyMeasurable a μ) (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) (hb : MemLp b p μ) :
    MemLp (fun x => B (a x) (b x)) p μ := by
  refine MemLp.of_le_mul (c := ‖B‖ * C) hb (B.aestronglyMeasurable_comp₂ ha hb.1) ?_
  filter_upwards [hC] with x hx
  exact (B.le_opNorm₂ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (norm_nonneg B)) (norm_nonneg _))

end Holder

variable {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  [T2Space M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weak derivatives of a function of class `L²_1`, with the Sobolev embedding: such a
function is of class `L⁴` on a closed three-manifold. -/
theorem memLp_four_of_memFrameL2Sobolev (hE : finrank ℝ E = 3) {f : M → V}
    (hf : MemFrameL2Sobolev he 1 f) : MemLp f 4 (frameVolume e) := by
  obtain ⟨h0, g, hg⟩ := hf
  obtain ⟨C, hC⟩ :=
    SobolevEmbedding.exists_eLpNorm_le_sobolev (V := V) hE he (p := 4) (by norm_num)
  exact (hC f g h0 (fun i => (hg i).2) fun i => (hg i).1).1

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Multiplication in `L²_1`.**  A bilinear expression in a bounded function and a function
of class `L²_1` is of class `L²_1` when the derivatives of the bounded one are of class
`L²_1`. -/
theorem memFrameL2Sobolev_one_bilin (hE : finrank ℝ E = 3) (B : V →L[ℝ] V' →L[ℝ] W)
    {a : M → V} {b : M → V'} {C : ℝ} (ha : MemFrameL2Sobolev he 2 a)
    (hC : ∀ᵐ x ∂frameVolume e, ‖a x‖ ≤ C) (hb : MemFrameL2Sobolev he 1 b) :
    MemFrameL2Sobolev he 1 fun x => B (a x) (b x) := by
  have hb4 := memLp_four_of_memFrameL2Sobolev hE hb
  obtain ⟨ha0, g, hg⟩ := ha
  obtain ⟨hb0, g', hg'⟩ := hb
  refine ⟨memLp_bilin_of_ae_norm_le B ha0.1 hC hb0,
    fun i x => B (g i x) (b x) + B (a x) (g' i x), fun i =>
    ⟨SobolevEmbedding.isWeakFrameDeriv_bilin he B ha0 (fun j => (hg j).2.1) (fun j => (hg j).1)
      hb0 (hg' i).2 (hg' i).1, ?_⟩⟩
  exact (memLp_two_bilin_of_memLp_four B (memLp_four_of_memFrameL2Sobolev hE (hg i).2) hb4).add
    (memLp_bilin_of_ae_norm_le B ha0.1 hC (hg' i).2)

/-- The constant `1` is a gauge transformation. -/
theorem isGaugeTransformation_one (he : IsLocalFrameOn I E ∞ e univ) :
    IsGaugeTransformation he fun _ => (1 : ℂ) :=
  ⟨memFrameL2Sobolev_of_contMDiff he 2 contMDiff_const, ae_of_all _ fun _ => norm_one⟩

omit [T2Space M] [CompactSpace M] in
/-- The pointwise conjugate of a gauge transformation is a gauge transformation. -/
theorem IsGaugeTransformation.star_mem {γ : M → ℂ} (h : IsGaugeTransformation he γ) :
    IsGaugeTransformation he fun x => (starRingEnd ℂ) (γ x) :=
  ⟨h.1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ),
    h.2.mono fun x hx => by rw [RCLike.norm_conj, hx]⟩

/-- **Products of gauge transformations.**  On a closed three-manifold the product of two gauge
transformations of class `L²_2` is one. -/
theorem IsGaugeTransformation.mul (hE : finrank ℝ E = 3) {γ δ : M → ℂ}
    (hγ : IsGaugeTransformation he γ) (hδ : IsGaugeTransformation he δ) :
    IsGaugeTransformation he fun x => γ x * δ x := by
  have hn : ∀ᵐ x ∂frameVolume e, ‖γ x * δ x‖ = 1 := by
    filter_upwards [hγ.2, hδ.2] with x hx hx'
    rw [norm_mul, hx, hx', one_mul]
  refine ⟨?_, hn⟩
  have hγb : ∀ᵐ x ∂frameVolume e, ‖γ x‖ ≤ 1 := hγ.2.mono fun x h => h.le
  have hδb : ∀ᵐ x ∂frameVolume e, ‖δ x‖ ≤ 1 := hδ.2.mono fun x h => h.le
  obtain ⟨hγ0, g, hg⟩ := hγ.1
  obtain ⟨hδ0, g', hg'⟩ := hδ.1
  refine ⟨memLp_bilin_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℂ) hγ0.1 hγb hδ0,
    fun i x => g i x * δ x + γ x * g' i x, fun i =>
    ⟨SobolevEmbedding.isWeakFrameDeriv_bilin he (ContinuousLinearMap.mul ℝ ℂ) hγ0
      (fun j => (hg j).2.1) (fun j => (hg j).1) hδ0 (hg' i).2.1 (hg' i).1, ?_⟩⟩
  exact (memFrameL2Sobolev_one_bilin hE (ContinuousLinearMap.mul ℝ ℂ).flip hδ.1 hδb (hg i).2).add
    (memFrameL2Sobolev_one_bilin hE (ContinuousLinearMap.mul ℝ ℂ) hγ.1 hγb (hg' i).2)

end SeibergWitten
