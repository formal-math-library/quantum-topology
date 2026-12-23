/-
Sequences converging in mean, with the operations that preserve the convergence.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Product
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convergence in mean of sequences of functions

A sequence of functions in `Lᵖ` converging in `Lᵖ` to a function in `Lᵖ` is recorded by
`Manifold.ConvergesInMean`.  The relation is preserved by sums, by fields of linear maps with
continuous coefficients on a compact space, and, from `L⁴` to `L²`, by fields of bilinear maps.
Integrals of scalar products of two sequences converging in `L²` converge.

## Main definitions and results

* `Manifold.ConvergesInMean`: the relation.
* `Manifold.ConvergesInMean.clm_field`, `Manifold.ConvergesInMean.bilin_field`: the operations.
* `Manifold.ConvergesInMean.tendsto_integral_inner`: the scalar products.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Manifold

variable {X : Type*} [MeasurableSpace X]

/-- The functions `F n` and `f` are of class `Lᵖ` and `F n` tends to `f` in `Lᵖ`. -/
def ConvergesInMean {V : Type*} [NormedAddCommGroup V] (p : ℝ≥0∞) (ν : Measure X)
    (F : ℕ → X → V) (f : X → V) : Prop :=
  (∀ n, MemLp (F n) p ν) ∧ MemLp f p ν ∧ Tendsto (fun n => eLpNorm (F n - f) p ν) atTop (𝓝 0)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : Measure X} {p : ℝ≥0∞}

namespace ConvergesInMean

omit [NormedSpace ℝ V] in
/-- Equal functions converge alike. -/
theorem congr {F G : ℕ → X → V} {f g : X → V} (h : ConvergesInMean p ν F f)
    (hF : ∀ n, F n =ᵐ[ν] G n) (hf : f =ᵐ[ν] g) : ConvergesInMean p ν G g :=
  ⟨fun n => (h.1 n).ae_eq (hF n), h.2.1.ae_eq hf,
    h.2.2.congr fun n => eLpNorm_congr_ae ((hF n).sub hf)⟩

omit [NormedSpace ℝ V] in
/-- A constant sequence converges. -/
theorem const {f : X → V} (hf : MemLp f p ν) : ConvergesInMean p ν (fun _ => f) f :=
  ⟨fun _ => hf, hf, by simp⟩

omit [NormedSpace ℝ V] in
/-- Sums of convergent sequences converge. -/
theorem add [Fact (1 ≤ p)] {F G : ℕ → X → V} {f g : X → V} (hF : ConvergesInMean p ν F f)
    (hG : ConvergesInMean p ν G g) : ConvergesInMean p ν (fun n => F n + G n) (f + g) := by
  refine ⟨fun n => (hF.1 n).add (hG.1 n), hF.2.1.add hG.2.1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => eLpNorm (F n - f) p ν + eLpNorm (G n - g) p ν)
    (by simpa using hF.2.2.add hG.2.2) (fun _ => zero_le) fun n => ?_
  simp only [add_sub_add_comm]
  exact eLpNorm_add_le ((hF.1 n).sub hF.2.1).1 ((hG.1 n).sub hG.2.1).1 Fact.out

/-- A continuous linear map preserves the convergence. -/
theorem clm {F : ℕ → X → V} {f : X → V} (L : V →L[ℝ] W) (hF : ConvergesInMean p ν F f) :
    ConvergesInMean p ν (fun n x => L (F n x)) fun x => L (f x) := by
  refine ⟨fun n => L.comp_memLp' (hF.1 n), L.comp_memLp' hF.2.1, ?_⟩
  refine SobolevEmbedding.tendsto_zero_of_le_mul (C := ‖L‖₊) (fun n => ?_) hF.2.2
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F n - f) (c := ‖L‖₊)
    (ae_of_all _ fun x => ?_) _).trans (le_of_eq rfl)
  simpa only [Pi.sub_apply, map_sub] using L.le_opNNNorm (F n x - f x)

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]

/-- A continuous field of linear maps on a compact space preserves the convergence. -/
theorem clm_field [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {F : ℕ → X → V} {f : X → V}
    {L : X → V →L[ℝ] W} (hL : Continuous L) (hF : ConvergesInMean p ν F f) :
    ConvergesInMean p ν (fun n x => L x (F n x)) fun x => L x (f x) := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace L).exists_bound_of_continuous hL
  have hb : ∀ (q : X → V), MemLp q p ν → MemLp (fun x => L x (q x)) p ν := fun q hq =>
    hq.of_le_mul (c := C) ((ContinuousLinearMap.apply ℝ W : V →L[ℝ] (V →L[ℝ] W) →L[ℝ] W).flip
      |>.aestronglyMeasurable_comp₂ hL.aestronglyMeasurable hq.1) (ae_of_all _ fun x =>
      ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
  refine ⟨fun n => hb _ (hF.1 n), hb _ hF.2.1, ?_⟩
  refine SobolevEmbedding.tendsto_zero_of_le_mul (C := C.toNNReal) (fun n => ?_) hF.2.2
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F n - f) (c := C.toNNReal)
    (ae_of_all _ fun x => ?_) _).trans (le_of_eq rfl)
  rw [Pi.sub_apply, Pi.sub_apply, ← map_sub, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm,
    coe_nnnorm]
  exact ((L x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC x).trans (Real.le_coe_toNNReal C)) (norm_nonneg _))

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
/-- A bilinear map carries two sequences converging in `L⁴` to one converging in `L²`. -/
theorem bilin {F : ℕ → X → V} {f : X → V} {G : ℕ → X → V'} {g : X → V'}
    (B : V →L[ℝ] V' →L[ℝ] W) (hF : ConvergesInMean 4 ν F f) (hG : ConvergesInMean 4 ν G g) :
    ConvergesInMean 2 ν (fun n x => B (F n x) (G n x)) fun x => B (f x) (g x) := by
  have h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hle : ∀ {a : X → V} {b : X → V'}, MemLp a 4 ν → MemLp b 4 ν →
      eLpNorm (fun x => B (a x) (b x)) 2 ν ≤ ‖B‖₊ * eLpNorm a 4 ν * eLpNorm b 4 ν := fun ha hb =>
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm ha.1 hb.1 (fun v w => B v w) ‖B‖₊
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 (by simpa using B.le_opNorm₂ (_ : V) (_ : V')))
  have hmem : ∀ {a : X → V} {b : X → V'}, MemLp a 4 ν → MemLp b 4 ν →
      MemLp (fun x => B (a x) (b x)) 2 ν := fun ha hb =>
    ⟨B.aestronglyMeasurable_comp₂ ha.1 hb.1, (hle ha hb).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ha.eLpNorm_lt_top) hb.eLpNorm_lt_top)⟩
  refine ⟨fun n => hmem (hF.1 n) (hG.1 n), hmem hF.2.1 hG.2.1, ?_⟩
  have hlim : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm (F n - f) 4 ν *
        (eLpNorm (G n - g) 4 ν + eLpNorm g 4 ν)
      + ‖B‖₊ * eLpNorm f 4 ν * eLpNorm (G n - g) 4 ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm (F n - f) 4 ν) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hF.2.2 (Or.inr (ENNReal.coe_ne_top (r := ‖B‖₊)))
    have h2 : Tendsto (fun n => eLpNorm (G n - g) 4 ν + eLpNorm g 4 ν) atTop
        (𝓝 (eLpNorm g 4 ν)) := by simpa using hG.2.2.add_const (eLpNorm g 4 ν)
    have h3 : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm f 4 ν * eLpNorm (G n - g) 4 ν) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hG.2.2
        (Or.inr (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖B‖₊)) hF.2.1.eLpNorm_ne_top))
    simpa using (ENNReal.Tendsto.mul h1 (Or.inr hG.2.1.eLpNorm_ne_top) h2
      (Or.inr ENNReal.zero_ne_top)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have heq : ((fun x => B (F n x) (G n x)) - fun x => B (f x) (g x)) =
      (fun x => B ((F n - f) x) (G n x)) + fun x => B (f x) ((G n - g) x) := by
    funext x
    simp
  simp only [heq]
  refine (eLpNorm_add_le (hmem ((hF.1 n).sub hF.2.1) (hG.1 n)).1
    (hmem hF.2.1 ((hG.1 n).sub hG.2.1)).1 one_le_two).trans (add_le_add ?_ ?_)
  · refine (hle ((hF.1 n).sub hF.2.1) (hG.1 n)).trans (mul_le_mul' le_rfl ?_)
    have h := eLpNorm_add_le (p := 4) ((hG.1 n).sub hG.2.1).1 hG.2.1.1 (by norm_num)
    simpa only [sub_add_cancel] using h
  · exact hle hF.2.1 ((hG.1 n).sub hG.2.1)

omit [NormedSpace ℝ V] [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
/-- Integrals of scalar products converge. -/
theorem tendsto_integral_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F G : ℕ → X → V} {f g : X → V} (hF : ConvergesInMean 2 ν F f)
    (hG : ConvergesInMean 2 ν G g) :
    Integrable (fun x => ⟪f x, g x⟫) ν ∧ (∀ n, Integrable (fun x => ⟪F n x, G n x⟫) ν) ∧
      Tendsto (fun n => ∫ x, ⟪F n x, G n x⟫ ∂ν) atTop (𝓝 (∫ x, ⟪f x, g x⟫ ∂ν)) := by
  have hint : ∀ {a b : X → V}, MemLp a 2 ν → MemLp b 2 ν → Integrable (fun x => ⟪a x, b x⟫) ν :=
    fun ha hb => (L2.integrable_inner (𝕜 := ℝ) ha.toLp hb.toLp).congr (by
      filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
      rw [h1, h2])
  have hinner : ∀ {a b : X → V} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν),
      ∫ x, ⟪a x, b x⟫ ∂ν = ⟪ha.toLp, hb.toLp⟫ := fun ha hb => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  refine ⟨hint hF.2.1 hG.2.1, fun n => hint (hF.1 n) (hG.1 n), ?_⟩
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF.1 f hF.2.1).2 hF.2.2
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hG.1 g hG.2.1).2 hG.2.2
  rw [hinner hF.2.1 hG.2.1]
  refine (h1.inner (𝕜 := ℝ) h2).congr fun n => ?_
  rw [hinner (hF.1 n) (hG.1 n)]

end ConvergesInMean

end Manifold
