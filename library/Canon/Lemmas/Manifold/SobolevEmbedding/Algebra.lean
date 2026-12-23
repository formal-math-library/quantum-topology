/-
Products of functions of higher Sobolev classes on a three-manifold with a frame.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.CompactProduct
import Canon.Lemmas.Manifold.SobolevEmbedding.Product
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra.Basic

/-!
# Sobolev multiplication in higher classes

On a manifold with a frame a smooth field of linear maps of compact support, any smooth field if
the manifold is closed, preserves every class `L²_k`.  On a closed manifold of
dimension three a smooth field of bilinear maps sends two functions of class `L²_{k+1}` to one of
class `L²_k`, and on two functions of class `L²_1` it obeys the rule of Leibniz.

## Main results

* `Manifold.MemFrameL2Sobolev.clm_field_of_hasCompactSupport`: smooth coefficients of compact
  support; `Manifold.MemFrameL2Sobolev.clm_field`: smooth coefficients on a closed manifold.
* `Manifold.MemFrameL2Sobolev.bilin_of_compact`: the multiplication `L²_{k+1} × L²_{k+1} → L²_k`
  for functions of compact support; `Manifold.MemFrameL2Sobolev.bilin_field`: on a closed manifold.
* `Manifold.SobolevEmbedding.isWeakFrameDeriv_bilin_field`: the rule of Leibniz.
-/

open MeasureTheory Set Module Filter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [ChartedSpace H M] in
/-- A continuous field of linear maps on a compact space preserves square integrability. -/
theorem memLp_clm_field [OpensMeasurableSpace M] {ν : Measure M} {A : M → V →L[ℝ] W}
    (hA : Continuous A) {f : M → V} (hf : MemLp f 2 ν) :
    MemLp (fun x => A x (f x)) 2 ν :=
  memLp_clm_field_of_hasCompactSupport hA (HasCompactSupport.of_compactSpace A) hf

omit [CompactSpace M] in
/-- In dimension three a function of class `L²_1` of compact support is of class `L⁴`. -/
theorem MemFrameL2Sobolev.memLp_four_of_compact [SigmaCompactSpace M] (hE : finrank ℝ E = 3)
    {K : Set M} (hK : IsCompact K) {f : M → V} (hf : MemFrameL2Sobolev he 1 f)
    (hf0 : ∀ x ∉ K, f x = 0) : MemLp f 4 (frameVolume e) := by
  obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_six_le_of_compact (V := V) hE he hK
  obtain ⟨hf2, g, hg⟩ := hf
  have h6 := hC f g hf2 (fun i => (hg i).2) (fun i => (hg i).1) hf0
  refine ⟨hf2.1, lt_of_le_of_lt (SobolevEmbedding.eLpNorm_four_le_interpolation hf2.1)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.eLpNorm_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h6.trans_lt ?_).ne))⟩
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
    ⟨hf2.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun i _ => (hg i).2.eLpNorm_lt_top⟩)

omit [CompactSpace M] in
/-- **The Sobolev multiplication in a compact set.**  A bilinear map sends two functions of class
`L²_{k+1}` which vanish outside a compact set to one of class `L²_k`. -/
theorem MemFrameL2Sobolev.bilin_of_compact [SigmaCompactSpace M] (hE : finrank ℝ E = 3)
    (B : V →L[ℝ] V' →L[ℝ] W) {k : ℕ} {K : Set M} (hK : IsCompact K) {f : M → V} {f' : M → V'}
    (hf : MemFrameL2Sobolev he (k + 1) f) (hf0 : ∀ x ∉ K, f x = 0)
    (hf' : MemFrameL2Sobolev he (k + 1) f') (hf'0 : ∀ x ∉ K, f' x = 0) :
    MemFrameL2Sobolev he k fun x => B (f x) (f' x) := by
  induction k generalizing f f' K with
  | zero =>
    have h := hf.memLp_four_of_compact hE hK hf0
    have h' := hf'.memLp_four_of_compact hE hK hf'0
    exact ⟨B.aestronglyMeasurable_comp₂ h.1 h'.1,
      (SobolevEmbedding.eLpNorm_bilin_coeff_le (B := fun _ => B) (fun _ => le_rfl) h.1
        h'.1).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top
          h.eLpNorm_lt_top) h'.eLpNorm_lt_top)⟩
  | succ k ih =>
    obtain ⟨L, hL, hKL, g, hg0, hg⟩ := hf.exists_deriv_of_compact hK hf0
    obtain ⟨L', hL', hKL', g', hg'0, hg'⟩ := hf'.exists_deriv_of_compact hK hf'0
    have hfL : ∀ x ∉ L ∪ L', f x = 0 := fun x hx => hf0 x fun h => hx (Or.inl (hKL h))
    have hf'L : ∀ x ∉ L ∪ L', f' x = 0 := fun x hx => hf'0 x fun h => hx (Or.inr (hKL' h))
    have hgL : ∀ i, ∀ x ∉ L ∪ L', g i x = 0 := fun i x hx => hg0 i x fun h => hx (Or.inl h)
    have hg'L : ∀ i, ∀ x ∉ L ∪ L', g' i x = 0 := fun i x hx => hg'0 i x fun h => hx (Or.inr h)
    exact ⟨(ih hK hf.of_succ hf0 hf'.of_succ hf'0).memLp,
      fun i x => B (g i x) (f' x) + B (f x) (g' i x),
      fun i => ⟨SobolevEmbedding.isWeakFrameDeriv_bilin_of_compact he B (hL.union hL') hf.memLp
        (fun j => (hg j).2.memLp) (fun j => (hg j).1) hfL hgL hf'.memLp (hg' i).2.memLp (hg' i).1,
        (ih (hL.union hL') (hg i).2 (hgL i) hf'.of_succ hf'L).add
          (ih (hL.union hL') hf.of_succ hfL (hg' i).2 (hg'L i))⟩⟩

/-- A constant bilinear map sends two functions of class `L²_{k+1}` to one of class `L²_k`. -/
theorem MemFrameL2Sobolev.bilin (hE : finrank ℝ E = 3) (B : V →L[ℝ] V' →L[ℝ] W) {k : ℕ}
    {f : M → V} {f' : M → V'} (hf : MemFrameL2Sobolev he (k + 1) f)
    (hf' : MemFrameL2Sobolev he (k + 1) f') :
    MemFrameL2Sobolev he k fun x => B (f x) (f' x) :=
  hf.bilin_of_compact hE B isCompact_univ (fun x hx => absurd (mem_univ x) hx) hf'
    fun x hx => absurd (mem_univ x) hx

/-- **The Sobolev multiplication.**  A smooth field of bilinear maps sends two functions of class
`L²_{k+1}` to one of class `L²_k`. -/
theorem MemFrameL2Sobolev.bilin_field (hE : finrank ℝ E = 3) {k : ℕ}
    {B : M → V →L[ℝ] V' →L[ℝ] W} (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V' →L[ℝ] W) ∞ B)
    {f : M → V} {f' : M → V'} (hf : MemFrameL2Sobolev he (k + 1) f)
    (hf' : MemFrameL2Sobolev he (k + 1) f') :
    MemFrameL2Sobolev he k fun x => B x (f x) (f' x) :=
  (hf.clm_field hB).bilin hE (ContinuousLinearMap.id ℝ (V' →L[ℝ] W)) hf'

namespace SobolevEmbedding

/-- The rule of Leibniz for a linear map applied to a vector, both of class `L²_1`. -/
theorem isWeakFrameDeriv_clm_apply (he : IsLocalFrameOn I E ∞ e univ) {u : M → V →L[ℝ] W}
    {du : ι → M → V →L[ℝ] W} (hu : MemLp u 2 (frameVolume e))
    (hdu : ∀ i, MemLp (du i) 2 (frameVolume e)) (hudu : ∀ i, IsWeakFrameDeriv he i u (du i))
    {f g : M → V} (hf : MemLp f 2 (frameVolume e)) (hg : MemLp g 2 (frameVolume e)) {i : ι}
    (hfg : IsWeakFrameDeriv he i f g) :
    IsWeakFrameDeriv he i (fun x => u x (f x)) fun x => du i x (f x) + u x (g x) :=
  isWeakFrameDeriv_bilin he (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hu hdu hudu hf hg hfg

/-- **The rule of Leibniz with smooth bilinear coefficients.** -/
theorem isWeakFrameDeriv_bilin_field (he : IsLocalFrameOn I E ∞ e univ)
    {B : M → V →L[ℝ] V' →L[ℝ] W} (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V' →L[ℝ] W) ∞ B)
    {f : M → V} {g : ι → M → V} (hf : MemLp f 2 (frameVolume e))
    (hg : ∀ i, MemLp (g i) 2 (frameVolume e)) (hfg : ∀ i, IsWeakFrameDeriv he i f (g i))
    {f' g' : M → V'} (hf' : MemLp f' 2 (frameVolume e)) (hg' : MemLp g' 2 (frameVolume e))
    {i : ι} (hfg' : IsWeakFrameDeriv he i f' g') :
    IsWeakFrameDeriv he i (fun x => B x (f x) (f' x)) fun x =>
      B x (g i x) (f' x) + B x (f x) (g' x) + frameDeriv e i B x (f x) (f' x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdB : ∀ j, Continuous (frameDeriv e j B) := fun j =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hB).continuous
  set u : M → V' →L[ℝ] W := fun x => B x (f x) with hu
  set du : ι → M → V' →L[ℝ] W := fun j x => B x (g j x) + frameDeriv e j B x (f x) with hdu
  have hum : MemLp u 2 (frameVolume e) := memLp_clm_field hB.continuous hf
  have hdum : ∀ j, MemLp (du j) 2 (frameVolume e) := fun j =>
    (memLp_clm_field hB.continuous (hg j)).add (memLp_clm_field (hdB j) hf)
  have hudu : ∀ j, IsWeakFrameDeriv he j u (du j) := fun j =>
    (hfg j).clm_field hB (hf.locallyIntegrable one_le_two)
  have h : IsWeakFrameDeriv he i (fun x => u x (f' x)) fun x => du i x (f' x) + u x (g' x) :=
    isWeakFrameDeriv_clm_apply he hum hdum hudu hf' hg' hfg'
  refine h.congr (ae_of_all _ fun x => rfl) (ae_of_all _ fun x => ?_)
  simp only [hu, hdu, _root_.add_apply]
  abel

end SobolevEmbedding

end Manifold
