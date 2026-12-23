/-
Smooth fields of linear maps on Sobolev classes.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.SobolevEmbedding.Product
import Canon.Lemmas.Manifold.WeakFrameDeriv

/-!
# Smooth fields of linear maps on Sobolev classes

* `Manifold.MemFrameL2Sobolev.clm_field_of_hasCompactSupport`: smooth coefficients of compact
  support; `Manifold.MemFrameL2Sobolev.clm_field`: smooth coefficients on a closed manifold.
* `Manifold.memLp_clm_field_of_hasCompactSupport`: a continuous field of linear maps with compact
  support preserves square integrability.
* `Manifold.IsWeakFrameDeriv.clm_field`: a smooth field of linear maps obeys the rule of Leibniz.
* `Manifold.MemFrameL2Sobolev.exists_deriv_of_compact`: a function of class `L²_{k+1}` which
  vanishes outside a compact set has derivatives which vanish outside the support of a function
  equal to one near the set.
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
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [ChartedSpace H M] [CompactSpace M] in
/-- A continuous field of linear maps with compact support preserves square integrability. -/
theorem memLp_clm_field_of_hasCompactSupport [OpensMeasurableSpace M] {ν : Measure M}
    {A : M → V →L[ℝ] W} (hA : Continuous A) (hAc : HasCompactSupport A) {f : M → V}
    (hf : MemLp f 2 ν) : MemLp (fun x => A x (f x)) 2 ν := by
  have := FiniteDimensional.proper ℝ (V →L[ℝ] W)
  obtain ⟨R, hR⟩ := hAc.exists_bound_of_continuous hA
  exact hf.of_le_mul (c := R)
    ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂ hA.aestronglyMeasurable
      hf.1)
    (ae_of_all _ fun x => ((A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _)))

omit [CompactSpace M] in
/-- A smooth field of linear maps obeys the rule of Leibniz. -/
theorem IsWeakFrameDeriv.clm_field {A : M → V →L[ℝ] W} (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A)
    {i : ι} {f g : M → V} (h : IsWeakFrameDeriv he i f g)
    (hf : LocallyIntegrable f (frameVolume e)) :
    IsWeakFrameDeriv he i (fun x => A x (f x)) fun x => A x (g x) + frameDeriv e i A x (f x) :=
  h.bilin_left (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hA hf

omit [CompactSpace M] in
/-- Smooth fields of linear maps with compact support preserve the classes `L²_k`. -/
theorem MemFrameL2Sobolev.clm_field_of_hasCompactSupport {k : ℕ} {A : M → V →L[ℝ] W}
    (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A) (hAc : HasCompactSupport A) {f : M → V}
    (hf : MemFrameL2Sobolev he k f) : MemFrameL2Sobolev he k fun x => A x (f x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  induction k generalizing A f with
  | zero => exact memLp_clm_field_of_hasCompactSupport hA.continuous hAc hf
  | succ k ih =>
    obtain ⟨g, hg⟩ := hf.2
    exact ⟨memLp_clm_field_of_hasCompactSupport hA.continuous hAc hf.memLp,
      fun i x => A x (g i x) + frameDeriv e i A x (f x),
      fun i => ⟨(hg i).1.clm_field hA (hf.memLp.locallyIntegrable one_le_two),
        (ih hA hAc (hg i).2).add
          (ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hA)
            (hasCompactSupport_frameDeriv e i hAc) hf.of_succ)⟩⟩

/-- Smooth fields of linear maps preserve the classes `L²_k`. -/
theorem MemFrameL2Sobolev.clm_field {k : ℕ} {A : M → V →L[ℝ] W}
    (hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ A) {f : M → V} (hf : MemFrameL2Sobolev he k f) :
    MemFrameL2Sobolev he k fun x => A x (f x) :=
  hf.clm_field_of_hasCompactSupport hA (HasCompactSupport.of_compactSpace A)

omit [CompactSpace M] in
/-- A function of class `L²_{k+1}` which vanishes outside a compact set has derivatives which
vanish outside the support of a function equal to one near the set. -/
theorem MemFrameL2Sobolev.exists_deriv_of_compact [SigmaCompactSpace M] {k : ℕ} {K : Set M}
    (hK : IsCompact K) {f : M → V} (hf : MemFrameL2Sobolev he (k + 1) f)
    (hf0 : ∀ x ∉ K, f x = 0) :
    ∃ L : Set M, IsCompact L ∧ K ⊆ L ∧ ∃ g : ι → M → V, (∀ i, ∀ x ∉ L, g i x = 0) ∧
      ∀ i, IsWeakFrameDeriv he i f (g i) ∧ MemFrameL2Sobolev he k (g i) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨θ, hθ1, hθ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hθc : HasCompactSupport θ := HasCompactSupport.intro hL hθ0
  obtain ⟨g, hg⟩ := hf.2
  set χ : M → V →L[ℝ] V := fun x => θ x • ContinuousLinearMap.id ℝ V
  have hfθ : ∀ x, χ x (f x) = f x := fun x => by
    by_cases hx : x ∈ K
    · simp [χ, (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]
    · simp [χ, hf0 x hx]
  have hχ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ χ := θ.contMDiff.smul contMDiff_const
  have hχc : HasCompactSupport χ := hθc.smul_right
  refine ⟨L ∪ tsupport χ, hL.union hχc.isCompact,
    (hKL.trans interior_subset).trans subset_union_left,
    fun i x => χ x (g i x) + frameDeriv e i χ x (f x), fun i x hx => ?_, fun i => ⟨?_, ?_⟩⟩
  · have hx' : x ∉ tsupport χ := fun h => hx (Or.inr h)
    simp [image_eq_zero_of_notMem_tsupport hx', frameDeriv_eq_zero_of_notMem_tsupport e i hx']
  · exact ((hg i).1.clm_field hχ (hf.memLp.locallyIntegrable one_le_two)).congr
      (ae_of_all _ hfθ) (ae_eq_refl _)
  · exact ((hg i).2.clm_field_of_hasCompactSupport hχ hχc).add
      (hf.of_succ.clm_field_of_hasCompactSupport
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hχ)
        (hasCompactSupport_frameDeriv e i hχc))

end Manifold
