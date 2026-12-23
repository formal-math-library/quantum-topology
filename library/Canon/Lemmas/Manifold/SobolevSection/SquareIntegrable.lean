/-
Square integrable sections as the Sobolev space of order zero.
-/
import Canon.Lemmas.Manifold.EllipticGlobal.ExtensionRange

/-!
# Square integrable sections and the pairing with smooth sections

For a Hermitian bundle of finite rank the Sobolev space `H⁰` is the Hilbert space of square
integrable sections, the completion of the smooth sections in the `L²` product.  So every Sobolev
space maps to this Hilbert space, and the pairing with a smooth section is the product there.  It is
the only continuous extension of the `L²` product, and it is bounded by the `L²` norms.

## Main results

* `Manifold.exists_l2_equiv_sobolevSections`: the space `H⁰` is that of square integrable sections.
* `Manifold.eq_sobolevPairing`: the pairing is the only continuous extension.
* `Manifold.exists_sobolevPairing_eq_inner`: the pairing as a product of square integrable sections.
-/

open Bundle MeasureTheory Manifold UniformSpace
open scoped Manifold ContDiff ENNReal InnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- A continuous linear form on a Sobolev space that is the `L²` product with `t` on smooth sections
is the pairing with `t`. -/
theorem eq_sobolevPairing {k : ℕ} {t : contMDiffSections (𝓡 n) 𝕜 F V}
    {B : sobolevSections g 𝕜 F V k →L[𝕜] 𝕜}
    (hB : ∀ s, B (toSobolevSections g k s) = sectionInner g t s) : B = sobolevPairing g k t :=
  ContinuousLinearMap.ext <| congrFun <| sobolevSections_ext g B.continuous
    (sobolevPairing g k t).continuous fun s => by rw [hB, sobolevPairing_toSobolevSections]

variable (𝕜 F V) in
/-- **The Sobolev space of order zero** is the Hilbert space of square integrable sections. -/
theorem exists_l2_equiv_sobolevSections :
    ∃ e : Completion (L2Sections 𝕜 F V g) ≃L[𝕜] sobolevSections g 𝕜 F V 0,
      ∀ s, e (toSectionL2 g 𝕜 s) = toSobolevSections g 0 s := by
  obtain ⟨A, hA⟩ := EllipticPatch.exists_atlas (n := n) (M := M)
    (fun p => (trivializationAt F V p).baseSet)
    fun p => (trivializationAt F V p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have h := EllipticPatch.Atlas.measuresSobolev (𝕜 := 𝕜) (V₀ := V) g hA 0
  obtain ⟨C, hC, hCs⟩ := EllipticPatch.Atlas.exists_size_zero_le (𝕜 := 𝕜) (V := V) g hA
  obtain ⟨C', hC', hCs'⟩ := EllipticPatch.Atlas.exists_sqrt_sectionInner_le (𝕜 := 𝕜) (V := V) g hA
  refine exists_sobolevModel g _ (denseRange_toSectionL2 g) (fun P => ?_) ?_
  · obtain ⟨B, hB, hP⟩ := h.eLpNorm_le P
    refine ⟨(B * C).toReal, fun s => ?_⟩
    have h1 := (hP s).trans (mul_le_mul' le_rfl (hCs s))
    rw [← enorm_smoothFunToL2, ← enorm_toSectionL2, ← mul_assoc] at h1
    simpa [ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hC) enorm_ne_top) h1
  · classical
    obtain ⟨N, Q, B, hB, hQ⟩ := h.exists_size_le
    refine ⟨Finset.univ.image Q, (C' * B).toReal * N, fun s => ?_⟩
    have h1 := (hCs' s).trans (mul_le_mul' le_rfl (hQ s))
    simp only [← enorm_smoothFunToL2, ← enorm_toSectionL2, ← mul_assoc] at h1
    have h2 : ‖toSectionL2 g 𝕜 s‖ ≤ (C' * B).toReal * ∑ a, ‖smoothFunToL2 g ((Q a).1 s)‖ := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => enorm_ne_top] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC' hB)
          (ENNReal.sum_ne_top.2 fun _ _ => enorm_ne_top)) h1
    rw [mul_assoc]
    refine h2.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      Finset.single_le_sum (f := fun P : SobolevTestOperator n 𝕜 F V 0 =>
        ‖smoothFunToL2 g (P.1 s)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_image_of_mem Q (Finset.mem_univ a))).trans_eq (by simp)) ENNReal.toReal_nonneg)

variable (𝕜 F V) in
/-- Every Sobolev space maps to the Hilbert space of square integrable sections, and the pairing
with a smooth section is the product there. -/
theorem exists_sobolevPairing_eq_inner (k : ℕ) :
    ∃ ι : sobolevSections g 𝕜 F V k →L[𝕜] Completion (L2Sections 𝕜 F V g),
      (∀ s, ι (toSobolevSections g k s) = toSectionL2 g 𝕜 s) ∧
        ∀ t u, sobolevPairing g k t u = ⟪toSectionL2 g 𝕜 t, ι u⟫_𝕜 := by
  obtain ⟨e, he⟩ := exists_l2_equiv_sobolevSections g 𝕜 F V
  let ι := (e.symm : sobolevSections g 𝕜 F V 0 →L[𝕜] Completion (L2Sections 𝕜 F V g)) ∘L
    sobolevInclusion g k.zero_le
  have hι (s) : ι (toSobolevSections g k s) = toSectionL2 g 𝕜 s := by
    show e.symm (sobolevInclusion g k.zero_le (toSobolevSections g k s)) = _
    rw [sobolevInclusion_toSobolevSections, ← he, e.symm_apply_apply]
  refine ⟨ι, hι, fun t u => ?_⟩
  exact (DFunLike.congr_fun (eq_sobolevPairing g (k := k) (t := t)
    (B := (innerSL 𝕜 (toSectionL2 g 𝕜 t)) ∘L ι) fun s => by
      show ⟪toSectionL2 g 𝕜 t, ι (toSobolevSections g k s)⟫_𝕜 = _
      rw [hι, inner_toSectionL2]) u).symm

end Manifold

end
