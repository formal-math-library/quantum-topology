/-
Generic linear pushes of maps into a space of twice the dimension are immersions.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Generic linear pushes

Let `f : E → P` have a differentiable differential on a set `U`, with `2 dim E ≤ dim P`.  For
almost every linear map `A : E → P` the differential of `f + A` is injective at every point of
`U`: the linear maps that fail form the image of spaces of dimension smaller than that of
`Hom (E, P)`.

## Main results

* `TopologicalFour.measure_image_eq_zero_of_finrank_lt`: differentiable images of spaces of
  smaller dimension are null.
* `TopologicalFour.ae_forall_injective_fderiv_add`: the generic pushes.
-/

open MeasureTheory Module Set

namespace TopologicalFour

/-- The image of a subset of a space under a map differentiable at its points, into a space of
larger dimension, is null. -/
theorem measure_image_eq_zero_of_finrank_lt {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ D < finrank ℝ W) {S : Set D} {Φ : D → W}
    (hΦ : ∀ z ∈ S, DifferentiableAt ℝ Φ z) : μ (Φ '' S) = 0 := by
  let p : W →ₗ[ℝ] D := (finBasis ℝ D).equivFun.symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ (Fin.castLE hdim.le) ∘ₗ (finBasis ℝ W).equivFun.toLinearMap
  let π : W →L[ℝ] D := p.toContinuousLinearMap
  have hπ : Function.Surjective π := (finBasis ℝ D).equivFun.symm.surjective.comp
    ((LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective hdim.le)).comp
      (finBasis ℝ W).equivFun.surjective)
  refine measure_mono_null (t := Φ ∘ π '' (π ⁻¹' S)) ?_ ?_
  · rw [image_comp, image_preimage_eq _ hπ]
  · refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun z => (fderiv ℝ Φ (π z)).comp π)
      (fun z hz => ((hΦ _ hz).hasFDerivAt.comp z π.hasFDerivAt).hasFDerivWithinAt) fun z _ => ?_
    by_contra hd
    have hs : Function.Surjective (fderiv ℝ Φ (π z)) := fun w =>
      ⟨π _, (LinearMap.equivOfDetNeZero _ hd).apply_symm_apply w⟩
    have := LinearMap.finrank_range_le (fderiv ℝ Φ (π z) : D →ₗ[ℝ] W)
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at this
    omega

/-- **Generic linear pushes are immersions.**  For almost every linear map `A`, the differential
of `f + A` is injective at all points of `U`. -/
theorem ae_forall_injective_fderiv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace (E →L[ℝ] P)] [BorelSpace (E →L[ℝ] P)]
    (μ : Measure (E →L[ℝ] P)) [μ.IsAddHaarMeasure] (hdim : 2 * finrank ℝ E ≤ finrank ℝ P)
    {U : Set E} {f : E → P} (hf : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ f) x) :
    ∀ᵐ A ∂μ, ∀ x ∈ U, Function.Injective ⇑(fderiv ℝ f x + A) := by
  set n := finrank ℝ E with hn
  let b := finBasis ℝ E
  let lam : Fin n → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let K : Fin n → Submodule ℝ E := fun i => LinearMap.ker (b.coord i)
  -- the projection along the basis vector onto the coordinate hyperplane
  let q : ∀ i, E →L[ℝ] K i := fun i =>
    (ContinuousLinearMap.id ℝ E - (lam i).smulRight (b i)).codRestrict (K i) fun u => by
      simp [K, lam]
  -- the maps with a kernel vector of coordinate one
  let Φ : ∀ i, E × K i × (K i →L[ℝ] P) → E →L[ℝ] P := fun i z =>
    z.2.2.comp (q i) - (lam i).smulRight (z.2.2 z.2.1 + fderiv ℝ f z.1 (b i + z.2.1))
  refine measure_mono_null (t := ⋃ i, Φ i '' {z | z.1 ∈ U}) (fun A hA => ?_)
    (measure_iUnion_null fun i => ?_)
  · simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at hA
    obtain ⟨x, hx, hni⟩ := hA
    obtain ⟨v, hv, hv0⟩ : ∃ v, (fderiv ℝ f x + A) v = 0 ∧ v ≠ 0 := by
      by_contra! h
      exact hni ((injective_iff_map_eq_zero _).2 h)
    obtain ⟨i, hi⟩ : ∃ i, b.coord i v ≠ 0 := by
      by_contra! h
      exact hv0 (b.ext_elem fun i => by simpa using h i)
    set v' : E := (b.coord i v)⁻¹ • v with hv'
    have hc : b.coord i v' = 1 := by rw [hv', map_smul, smul_eq_mul, inv_mul_cancel₀ hi]
    have hv'' : fderiv ℝ f x v' = -A v' := eq_neg_of_add_eq_zero_left <| by
      rw [hv', map_smul, map_smul, ← smul_add, ← add_apply, hv, smul_zero]
    refine mem_iUnion.2 ⟨i, ⟨x, ⟨v' - b i, ?_⟩, A.comp (K i).subtypeL⟩, hx, ?_⟩
    · simpa [K, sub_eq_zero] using hc
    · refine ContinuousLinearMap.ext fun u => ?_
      simp only [Φ, q, sub_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, add_sub_cancel, hv'']
      show A u - lam i u • A (b i) - lam i u • (A v' - A (b i) + -A v') = A u
      module
  · refine measure_image_eq_zero_of_finrank_lt μ ?_ fun z hz => ?_
    · have hK : finrank ℝ (K i) + 1 = n := by
        have h := LinearMap.finrank_range_add_finrank_ker (b.coord i)
        rw [LinearMap.range_eq_top.2 fun c => ⟨c • b i, by simp⟩, finrank_top, finrank_self] at h
        simp only [K]
        omega
      rw [finrank_prod, finrank_prod, ← LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap,
        ← LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap, Module.finrank_linearMap,
        Module.finrank_linearMap, ← hn]
      nlinarith
    · have hB : DifferentiableAt ℝ (fun w : E × K i × (K i →L[ℝ] P) => w.2.2) z :=
        ((ContinuousLinearMap.snd ℝ (K i) (K i →L[ℝ] P)).comp
          (ContinuousLinearMap.snd ℝ E (K i × (K i →L[ℝ] P)))).differentiableAt
      have hw : DifferentiableAt ℝ (fun w : E × K i × (K i →L[ℝ] P) => w.2.1) z :=
        ((ContinuousLinearMap.fst ℝ (K i) (K i →L[ℝ] P)).comp
          (ContinuousLinearMap.snd ℝ E (K i × (K i →L[ℝ] P)))).differentiableAt
      exact (hB.clm_comp (differentiableAt_const _)).sub
        ((((ContinuousLinearMap.smulRightL ℝ E P) (lam i)).differentiableAt).comp z
          ((hB.clm_apply hw).add (((hf _ hz).comp z differentiableAt_fst).clm_apply
            ((differentiableAt_const _).add ((K i).subtypeL.differentiableAt.comp z hw)))))

end TopologicalFour
