/-
General position for maps between vector spaces, by weighted translations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Generic weighted translations

Let `f : E → P` and `g : F → P` be differentiable on subsets `U` and `V` of finite-dimensional
spaces with `dim E + dim F ≤ dim P`, and let `ρ` and `σ` be weights on them.  For almost every
vector `a`, the maps `f + ρ • a` and `g + σ • a` meet transversally at all pairs `x ∈ U`, `y ∈ V`
with different weights; if the sum of the dimensions is smaller, they do not meet there at all.
With `g = f` and `σ = ρ` these are the double points of a pushed map, with `σ = 0` its meetings
with a map that is kept fixed.

## Main results

* `TopologicalFour.ae_forall_surjective_of_meet`: the transversality.
* `TopologicalFour.ae_forall_ne_of_finrank_lt`: the disjointness below the critical dimension.
-/

open MeasureTheory Module Set
open scoped Topology

namespace TopologicalFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]

omit [MeasurableSpace P] [BorelSpace P] in
/-- An endomorphism of a finite-dimensional space which is not surjective has determinant
zero. -/
theorem det_eq_zero_of_not_surjective {L : P →L[ℝ] P} (h : ¬Function.Surjective L) :
    L.det = 0 := by
  by_contra hd
  refine h (LinearMap.range_eq_top.1 ?_)
  exact LinearMap.range_eq_top.2 (LinearMap.equivOfDetNeZero (L : P →ₗ[ℝ] P) hd).surjective

/-- **Generic meetings are transverse.**  For almost every `a`, wherever `f + ρ • a` and
`g + σ • a` take one value at points with different weights, the sum of their differentials is
onto. -/
theorem ae_forall_surjective_of_meet (μ : Measure P) [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ E + finrank ℝ F ≤ finrank ℝ P) {U : Set E} {V : Set F} {f : E → P}
    {g : F → P} {ρ : E → ℝ} {σ : F → ℝ} (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hg : ∀ y ∈ V, DifferentiableAt ℝ g y) (hρ : ∀ x ∈ U, DifferentiableAt ℝ ρ x)
    (hσ : ∀ y ∈ V, DifferentiableAt ℝ σ y) :
    ∀ᵐ a ∂μ, ∀ x ∈ U, ∀ y ∈ V, ρ x ≠ σ y → f x + ρ x • a = g y + σ y • a →
      Function.Surjective ((fderiv ℝ (fun z => f z + ρ z • a) x).coprod
        (fderiv ℝ (fun z => g z + σ z • a) y)) := by
  obtain ⟨π, hπ⟩ : ∃ π : P →L[ℝ] E × F, Function.Surjective π := by
    have h : finrank ℝ (E × F) ≤ finrank ℝ P := finrank_prod (R := ℝ).trans_le hdim
    let p : P →ₗ[ℝ] E × F := (finBasis ℝ (E × F)).equivFun.symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.castLE h) ∘ₗ (finBasis ℝ P).equivFun.toLinearMap
    exact ⟨p.toContinuousLinearMap, (finBasis ℝ (E × F)).equivFun.symm.surjective.comp
      ((LinearMap.funLeft_surjective_of_injective ℝ ℝ _ (Fin.castLE_injective h)).comp
        (finBasis ℝ P).equivFun.surjective)⟩
  -- the translation that makes two given points meet
  set Ψ : E × F → P := fun q => (ρ q.1 - σ q.2)⁻¹ • (g q.2 - f q.1) with hΨ
  set S : Set P := {w | (π w).1 ∈ U ∧ (π w).2 ∈ V ∧ ρ (π w).1 ≠ σ (π w).2 ∧
    ¬Function.Surjective ((fderiv ℝ Ψ (π w)).comp π)} with hS
  have hdiff : ∀ q : E × F, q.1 ∈ U → q.2 ∈ V → ρ q.1 ≠ σ q.2 → DifferentiableAt ℝ Ψ q :=
    fun q h₁ h₂ h₃ => ((((hρ _ h₁).comp q differentiableAt_fst).sub
      ((hσ _ h₂).comp q differentiableAt_snd)).inv (sub_ne_zero.2 h₃)).smul
      (((hg _ h₂).comp q differentiableAt_snd).sub ((hf _ h₁).comp q differentiableAt_fst))
  have hnull : μ (Ψ ∘ π '' S) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun w => (fderiv ℝ Ψ (π w)).comp π) (fun w hw => ?_)
      (fun w hw => det_eq_zero_of_not_surjective hw.2.2.2)
    exact ((hdiff _ hw.1 hw.2.1 hw.2.2.1).hasFDerivAt.comp w π.hasFDerivAt).hasFDerivWithinAt
  refine measure_mono_null (fun a ha => ?_) hnull
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall] at ha
  obtain ⟨x, hx, y, hy, hne, heq, hns⟩ := ha
  obtain ⟨w, hw⟩ := hπ (x, y)
  have hne' : ρ x - σ y ≠ 0 := sub_ne_zero.2 hne
  have haΨ : Ψ (x, y) = a := by
    simp only [hΨ]
    rw [inv_smul_eq_iff₀ hne', sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (ρ x • a)]
    exact heq.symm.trans (add_comm _ _) |>.trans (add_comm _ _)
  refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, by rw [Function.comp_apply, hw, haΨ]⟩
  · rw [hw]; exact hx
  · rw [hw]; exact hy
  · rw [hw]; exact hne
  rw [hw]
  intro hsurj
  refine hns fun p => ?_
  obtain ⟨v, hv⟩ := hsurj ((ρ x - σ y)⁻¹ • p)
  -- the differential of the identity `(ρ - σ) • Ψ = g - f` at `(x, y)`
  have h1 : HasFDerivAt (fun q : E × F => (ρ q.1 - σ q.2) • Ψ q)
      ((ρ x - σ y) • fderiv ℝ Ψ (x, y) +
        ((fderiv ℝ ρ x).comp (ContinuousLinearMap.fst ℝ E F) -
          (fderiv ℝ σ y).comp (ContinuousLinearMap.snd ℝ E F)).smulRight (Ψ (x, y))) (x, y) :=
    ((((hρ x hx).hasFDerivAt.comp (x, y) hasFDerivAt_fst).sub
      ((hσ y hy).hasFDerivAt.comp (x, y) hasFDerivAt_snd))).smul
      (hdiff (x, y) hx hy hne).hasFDerivAt
  have h2 : HasFDerivAt (fun q : E × F => (ρ q.1 - σ q.2) • Ψ q)
      ((fderiv ℝ g y).comp (ContinuousLinearMap.snd ℝ E F) -
        (fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ E F)) (x, y) := by
    refine (((hg y hy).hasFDerivAt.comp (x, y) hasFDerivAt_snd).sub
      ((hf x hx).hasFDerivAt.comp (x, y) hasFDerivAt_fst)).congr_of_eventuallyEq ?_
    have hopen : ∀ᶠ q : E × F in 𝓝 (x, y), ρ q.1 - σ q.2 ≠ 0 :=
      (((hρ x hx).continuousAt.comp continuousAt_fst).sub
        ((hσ y hy).continuousAt.comp continuousAt_snd)).eventually_ne hne'
    filter_upwards [hopen] with q hq
    simp only [hΨ, Function.comp_apply, Pi.sub_apply]
    rw [smul_inv_smul₀ hq]
  have hd := congrArg (fun L : E × F →L[ℝ] P => L (π v)) (h1.unique h2)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', haΨ] at hd hv
  rw [hv, smul_inv_smul₀ hne'] at hd
  refine ⟨(-(π v).1, (π v).2), ?_⟩
  have hfa : fderiv ℝ (fun z => f z + ρ z • a) x =
      fderiv ℝ f x + (fderiv ℝ ρ x).smulRight a :=
    ((hf x hx).hasFDerivAt.add ((hρ x hx).hasFDerivAt.smul_const a)).fderiv
  have hga : fderiv ℝ (fun z => g z + σ z • a) y =
      fderiv ℝ g y + (fderiv ℝ σ y).smulRight a :=
    ((hg y hy).hasFDerivAt.add ((hσ y hy).hasFDerivAt.smul_const a)).fderiv
  rw [ContinuousLinearMap.coprod_apply, hfa, hga, ← sub_eq_zero]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, map_neg]
  rw [← sub_eq_zero] at hd
  rw [← neg_eq_zero, ← hd]
  rw [sub_smul]
  abel

/-- **Below the critical dimension generic maps do not meet.**  If `dim E + dim F < dim P`, then
for almost every `a` the maps `f + ρ • a` and `g + σ • a` take no common value at points with
different weights. -/
theorem ae_forall_ne_of_finrank_lt (μ : Measure P) [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ E + finrank ℝ F < finrank ℝ P) {U : Set E} {V : Set F} {f : E → P}
    {g : F → P} {ρ : E → ℝ} {σ : F → ℝ} (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hg : ∀ y ∈ V, DifferentiableAt ℝ g y) (hρ : ∀ x ∈ U, DifferentiableAt ℝ ρ x)
    (hσ : ∀ y ∈ V, DifferentiableAt ℝ σ y) :
    ∀ᵐ a ∂μ, ∀ x ∈ U, ∀ y ∈ V, ρ x ≠ σ y → f x + ρ x • a ≠ g y + σ y • a := by
  filter_upwards [ae_forall_surjective_of_meet μ hdim.le hf hg hρ hσ] with a ha x hx y hy hne heq
  have h := LinearMap.finrank_range_le
    ((fderiv ℝ (fun z => f z + ρ z • a) x).coprod
      (fderiv ℝ (fun z => g z + σ z • a) y) : E × F →ₗ[ℝ] P)
  rw [LinearMap.range_eq_top.2 (ha x hx y hy hne heq), finrank_top, finrank_prod] at h
  omega

end TopologicalFour
