/-
Stokes' theorem on an orthant with its faces thickened.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.OneForm
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Stokes' theorem on an orthant

Some coordinates of a vector space are required to be positive.  The integral of the differential
of a form of compact support over such an orthant is minus the sum of the integrals over its faces,
and each of these is written as an integral over the orthant itself: the form is pulled back along
the projection to the face and multiplied by a form of integral one in the missing coordinate.

## Main definitions

* `QuantisationTheory.BVBFV.thickenedFace`: the form pulled back from a face times a weight.

## Main results

* `QuantisationTheory.BVBFV.setIntegral_extDeriv_orthant`: **Stokes' theorem on an orthant.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function Filter Module
open scoped Topology ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form pulled back along the projection to a face, multiplied by the form `w dℓ`. -/
def thickenedFace {p : ℕ} (w : ℝ → ℝ) (ℓ : E →L[ℝ] ℝ) (e : E) (η : E → E [⋀^Fin p]→L[ℝ] ℝ)
    (x : E) : E [⋀^Fin (p + 1)]→L[ℝ] ℝ :=
  oneWedge (w (ℓ x) • ℓ)
    ((η (faceProjection ℓ e x)).compContinuousLinearMap (faceProjection ℓ e))

/-- The thickened face vanishes with the weight and with the form on the face. -/
theorem thickenedFace_eq_zero {p : ℕ} {w : ℝ → ℝ} {ℓ : E →L[ℝ] ℝ} {e : E}
    {η : E → E [⋀^Fin p]→L[ℝ] ℝ} {x : E} (h : w (ℓ x) = 0 ∨ η (faceProjection ℓ e x) = 0) :
    thickenedFace w ℓ e η x = 0 := by
  ext v
  rw [thickenedFace, oneWedge_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h with h | h <;> simp [h]

/-- The thickened face of a smooth form is smooth. -/
theorem contDiff_thickenedFace {p : ℕ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (ℓ : E →L[ℝ] ℝ) (e : E)
    {η : E → E [⋀^Fin p]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (thickenedFace w ℓ e η) := by
  have h1 : ContDiff ℝ ∞ fun x => w (ℓ x) • ℓ := (hw.comp ℓ.contDiff).smul contDiff_const
  have h2 : ContDiff ℝ ∞ fun x =>
      (η (faceProjection ℓ e x)).compContinuousLinearMap (faceProjection ℓ e) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (faceProjection ℓ e) :
      (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin p]→L[ℝ] ℝ).contDiff.comp
        (hη.comp (faceProjection ℓ e).contDiff)
  exact contDiff_oneWedge.comp (h1.prodMk h2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- A function whose integrals over all parallels to `e` vanish has integral zero. -/
theorem integral_eq_zero_of_forall_line {F : E → ℝ} (hF : Integrable F μ) {e : E}
    {ℓ : E →L[ℝ] ℝ} (he : ℓ e = 1) (h : ∀ x, ∫ t : ℝ, F (x + t • e) = 0) :
    ∫ x, F x ∂μ = 0 := by
  set u : ℝ → ℝ := (Icc 0 1).indicator 1
  have hu : Integrable u := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp))
  have hu1 : ∫ t, u t = 1 := by simp [u, integral_indicator measurableSet_Icc]
  have h1 : MeasurePreserving (fun z : E × ℝ => (z.1, ℓ z.1 + z.2)) (μ.prod volume)
      (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun x t => ℓ x + t)
      (by fun_prop) (Eventually.of_forall fun x => (measurePreserving_add_left volume (ℓ x)).map_eq)
  have h2 : MeasurePreserving (fun z : ℝ × E => (z.1, z.2 + (-z.1) • e))
      ((volume : Measure ℝ).prod μ) (volume.prod μ) :=
    (MeasurePreserving.id volume).skew_product (g := fun t x => x + (-t) • e)
      (by fun_prop) (Eventually.of_forall fun t => (measurePreserving_add_right μ _).map_eq)
  have hG : Integrable (fun z : E × ℝ => F z.1 * u (ℓ z.1 + z.2)) (μ.prod volume) :=
    (h1.integrable_comp (hF.mul_prod hu).aestronglyMeasurable).2 (hF.mul_prod hu)
  have hG' : Integrable (fun z : ℝ × E => F (z.2 + (-z.1) • e) * u (ℓ z.2))
      ((volume : Measure ℝ).prod μ) := by
    refine ((h2.integrable_comp hG.swap.aestronglyMeasurable).2 hG.swap).congr
      (Eventually.of_forall fun z => ?_)
    simp [he]
  have e1 : ∫ z, F z.1 * u (ℓ z.1 + z.2) ∂(μ.prod volume) = ∫ x, F x ∂μ := by
    rw [integral_prod _ hG]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [integral_const_mul, integral_add_left_eq_self u (ℓ x), hu1, mul_one]
  have e2 : ∫ z, F z.1 * u (ℓ z.1 + z.2) ∂(μ.prod volume) =
      ∫ z : ℝ × E, F (z.2 + (-z.1) • e) * u (ℓ z.2) ∂(volume.prod μ) := by
    have h3 := integral_map h2.measurable.aemeasurable (f := fun z : ℝ × E =>
      F z.2 * u (ℓ z.2 + z.1)) (h2.map_eq.symm ▸ hG.swap.aestronglyMeasurable)
    rw [h2.map_eq] at h3
    rw [← integral_prod_swap]
    refine h3.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    simp [he]
  rw [← e1, e2, integral_prod_symm _ hG']
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_mul_const]
  rw [integral_neg_eq_self (fun t : ℝ => F (x + t • e)), h, zero_mul]
  rfl

variable {μ} {ι : Type*} [Finite ι] {ℓ : ι → E →L[ℝ] ℝ} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem measurableSet_orthant : MeasurableSet {x : E | ∀ i, 0 < ℓ i x} := by
  have : Countable ι := Finite.to_countable
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (ℓ i).measurable

/-- The derivative along a direction of an orthant integrates to zero. -/
theorem setIntegral_fderiv_eq_zero (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {v : E}
    (hv : ∀ i, ℓ i v = 0) : ∫ x in {x | ∀ i, 0 < ℓ i x}, fderiv ℝ f x v ∂μ = 0 := by
  set A : Set E := {x | ∀ i, 0 < ℓ i x}
  have hA : MeasurableSet A := measurableSet_orthant
  have hi : Integrable (fun x => fderiv ℝ f x v) μ :=
    ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hfi := hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have hmul : ∀ g : E → ℝ, (fun x => ContinuousLinearMap.mul ℝ ℝ (A.indicator 1 x) (g x)) =
      A.indicator g := fun g => funext fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := A.indicator 1) (f' := fun _ => 0) (g := f)
    (g' := fun x => fderiv ℝ f x v) (by simp) (by rw [hmul]; exact hi.indicator hA)
    (by rw [hmul]; exact hfi.indicator hA) (fun x _ => ?_)
    fun x _ => ((hf.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt v
  · rw [hmul, integral_indicator hA] at h
    simpa using h
  · have hx : (fun t : ℝ => A.indicator (1 : E → ℝ) (x + t • v)) = fun _ => A.indicator 1 x := by
      have : ∀ t : ℝ, x + t • v ∈ A ↔ x ∈ A := fun t => by simp [A, hv]
      funext t
      by_cases h : x ∈ A
      · rw [indicator_of_mem h, indicator_of_mem ((this t).2 h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((this t).1 h')]
    rw [HasLineDerivAt, hx]
    exact hasDerivAt_const _ _

/-- **The derivative along an axis of an orthant** integrates to minus the values on the face. -/
theorem setIntegral_fderiv_axis (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {w : ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hw1 : ∫ t in Ioi 0, w t = 1) {e : E} {i : ι}
    (he : ℓ i e = 1) (he' : ∀ j ≠ i, ℓ j e = 0) :
    ∫ x in {x | ∀ i, 0 < ℓ i x}, fderiv ℝ f x e ∂μ =
      -∫ x in {x | ∀ i, 0 < ℓ i x}, w (ℓ i x) * f (faceProjection (ℓ i) e x) ∂μ := by
  set A : Set E := {x | ∀ i, 0 < ℓ i x}
  have hA : MeasurableSet A := measurableSet_orthant
  set P := faceProjection (ℓ i) e
  have hP : ∀ x, P x = x - ℓ i x • e := fun x => by simp [P, faceProjection]
  have h1 : Integrable (fun x => fderiv ℝ f x e) μ :=
    ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e)
  have h2 : Integrable (fun x => w (ℓ i x) * f (P x)) μ := by
    refine ((hw.comp (ℓ i).continuous).mul
      (hf.continuous.comp P.continuous)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := (fun z : E × ℝ => z.1 + z.2 • e) ''
      (tsupport f ×ˢ tsupport w)) ((hc.isCompact.prod hwc.isCompact).image (by fun_prop))
      fun x hx => ?_
    by_contra hne
    refine hx ⟨(P x, ℓ i x), ⟨subset_tsupport _ (right_ne_zero_of_mul hne),
      subset_tsupport _ (left_ne_zero_of_mul hne)⟩, by simp [hP]⟩
  rw [← add_eq_zero_iff_eq_neg, ← integral_add h1.integrableOn h2.integrableOn,
    ← integral_indicator hA]
  refine integral_eq_zero_of_forall_line μ ((h1.add h2).indicator hA) he fun x => ?_
  by_cases hx : ∀ j ≠ i, 0 < ℓ j x
  swap
  · push Not at hx
    obtain ⟨j, hj, hx⟩ := hx
    refine integral_eq_zero_of_ae
      (Eventually.of_forall fun t => indicator_of_notMem (fun h => ?_) _)
    have := h j
    simp only [map_add, map_smul, he' j hj, smul_zero, add_zero] at this
    exact hx.not_gt this
  have hmem : ∀ t : ℝ, x + t • e ∈ A ↔ t ∈ Ioi (-ℓ i x) := fun t => by
    refine ⟨fun h => ?_, fun h j => ?_⟩
    · have := h i
      simp only [map_add, map_smul, he, smul_eq_mul, mul_one] at this
      simp only [mem_Ioi]
      linarith
    · by_cases hj : j = i
      · subst hj
        simp only [mem_Ioi] at h
        simp only [map_add, map_smul, he, smul_eq_mul, mul_one]
        linarith
      · simpa [he' j hj] using hx j hj
  have hPt : ∀ t : ℝ, P (x + t • e) = P x := fun t => by
    simp only [hP, map_add, map_smul, he, smul_eq_mul, mul_one]
    module
  set φ : ℝ → ℝ := fun t => f (x + t • e)
  have hφ : ContDiff ℝ 1 φ := hf.comp (by fun_prop)
  have hφd : ∀ t, deriv φ t = fderiv ℝ f (x + t • e) e := fun t => by
    have h3 : HasDerivAt (fun t : ℝ => x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h3).deriv
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (K := (fun y => ℓ i y - ℓ i x) '' tsupport f)
      (hc.isCompact.image (by fun_prop)) fun t ht => ?_
    by_contra hne
    exact ht ⟨x + t • e, subset_tsupport _ hne, by simp [he]⟩
  have hw2 : ∫ t in Ioi (-ℓ i x), w (ℓ i x + t) = 1 := by
    rw [← hw1, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self ((Ioi 0).indicator w) (ℓ i x)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have : t ∈ Ioi (-ℓ i x) ↔ ℓ i x + t ∈ Ioi 0 := by
      simp only [mem_Ioi]
      constructor <;> intro h <;> linarith
    by_cases ht : t ∈ Ioi (-ℓ i x)
    · simp only [indicator_of_mem ht, indicator_of_mem (this.1 ht)]
    · simp only [indicator_of_notMem ht, indicator_of_notMem fun h => ht (this.2 h)]
  have h4 : (fun t : ℝ => A.indicator (fun x => fderiv ℝ f x e + w (ℓ i x) * f (P x)) (x + t • e)) =
      (Ioi (-ℓ i x)).indicator fun t => deriv φ t + w (ℓ i x + t) * f (P x) := funext fun t => by
    by_cases ht : t ∈ Ioi (-ℓ i x)
    · rw [indicator_of_mem ht, indicator_of_mem ((hmem t).2 ht), hφd, hPt]
      simp [he]
    · rw [indicator_of_notMem ht, indicator_of_notMem fun h => ht ((hmem t).1 h)]
  rw [h4, integral_indicator measurableSet_Ioi, integral_add, hφc.integral_Ioi_deriv_eq hφ,
    integral_mul_const, hw2, one_mul, show φ (-ℓ i x) = f (P x) by simp [φ, hP, sub_eq_add_neg],
    neg_add_cancel]
  · exact ((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hφc.deriv).integrableOn
  · exact (((hw.integrable_of_hasCompactSupport hwc).comp_add_left (ℓ i x)).mul_const
      _).integrableOn

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Finite ι] in
/-- The thickened face on vectors one of which is its axis. -/
theorem thickenedFace_apply {p : ℕ} {b : Fin (p + 1) → E} {J : ι → Fin (p + 1)}
    (hb : ∀ i j, ℓ i (b j) = if j = J i then 1 else 0) (η : E → E [⋀^Fin p]→L[ℝ] ℝ) (w : ℝ → ℝ)
    (i : ι) (x : E) : thickenedFace w (ℓ i) (b (J i)) η x b =
      (-1) ^ (J i : ℕ) *
        (w (ℓ i x) * η (faceProjection (ℓ i) (b (J i)) x) ((J i).removeNth b)) := by
  rw [thickenedFace, oneWedge_apply, Finset.sum_eq_single (J i)]
  · have h : ∀ l, faceProjection (ℓ i) (b (J i)) ((J i).removeNth b l) = (J i).removeNth b l :=
      fun l => by simp [faceProjection, Fin.removeNth, hb, Fin.succAbove_ne]
    simp [hb, comp_def, h]
  · intro j _ hj
    simp [hb, hj]
  · simp

omit [Finite ι] in
/-- **Stokes' theorem on an orthant**, its faces being thickened. -/
theorem setIntegral_extDeriv_orthant [Fintype ι] {p : ℕ} {b : Fin (p + 1) → E}
    {J : ι → Fin (p + 1)} (hJ : Injective J) (hb : ∀ i j, ℓ i (b j) = if j = J i then 1 else 0)
    {η : E → E [⋀^Fin p]→L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) {w : ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) (hw1 : ∫ t in Ioi 0, w t = 1) :
    ∫ x in {x | ∀ i, 0 < ℓ i x}, extDeriv η x b ∂μ =
      -∑ i, ∫ x in {x | ∀ i, 0 < ℓ i x}, thickenedFace w (ℓ i) (b (J i)) η x b ∂μ := by
  classical
  have hg : ∀ j : Fin (p + 1), ContDiff ℝ 1 (fun u => η u (j.removeNth b)) := fun j =>
    (ContinuousAlternatingMap.apply ℝ E ℝ (j.removeNth b)).contDiff.comp hη
  have hgc : ∀ j : Fin (p + 1), HasCompactSupport (fun u => η u (j.removeNth b)) := fun j =>
    hc.comp_left (g := fun a : E [⋀^Fin p]→L[ℝ] ℝ => a (j.removeNth b)) rfl
  have hint : ∀ j : Fin (p + 1),
      Integrable (fun u => fderiv ℝ (fun u => η u (j.removeNth b)) u (b j)) μ := fun j =>
    (((hg j).continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hgc j).fderiv_apply ℝ (b j))
  simp only [fun u => extDeriv_apply (hη.differentiable (by simp) u) b, zsmul_eq_mul,
    thickenedFace_apply hb]
  rw [integral_finsetSum _ fun j _ => ((hint j).const_mul _).integrableOn]
  simp only [integral_const_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image J)) fun j _ hj => ?_,
    Finset.sum_image fun i _ i' _ h => hJ h, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_fderiv_axis (i := i) (hg (J i)) (hgc (J i)) hw hwc hw1 (by simp [hb])
      fun i' hi' => by simp [hb, hJ.eq_iff, hi'.symm]]
    simp
  · rw [setIntegral_fderiv_eq_zero (hg j) (hgc j) fun i => by
      simp only [hb, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro rfl
      exact hj (Finset.mem_image_of_mem J (Finset.mem_univ i)), mul_zero]

end QuantisationTheory.BVBFV

end
