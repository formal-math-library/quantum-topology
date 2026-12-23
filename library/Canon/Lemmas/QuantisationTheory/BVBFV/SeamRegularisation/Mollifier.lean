/-
Forms on a vector space with a width, averaged over translations proportional to the width.
-/
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Mollifying with a width

On `X × ℝ`, the last coordinate being a width `w`, the translation by `w • ξ` is linear.  A form
averaged over these translations against a weight in `ξ` is smooth; the differential commutes with
the average; and a closed form differs from its average, for a weight of integral one, by the
differential of the average of the homotopies along the translations.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.widthTranslation`: the translations.
* `QuantisationTheory.BVBFV.SeamRegularisation.mollify`: the average.
* `QuantisationTheory.BVBFV.SeamRegularisation.mollifyHomotopy`: the average of the homotopies.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.extDeriv_mollify`
* `QuantisationTheory.BVBFV.SeamRegularisation.extDeriv_mollifyHomotopy`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Metric Manifold
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {q : ℕ}

/-- The translation by `w • ξ` at the width `w`. -/
def widthTranslation (ξ : X) : X × ℝ →L[ℝ] X × ℝ :=
  ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.inl ℝ X ℝ).comp ((ContinuousLinearMap.snd ℝ X ℝ).smulRight ξ)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem widthTranslation_apply (ξ : X) (z : X × ℝ) :
    widthTranslation ξ z = (z.1 + z.2 • ξ, z.2) := by
  simp [widthTranslation, Prod.ext_iff]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The translations depend smoothly on the vector. -/
theorem contDiff_widthTranslation :
    ContDiff ℝ ∞ (widthTranslation : X → X × ℝ →L[ℝ] X × ℝ) :=
  contDiff_const.add ((((ContinuousLinearMap.inl ℝ X ℝ).postcomp (X × ℝ)).comp
    (ContinuousLinearMap.smulRightL ℝ (X × ℝ) X (ContinuousLinearMap.snd ℝ X ℝ))).contDiff)

variable (φ : X → ℝ) (μ : Measure X)

/-- The average of a form over the translations. -/
def mollify (σ : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ) (z : X × ℝ) : (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  ∫ ξ, φ ξ • (σ (widthTranslation ξ z)).compContinuousLinearMap (widthTranslation ξ) ∂μ

/-- The translations along a time, from none to the whole one. -/
def translationPath (ξ : X) (p : (X × ℝ) × ℝ) : X × ℝ :=
  widthTranslation (Real.smoothTransition p.2 • ξ) p.1

/-- A form pulled back along the time of the translations. -/
def translationPullback (σ : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ) (ξ : X) (p : (X × ℝ) × ℝ) :
    ((X × ℝ) × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  (σ (translationPath ξ p)).compContinuousLinearMap (fderiv ℝ (translationPath ξ) p)

/-- The average of the homotopies along the translations. -/
def mollifyHomotopy (σ : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) (z : X × ℝ) :
    (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ :=
  ∫ ξ, φ ξ • (∫ τ in (0 : ℝ)..1, timeInsertion (X × ℝ) q (translationPullback σ ξ (z, τ))) ∂μ

variable {φ μ} [μ.IsAddHaarMeasure] {c : ℝ} {O O' : Set (X × ℝ)}

/-- **An average of a family is smooth.** -/
theorem contDiffOn_integral_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c) (hO' : IsOpen O')
    {G : (X × ℝ) × X → V} (hG : ContDiffOn ℝ ∞ G (O' ×ˢ ball 0 c)) :
    ContDiffOn ℝ ∞ (fun p : (X × ℝ) × X => φ p.2 • G p) (O' ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z => ∫ ξ, φ ξ • G (z, ξ) ∂μ) O' := by
  have hf : ContDiffOn ℝ ∞ (fun p : (X × ℝ) × X => φ p.2 • G p) (O' ×ˢ univ) := fun p hp => by
    by_cases hξ : p.2 ∈ tsupport φ
    · exact (((hφ.comp contDiff_snd).contDiffAt).smul (hG.contDiffAt
        ((hO'.prod isOpen_ball).mem_nhds ⟨hp.1, hsupp hξ⟩))).contDiffWithinAt
    · refine ((contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [continuousAt_snd.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hξ)] with p' hp'
      rw [hp', Pi.zero_apply, zero_smul]
  refine ⟨hf, AngularForm.contDiffOn_integral (f := fun z ξ => φ ξ • G (z, ξ)) hO' hf
    (continuousOn_const (c := c)) fun z _ ξ hξ => ?_⟩
  exact (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ fun h => hξ (by simp [h])))).le

/-- **The differential commutes with averages.** -/
theorem extDeriv_integral_smul (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    (hO' : IsOpen O') {G : (X × ℝ) × X → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (O' ×ˢ ball 0 c)) {z : X × ℝ} (hz : z ∈ O') :
    extDeriv (fun z => ∫ ξ, φ ξ • G (z, ξ) ∂μ) z =
      ∫ ξ, φ ξ • extDeriv (fun z => G (z, ξ)) z ∂μ := by
  set f : X × ℝ → X → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ := fun z ξ => φ ξ • G (z, ξ)
  have hf : ContDiffOn ℝ ∞ ↿f (O' ×ˢ univ) :=
    (contDiffOn_integral_smul (μ := μ) hφ hsupp hO' hG).1
  have hb : ∀ p ∈ O', ∀ ξ, f p ξ ≠ 0 → ‖ξ‖ ≤ (fun _ => c) p := fun p _ ξ hξ =>
    (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ fun h => hξ (by simp [f, h])))).le
  have hsec : ∀ ξ, fderiv ℝ (fun z => f z ξ) z =
      (fderiv ℝ ↿f (z, ξ)).comp (ContinuousLinearMap.inl ℝ (X × ℝ) X) := fun ξ =>
    (((hf.contDiffAt ((hO'.prod isOpen_univ).mem_nhds ⟨hz, mem_univ ξ⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z ξ)).fderiv
  have hint : Integrable (fun ξ => fderiv ℝ (fun z => f z ξ) z) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro (isCompact_closedBall (0 : X) c) fun ξ hξ => ?_)
    · simp only [hsec]
      exact (((hf.continuousOn_fderiv_of_isOpen (hO'.prod isOpen_univ) (by simp)).clm_comp
        continuousOn_const).comp_continuous (Continuous.prodMk_right z) fun ξ => ⟨hz, mem_univ ξ⟩)
    · have h0 : φ ξ = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hξ (ball_subset_closedBall (hsupp h))
      simp [f, h0]
  have hder : fderiv ℝ (fun z => ∫ ξ, f z ξ ∂μ) z = ∫ ξ, fderiv ℝ (fun z => f z ξ) z ∂μ := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [AngularForm.fderiv_integral_apply hO' hf continuousOn_const hb hz,
      ContinuousLinearMap.integral_apply hint]
  show ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (X × ℝ) ℝ
    (fderiv ℝ (fun z => ∫ ξ, f z ξ ∂μ) z) = _
  rw [hder, ← ContinuousLinearMap.integral_comp_comm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show extDeriv (φ ξ • fun z => G (z, ξ)) z = _
  exact extDeriv_smul _ _

variable (hmaps : ∀ z ∈ O', ∀ ξ : X, ‖ξ‖ < c → widthTranslation ξ z ∈ O)

include hmaps in
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The pulled-back form is smooth in point and vector. -/
theorem contDiffOn_translated {σ : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ContDiffOn ℝ ∞ σ O) :
    ContDiffOn ℝ ∞ (fun p : (X × ℝ) × X =>
      (σ (widthTranslation p.2 p.1)).compContinuousLinearMap (widthTranslation p.2))
      (O' ×ˢ ball 0 c) :=
  Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hσ.comp (((contDiff_widthTranslation (X := X)).comp contDiff_snd).clm_apply contDiff_fst).contDiffOn
      fun p hp => hmaps p.1 hp.1 p.2 (mem_ball_zero_iff.1 hp.2)).prodMk
        ((contDiff_widthTranslation (X := X)).comp contDiff_snd).contDiffOn)

include hmaps in
/-- **The average of a smooth form is smooth.** -/
theorem contDiffOn_mollify (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    (hO' : IsOpen O') {σ : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ O) :
    ContDiffOn ℝ ∞ (mollify φ μ σ) O' :=
  (contDiffOn_integral_smul hφ hsupp hO' (contDiffOn_translated hmaps hσ)).2

include hmaps in
/-- **The differential of the average is the average of the differential.** -/
theorem extDeriv_mollify (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c) (hO : IsOpen O)
    (hO' : IsOpen O') {σ : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ O)
    {z : X × ℝ} (hz : z ∈ O') :
    extDeriv (mollify φ μ σ) z = mollify φ μ (extDeriv σ) z := by
  refine (extDeriv_integral_smul hφ hsupp hO' (contDiffOn_translated hmaps hσ) hz).trans
    (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
  by_cases hξ : φ ξ = 0
  · simp [hξ]
  have hd : DifferentiableAt ℝ σ (widthTranslation ξ z) :=
    (hσ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hmaps z hz ξ
      (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ)))))
  have h := extDeriv_pullback (f := widthTranslation ξ) (r := ∞) hd
    (widthTranslation ξ).contDiff.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  simp only [ContinuousLinearMap.fderiv] at h
  exact congrArg (φ ξ • ·) h

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem contDiff_translationPath :
    ContDiff ℝ ∞ fun r : X × ((X × ℝ) × ℝ) => translationPath r.1 r.2 :=
  ((contDiff_widthTranslation (X := X)).comp ((Real.smoothTransition.contDiff.comp
    contDiff_snd.snd).smul contDiff_fst)).clm_apply contDiff_snd.fst

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem translationPath_apply (ξ : X) (p : (X × ℝ) × ℝ) :
    translationPath ξ p = widthTranslation (Real.smoothTransition p.2 • ξ) p.1 :=
  rfl

include hmaps in
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The homotopies are smooth in point, time and vector. -/
theorem contDiffOn_translationPullback
    {σ : X × ℝ → (X × ℝ) [⋀^Fin q]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ O) :
    ContDiffOn ℝ ∞ (fun r : ((X × ℝ) × X) × ℝ => translationPullback σ r.1.2 (r.1.1, r.2))
      ((O' ×ˢ ball 0 c) ×ˢ univ) := by
  have hin : ContDiff ℝ ∞ fun r : ((X × ℝ) × X) × ℝ => translationPath r.1.2 (r.1.1, r.2) :=
    ContDiff.comp (g := fun r : X × ((X × ℝ) × ℝ) => translationPath r.1 r.2)
      (f := fun r : ((X × ℝ) × X) × ℝ => (r.1.2, (r.1.1, r.2)))
      (contDiff_translationPath (X := X))
      (contDiff_fst.snd.prodMk (contDiff_fst.fst.prodMk contDiff_snd))
  have hder : ContDiff ℝ ∞ fun r : ((X × ℝ) × X) × ℝ =>
      fderiv ℝ (translationPath r.1.2) (r.1.1, r.2) :=
    ContDiff.fderiv (n := (∞ : WithTop ℕ∞)) (m := (∞ : WithTop ℕ∞))
      (f := fun (r : ((X × ℝ) × X) × ℝ) (p : (X × ℝ) × ℝ) => translationPath r.1.2 p)
      (g := fun r => (r.1.1, r.2))
      (ContDiff.comp (g := fun r : X × ((X × ℝ) × ℝ) => translationPath r.1 r.2)
        (f := fun r : (((X × ℝ) × X) × ℝ) × ((X × ℝ) × ℝ) => (r.1.1.2, r.2))
        (contDiff_translationPath (X := X)) (contDiff_fst.fst.snd.prodMk contDiff_snd))
      (contDiff_fst.fst.prodMk contDiff_snd) le_rfl
  have hmem : ∀ r ∈ (O' ×ˢ ball (0 : X) c) ×ˢ (univ : Set ℝ),
      translationPath r.1.2 (r.1.1, r.2) ∈ O := fun r hr => by
    rw [translationPath_apply]
    refine hmaps _ hr.1.1 _ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
      (mem_ball_zero_iff.1 hr.1.2)
  exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hσ.comp hin.contDiffOn hmem).prodMk hder.contDiffOn)

include hmaps in
/-- **The average of the homotopies is smooth.** -/
theorem contDiffOn_mollifyHomotopy (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    (hO' : IsOpen O') {σ : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : ContDiffOn ℝ ∞ σ O) : ContDiffOn ℝ ∞ (mollifyHomotopy φ μ σ) O' :=
  (contDiffOn_integral_smul hφ hsupp hO' (ParametricInterval.contDiffOn_integral
    (hO'.prod isOpen_ball) ((timeInsertion (X × ℝ) q).contDiff.comp_contDiffOn
      (contDiffOn_translationPullback hmaps hσ)))).2

include hmaps in
/-- **A closed form and its average differ by the differential of the homotopy.** -/
theorem extDeriv_mollifyHomotopy (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c)
    (hone : ∫ ξ, φ ξ ∂μ = 1) (hO : IsOpen O) (hO' : IsOpen O')
    {σ : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ O)
    (hcl : ∀ y ∈ O, extDeriv σ y = 0) {z : X × ℝ} (hz : z ∈ O') :
    extDeriv (mollifyHomotopy φ μ σ) z = mollify φ μ σ z - σ z := by
  have hT := contDiffOn_translationPullback hmaps hσ
  have hmin : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  refine (extDeriv_integral_smul hφ hsupp hO' (ParametricInterval.contDiffOn_integral
    (hO'.prod isOpen_ball) ((timeInsertion (X × ℝ) q).contDiff.comp_contDiffOn hT)) hz).trans ?_
  have key : ∀ ξ, φ ξ • extDeriv (fun z => ∫ τ in (0 : ℝ)..1,
      timeInsertion (X × ℝ) q (translationPullback σ ξ (z, τ))) z =
        φ ξ • (σ (widthTranslation ξ z)).compContinuousLinearMap (widthTranslation ξ) -
          φ ξ • σ z := by
    intro ξ
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    have hc : ξ ∈ ball (0 : X) c := hsupp (subset_tsupport _ hξ)
    rw [← smul_sub]
    refine congrArg (φ ξ • ·) (ContinuousAlternatingMap.ext fun v => ?_)
    have hsm : ContDiffOn ℝ ∞ (translationPullback σ ξ) (O' ×ˢ univ) :=
      (ContDiffOn.comp (g := fun r : ((X × ℝ) × X) × ℝ => translationPullback σ r.1.2 (r.1.1, r.2))
        (f := fun p : (X × ℝ) × ℝ => ((p.1, ξ), p.2)) hT
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨⟨hp.1, hc⟩, hp.2⟩).congr fun p _ => rfl
    have hpath : ∀ p, ContDiffAt ℝ ∞ (translationPath ξ) p := fun p =>
      (ContDiff.comp (g := fun r : X × ((X × ℝ) × ℝ) => translationPath r.1 r.2)
        (f := fun p : (X × ℝ) × ℝ => (ξ, p))
        (contDiff_translationPath (X := X)) (contDiff_const.prodMk contDiff_id)).contDiffAt
    have hmem : ∀ τ, translationPath ξ (z, τ) ∈ O := fun τ => by
      rw [translationPath_apply]
      refine hmaps z hz _ ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
        (mem_ball_zero_iff.1 hc)
    have hd0 : ∀ τ, extDeriv (translationPullback σ ξ) (z, τ) = 0 := fun τ => by
      refine (extDeriv_pullback (f := translationPath ξ)
        ((hσ.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hmem τ))) (hpath _)
        hmin).trans ?_
      rw [hcl _ (hmem τ)]
      rfl
    have h := extDeriv_integral_timeInsertion_add hO' hsm hz 0 1 v
    have h0v : (0 : (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) v = 0 := rfl
    simp only [hd0, map_zero, h0v, intervalIntegral.integral_zero, add_zero] at h
    have hslice : ∀ τ, translationPullback σ ξ (z, τ) (fun i => (v i, 0)) =
        σ (widthTranslation (Real.smoothTransition τ • ξ) z)
          (fun i => widthTranslation (Real.smoothTransition τ • ξ) (v i)) := fun τ => by
      rw [← translationPath_apply ξ (z, τ)]
      refine congrArg (σ (translationPath ξ (z, τ))) (funext fun i => ?_)
      have h1 : HasFDerivAt (fun y : X × ℝ => translationPath ξ (y, τ))
          ((fderiv ℝ (translationPath ξ) (z, τ)).comp
            (ContinuousLinearMap.inl ℝ (X × ℝ) ℝ)) z :=
        HasFDerivAt.comp (g := translationPath ξ) (f := fun y : X × ℝ => (y, τ)) z
          ((hpath (z, τ)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left z τ)
      refine congrArg (fun L : (X × ℝ) →L[ℝ] X × ℝ => L (v i)) (h1.unique ?_)
      simp only [translationPath_apply]
      exact (widthTranslation (Real.smoothTransition τ • ξ)).hasFDerivAt
    rw [h, hslice, hslice, Real.smoothTransition.one, Real.smoothTransition.zero, one_smul,
      zero_smul, ContinuousAlternatingMap.sub_apply]
    rw [show widthTranslation (0 : X) = ContinuousLinearMap.id ℝ (X × ℝ) from
      ContinuousLinearMap.ext fun y => by simp [widthTranslation_apply]]
    rfl
  refine (integral_congr_ae (Eventually.of_forall key)).trans ?_
  have hi1 : Integrable (fun ξ => φ ξ •
      (σ (widthTranslation ξ z)).compContinuousLinearMap (widthTranslation ξ)) μ :=
    (((contDiffOn_integral_smul (μ := μ) hφ hsupp hO'
      (contDiffOn_translated hmaps hσ)).1.continuousOn.comp_continuous
        (Continuous.prodMk_right z) fun ξ => ⟨hz, mem_univ ξ⟩)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : X) c) fun ξ hξ => by
        rw [Function.comp_apply, image_eq_zero_of_notMem_tsupport
          (show ξ ∉ tsupport φ from fun h => hξ (ball_subset_closedBall (hsupp h))), zero_smul])
  have hi2 : Integrable (fun ξ => φ ξ • σ z) μ :=
    (hφ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_closedBall (0 : X) c) fun ξ hξ => image_eq_zero_of_notMem_tsupport
        fun h => hξ (ball_subset_closedBall (hsupp h)))).smul_const _
  rw [integral_sub hi1 hi2, integral_smul_const, hone, one_smul]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation
