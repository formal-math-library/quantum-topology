/-
Operators with an exponential weight on the punctured strip.
-/
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Decay

/-!
# Weighted equations on the punctured strip

An operator from sections of class `W^{1,p}` of the punctured strip to `L^p` that is given almost
everywhere by `∂/∂s + A ∂/∂t + σ B` on scaled jets, `σ` the scale, is the operator of the fields `A`
and `B` at good unknowns.  Conjugated with a small exponential weight it has one more bounded term
of order zero; a solution of the weighted equation with the weight taken off is a good unknown.

## Main results

* `Links5.apply_section`: the operator at a good unknown.
* `Links5.exists_section_of_weighted`: weighted solutions give good unknowns.
-/

open Set Filter MeasureTheory FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (moveTime puncturedStrip scale)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology ENNReal NNReal

noncomputable section

namespace Links5

variable {C : Finset ℝ} {hC : IsSpaced C} {d : ℕ} {w : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator at a good unknown is the class of the formula. -/
theorem apply_section (h0 : (0 : ℝ) ∈ C) (h : IsStripField C A B) (hw : IsStripScale C w)
    (hp' : p ≠ ⊤)
    {L : Punctured.PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hLval : ∀ η : Punctured.PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C, L η x =
        ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
          A x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
          scale C x • B x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1)
    {u : ℝ × ℝ → Fin d → ℂ} (hu : IsStripSection C u) {η : Punctured.PuncturedSections d hC p}
    (hη : Punctured.rep η = u) : L η = stripClass C w p 0 (fieldOperator C w A B u) := by
  have hsm : ContDiffOn ℝ 1 (Punctured.rep η) openStrip := by
    rw [hη]
    exact (hu.contDiffOn.mono openStrip_subset_puncturedStrip).of_le (by exact_mod_cast le_top)
  refine Lp.ext ?_
  filter_upwards [hLval η, Punctured.jet_ae_eq_fderiv η hsm, (eventually_stripClass hC h0 hw hp'
    (h.isStripTarget hw hu.toIsStripTarget)).1.self_of_nhdsWithin (mem_Ici.2 le_rfl),
    ae_mem_openStrip_punctured C] with x h₁ h₂ h₃ hx
  have hx' := openStrip_subset_puncturedStrip (C := C) hx
  rw [h₁, h₂, h₃, fieldOperator, indicator_of_mem hx', fderivWithin_of_mem_nhds (strip_mem_nhds hx),
    zero_mul, Real.exp_zero, one_mul, smul_smul, div_mul_cancel₀ _ (hw.pos x hx').ne', hη]
  simp only [map_smul, smul_add]

/-- The term of order zero of the weight: `-σ (∂W/∂s + A ∂W/∂t)`. -/
def weightTerm (C : Finset ℝ) (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  -(scale C x • (fderiv ℝ (stripWeight C) x (1, 0) • ContinuousLinearMap.id ℝ (Fin d → ℂ) +
    fderiv ℝ (stripWeight C) x (0, 1) • A x))

/-- A smooth field with bounded derivatives at all ends is bounded. -/
theorem IsStripField.exists_bound (h : IsStripField C A B) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ puncturedStrip C, ‖A x‖ ≤ M := by
  have hend : ∀ σ : ℤˣ, ∃ M, 0 ≤ M ∧ ∀ᶠ s : ℝ in atTop, ∀ x ∈ strip,
      s ≤ ((σ : ℤ) : ℝ) * x.2 → ‖A x‖ ≤ M := fun σ =>
    let ⟨_, hT⟩ := h.stripBounds σ
    eventually_norm_le_of_bounds hT.1
  have hpun : ∀ c ∈ C, ∃ M, 0 ≤ M ∧ ∀ᶠ s : ℝ in atTop, ∀ q ∈ strip,
      s ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → ‖A (puncturePoint c q)‖ ≤ M := fun c hc =>
    let ⟨_, hT⟩ := h.punctureBounds c hc
    eventually_norm_le_of_bounds hT.1
  choose M hM hs using hend
  choose! N hN hn using hpun
  obtain ⟨s, h₁, h₂, h₃⟩ := ((hs 1).and ((hs (-1)).and ((Finset.eventually_all C).2 hn))).exists
  obtain ⟨S, hS, hSs, hcases⟩ := punctured_cases C s
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (h.contDiffOn_lead.continuousOn.mono hSs)
  have hsum := Finset.sum_nonneg hN
  refine ⟨|D| + M 1 + M (-1) + ∑ c ∈ C, N c, by linarith [abs_nonneg D, hM 1, hM (-1)],
    fun x hx => ?_⟩
  rcases hcases x hx with hm | ht | ⟨c, hc, q, hq, hq0, hqs, rfl⟩
  · linarith [(hD x hm).trans (le_abs_self D), hM 1, hM (-1)]
  · rcases le_abs.1 ht with ht | ht
    · linarith [h₁ x hx.1 (by simpa using ht), abs_nonneg D, hM (-1)]
    · linarith [h₂ x hx.1 (by simpa using ht), abs_nonneg D, hM 1]
  · linarith [h₃ c hc q hq (by simp; linarith), Finset.single_le_sum hN hc, abs_nonneg D, hM 1,
      hM (-1)]

/-- **The term is bounded.** -/
theorem isPuncturedTerm_weightTerm (h : IsStripField C A B) :
    Punctured.IsPuncturedTerm (weightTerm C A) := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  rw [show Punctured.IsPuncturedTerm (weightTerm C A) ↔ _ from
    ⟨fun h => And.intro h.1 h.2, fun h => ⟨h.1, h.2⟩⟩, Punctured.interior_strip_eq_openStrip]
  have hsub := openStrip_subset_puncturedStrip (C := C)
  have hW : ∀ v : ℝ × ℝ, ContinuousOn (fun x => fderiv ℝ (stripWeight C) x v) openStrip :=
    fun v x hx => (((contDiffAt_stripWeight (hsub hx)).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hσ : ContinuousOn (scale C) openStrip :=
    (Real.continuous_sqrt.comp_continuousOn
      (Punctured.continuousOn_puncturedDensity.mono hsub)).inv₀
        fun x _ => (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity _ x))).ne'
  refine ⟨(hσ.smul (((hW (1, 0)).smul continuousOn_const).add ((hW (0, 1)).smul
    (h.contDiffOn_lead.continuousOn.mono hsub)))).neg, 3 * C.card * (1 + M), fun x hx => ?_⟩
  have hσ0 := (Punctured.scale_spec C x).1
  have hv : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖fderiv ℝ (stripWeight C) x v‖ ≤ ‖fderiv ℝ (stripWeight C) x‖ :=
    fun v hv => ((fderiv ℝ (stripWeight C) x).le_opNorm v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [weightTerm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hσ0]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hσ0.le)
    (show scale C x * (‖fderiv ℝ (stripWeight C) x‖ * (1 + M)) ≤ _ from by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_mul_norm_fderiv_stripWeight_le hx) (by positivity))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, mul_add]
  exact add_le_add (mul_le_mul (hv _ (by simp [Prod.norm_def])) hid (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (hv _ (by simp [Prod.norm_def])) (hM x (hsub hx)) (norm_nonneg _) (norm_nonneg _))

/-- **Weighted solutions.**  A solution of the weighted equation with the weight taken off is a
good unknown that solves the equation. -/
theorem exists_section_of_weighted (h0 : (0 : ℝ) ∈ C) (h : IsStripField C A B)
    (hw : IsStripScale C w) (hp : 2 < p) (hp' : p ≠ ⊤) {g : ℝ × ℝ → Fin d → ℂ}
    (hg : IsStripTarget C g) {δ : ℝ} (hδ : 0 < δ) {η : Punctured.PuncturedSections d hC p}
    (hη : ∀ᵐ x ∂puncturedMeasure C, ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
          A x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
          scale C x • B x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1 +
          δ • weightTerm C A x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1 =
        (Real.exp (δ * stripWeight C x) * (scale C x / w x)) • g x) :
    ∃ u, IsStripSection C u ∧ fieldOperator C w A B u = g := by
  have hsub := openStrip_subset_puncturedStrip (C := C)
  set v := Punctured.rep η with hv
  set g₀ : ℝ × ℝ → Fin d → ℂ := fun x => (w x)⁻¹ • g x with hg₀
  have hg₀s : ContDiffOn ℝ ∞ g₀ (puncturedStrip C) :=
    (hw.contDiffOn.inv fun x hx => (hw.pos x hx).ne').smul hg.contDiffOn
  obtain ⟨Cv, hCv0, hCv⟩ := Punctured.exists_norm_rep_le (d := d) (hC := hC) hp hp'
  -- the term of the weight without the scale
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x =>
    -(fderiv ℝ (stripWeight C) x (1, 0) • ContinuousLinearMap.id ℝ (Fin d → ℂ) +
      fderiv ℝ (stripWeight C) x (0, 1) • A x)
  have hslope : ∀ x z, weightTerm C A x z = scale C x • S x z := fun x z => by
    simp [weightTerm, S, smul_neg]
  have hWs : ContDiffOn ℝ ∞ (stripWeight C) openStrip := fun x hx =>
    (contDiffAt_stripWeight (hsub hx)).contDiffWithinAt
  have hWd : ∀ z : ℝ × ℝ, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (stripWeight C) x z) openStrip :=
    fun z => (hWs.fderiv_of_isOpen isOpen_openStrip le_rfl).clm_apply contDiffOn_const
  have hSs : ContDiffOn ℝ ∞ S openStrip :=
    (((hWd (1, 0)).smul contDiffOn_const).add
      ((hWd (0, 1)).smul (h.contDiffOn_lead.mono hsub))).neg
  -- smoothness inside
  have hfst : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1)
      (openStrip ×ˢ Metric.ball (0 : Fin d → ℂ) (Cv * ‖η‖ + 1)) openStrip := fun q hq => hq.1
  obtain ⟨hvsm, hveq⟩ := Punctured.contDiffOn_rep_of_ae_zero (P := ℝ) (c := (0 : ℝ))
    (ρ := Cv * ‖η‖ + 1) (a := fun x _ => A x)
    (b := fun x z => B x z.2 + δ • S x z.2 - Real.exp (δ * stripWeight C x) • g₀ x) hp hp'
    ((h.contDiffOn_lead.mono hsub).comp contDiffOn_fst hfst)
    ((((h.contDiffOn_zero.mono hsub).comp contDiffOn_fst hfst).clm_apply
      contDiffOn_snd).add (((hSs.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd).const_smul δ)
      |>.sub ((Real.contDiff_exp.comp_contDiffOn
        (contDiffOn_const.mul (hWs.comp contDiffOn_fst hfst))).smul
          ((hg₀s.mono hsub).comp contDiffOn_fst hfst)))
    (fun q hq z => h.sq _ (hsub hq.1) z) (ξ := η) ⟨Cv * ‖η‖, lt_add_one _, hCv η⟩ (by
      filter_upwards [hη] with x hx
      simp only [TR.jetExpr, Punctured.scaledZero, smul_sub, smul_add]
      rw [smul_comm (scale C x) δ, ← hslope, ← add_sub_assoc, ← add_assoc, hx, sub_eq_zero,
        smul_smul, hg₀, smul_smul]
      congr 1
      ring)
  -- the unweighted solution
  set e : ℝ × ℝ → ℝ := fun x => Real.exp (-δ * stripWeight C x) with he
  set u : ℝ × ℝ → Fin d → ℂ := fun x => e x • v x with hu
  have hes : ∀ x ∈ puncturedStrip C, ContDiffAt ℝ ∞ e x := fun x hx =>
    (contDiffAt_const.mul (contDiffAt_stripWeight hx)).exp
  have husm : ContDiffOn ℝ ∞ u openStrip :=
    (show ContDiffOn ℝ ∞ e openStrip from fun x hx =>
      (hes x (hsub hx)).contDiffWithinAt).smul hvsm
  have hueq : ∀ z ∈ openStrip,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g₀ z := by
    intro z hz
    have hdv : HasFDerivAt v (fderiv ℝ v z) z :=
      ((hvsm.differentiableOn (by simp)).differentiableAt
        (isOpen_openStrip.mem_nhds hz)).hasFDerivAt
    have hde : HasFDerivAt e (e z • ((-δ) • fderiv ℝ (stripWeight C) z)) z :=
      ((((contDiffAt_stripWeight (hsub hz)).differentiableAt
        (by simp)).hasFDerivAt).const_mul (-δ)).exp
    rw [show fderiv ℝ u z = _ from (hde.smul hdv).fderiv]
    have h1 := congrArg (fun z' => e z • z') (hveq z hz)
    have hee : e z * Real.exp (δ * stripWeight C z) = 1 := by
      rw [he, ← Real.exp_add]
      simp
    simp only [S, smul_add, smul_sub, smul_smul, hee, one_smul, smul_zero, neg_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply] at h1
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, hu]
    rw [← sub_eq_zero]
    refine Eq.trans ?_ h1
    module
  have hedge : ∀ x, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0 := fun x hx => by
    rw [hu, map_smul, TorusChart.coordIm_eq_zero_iff.2 (Punctured.rep_mem_edge η hx), smul_zero]
  have hucont : ContinuousOn u (puncturedStrip C) :=
    (show ContinuousOn e (puncturedStrip C) from fun x hx =>
      (hes x hx).continuousAt.continuousWithinAt).smul (Punctured.continuousOn_rep η)
  obtain ⟨k, hk⟩ := h.injective
  have hus : ContDiffOn ℝ ∞ u (puncturedStrip C) := contDiffOn_of_equation h.contDiffOn_lead
    h.contDiffOn_zero hg₀s h.sq hk hucont husm hueq fun x _ hx => hedge x hx
  have hsec := isStripSection_of_equation h0 h hw hg (fun x hx => by
    rw [hu]
    simp [hv, Punctured.rep_of_notMem η hx]) hus
    (fun x hx => TorusChart.coordIm_eq_zero_iff.1 (hedge x hx)) hueq hδ
    (K := Cv * ‖η‖) fun x => by
      rw [hu, norm_smul, Real.norm_eq_abs, he, Real.abs_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hCv η x) (Real.exp_nonneg _)
  refine ⟨u, hsec, funext fun x => ?_⟩
  by_cases hx : x ∈ puncturedStrip C
  · refine EqOn.of_subset_closure (s := openStrip) (fun y hy => ?_)
      (h.isStripTarget hw hsec.toIsStripTarget).contDiffOn.continuousOn hg.contDiffOn.continuousOn
      hsub (fun y hy => ?_) hx
    · rw [fieldOperator, indicator_of_mem (hsub hy), fderivWithin_of_mem_nhds (strip_mem_nhds hy),
        hueq y hy, hg₀, smul_inv_smul₀ (hw.pos y (hsub hy)).ne']
    · rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
      exact hy.1
  · rw [fieldOperator, indicator_of_notMem hx, hg.zero x hx]

end Links5

end
