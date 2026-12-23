/-
Solutions on the punctured strip that are exponentially small decay with all derivatives.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleRegularity
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.EdgeSmooth

/-!
# Decay of solutions on the punctured strip

A smooth solution of a Cauchy-Riemann system on the punctured strip, real on the edges, with a good
right-hand side, is a good unknown as soon as it is bounded by an exponential of the weight.

## Main results

* `Links5.isStripSection_of_equation`: such a solution is a good unknown.
-/

open Set Filter MeasureTheory FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (moveTime puncturedStrip)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology

noncomputable section

namespace Links5

variable {C : Finset ℝ} {c : ℝ} {d : ℕ} {w : ℝ × ℝ → ℝ}
  {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Late points at an end of the strip are on the punctured strip. -/
theorem eventually_endRegion_subset (C : Finset ℝ) (σ : ℤˣ) :
    ∀ᶠ R : ℝ in atTop, Orientation.endRegion σ R ⊆ puncturedStrip C := by
  filter_upwards [eventually_ge_atTop (∑ c ∈ C, |c|)] with R hR x hx
  refine mem_puncturedStrip_iff.2 ⟨hx.1, fun c hc => ⟨moveTime_mem_strip.2 hx.1, fun h0 => ?_⟩⟩
  have h1 : x.2 = c := by
    have := congrArg Prod.snd (mem_singleton_iff.1 h0)
    simp only [moveTime, Prod.snd_zero] at this
    linarith
  have h2 : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  have h3 := Finset.single_le_sum (f := fun c : ℝ => |c|) (fun _ _ => abs_nonneg _) hc
  have h4 : R < ((σ : ℤ) : ℝ) * x.2 := hx.2
  rw [h1] at h2 h4
  linarith

/-- The derivative of the coordinate at a puncture is smooth. -/
theorem contDiffOn_cornerDerivative : ContDiffOn ℝ ∞ cornerDerivative {q | q.2 < 0} := by
  refine fun q hq => ContDiffAt.contDiffWithinAt ?_
  have hw := contDiff_halfPlanePoint.contDiffAt (x := q)
  unfold cornerDerivative
  simp only [div_eq_mul_inv]
  refine (contDiffAt_const.mul hw).mul (((hw.pow 2).sub contDiffAt_const).inv ?_)
  rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
  exact mul_ne_zero (FarFloer.ContactIndependence.sub_one_ne_zero hq)
    (FarFloer.ContactIndependence.add_one_ne_zero hq)

/-- **Small solutions are good unknowns.** -/
theorem isStripSection_of_equation (h0 : (0 : ℝ) ∈ C) (h : IsStripField C A B)
    (hw : IsStripScale C w) {g u : ℝ × ℝ → Fin d → ℂ} (hg : IsStripTarget C g)
    (hzero : ∀ x ∉ puncturedStrip C, u x = 0) (hu : ContDiffOn ℝ ∞ u (puncturedStrip C))
    (hedge : ∀ x, x.1 = 0 ∨ x.1 = 1 → u x ∈ CR.realSubspace d)
    (heq : ∀ z ∈ openStrip,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = (w z)⁻¹ • g z) {δ K : ℝ}
    (hδ : 0 < δ) (hdec : ∀ x, ‖u x‖ ≤ K * Real.exp (-δ * stripWeight C x)) :
    IsStripSection C u := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hdec 0)) (Real.exp_pos _)
  obtain ⟨k, hk⟩ := h.injective
  set g₀ : ℝ × ℝ → Fin d → ℂ := fun x => (w x)⁻¹ • g x with hg₀
  have hg₀s : ContDiffOn ℝ ∞ g₀ (puncturedStrip C) :=
    (hw.contDiffOn.inv fun x hx => (hw.pos x hx).ne').smul hg.contDiffOn
  have hbound : ∀ x, ‖u x‖ ≤ K := fun x => (hdec x).trans (mul_le_of_le_one_right hK
    (Real.exp_le_one_iff.2 (by nlinarith [stripWeight_nonneg C x])))
  have hedge' : ∀ x, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0 := fun x hx =>
    TorusChart.coordIm_eq_zero_iff.2 (hedge x hx)
  refine ⟨⟨hzero, hu, fun σ => ?_, fun c hc => ?_⟩, hedge⟩
  · obtain ⟨R, hR⟩ := (eventually_endRegion_subset C σ).exists
    obtain ⟨T₁, hA, hB⟩ := h.stripBounds σ
    obtain ⟨T₂, -, -, hT, -, -, -, hgb, -⟩ :=
      ((hw.endLimit_inv σ).smul (hg.endLimit σ)).exists_bounds_ge T₁
    obtain ⟨T₃, hT₃⟩ := hasBoundedDerivs_beyond (h.contDiffOn_lead.mono hR)
      (h.contDiffOn_zero.mono hR) (hg₀s.mono hR) (Transverse.hasBoundedDerivs_mono hT hA)
      (Transverse.hasBoundedDerivs_mono hT hB) hgb (fun x hx => h.sq x (hR hx))
      (fun x hx => hk x (hR hx)) (hu.mono hR) (fun x _ => hbound x) (fun z hz => heq z hz.1)
      fun x _ => hedge' x
    refine ⟨contDiffOn_const, max T₃ 0, δ, K, hδ,
      Transverse.hasBoundedDerivs_mono (le_max_left _ _) hT₃, fun x hx => ?_⟩
    rw [sub_zero]
    refine (hdec _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
    have h1 := (le_endWeight (moveTime 0 (endMap σ x))).1.trans (endWeight_le_stripWeight h0 _)
    have h2 : |(moveTime 0 (endMap σ x)).2| = x.2 := by
      have : 0 ≤ x.2 := (le_max_right T₃ 0).trans hx.2
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp [endMap_apply, moveTime, abs_of_nonneg this]
    rw [h2] at h1
    nlinarith
  · obtain ⟨R, hR, hR0⟩ := ((eventually_puncturePoint_mem C c).and (eventually_gt_atTop 0)).exists
    obtain ⟨T₁, hA, hB⟩ := h.punctureBounds c hc
    obtain ⟨l, hl⟩ := hw.factor_inv c hc
    have hgc := hg.endLimit_puncture c hc
    have hneg : ∀ {q : ℝ × ℝ}, q ∈ Orientation.endRegion (-1) R → q.2 < 0 := fun hq => by
      have := hq.2
      simp at this
      linarith
    have hmaps : MapsTo (puncturePoint c) (Orientation.endRegion (-1) R) (puncturedStrip C) :=
      fun q hq => hR q hq.1 (by have := hq.2; simp at this; linarith)
    have hcp : ContDiffOn ℝ ∞ (puncturePoint c) (Orientation.endRegion (-1) R) :=
      (contDiff_moveTime (-c)).comp_contDiffOn (contDiffOn_cornerPoint.mono fun q hq => hneg hq)
    set G : ℝ × ℝ → Fin d → ℂ := fun q => Punctured.cornerFactor (A (puncturePoint c q))
      (cornerDerivative q) (g₀ (puncturePoint c q)) with hG
    have hGlim : EndLimit G (fun _ => 0) (-1) := by
      have hre := hl.comp_contDiff (Φ := fun z : ℂ => z.re) Complex.reCLM.contDiff
      have him := hl.comp_contDiff (Φ := fun z : ℂ => -z.im) Complex.imCLM.contDiff.neg
      refine (((hre.smul hgc).add (him.smul (hgc.clm_apply hA))).congr_limit
        fun _ _ => (add_zero 0).symm).congr (T₀ := 1) fun q _ _ => ?_
      simp only [hG, hg₀, Function.comp_apply, Punctured.cornerFactor_apply, map_smul,
        Complex.div_ofReal_re, Complex.div_ofReal_im, neg_smul, ← sub_eq_add_neg]
      rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, smul_sub, smul_comm _ _ (g _),
        smul_comm _ _ (A _ _)]
    obtain ⟨T₂, -, -, hT, -, -, -, hGb, -⟩ := hGlim.exists_bounds_ge T₁
    have hk' := contDiffOn_cornerDerivative.mono
      fun q (hq : q ∈ Orientation.endRegion (-1) R) => hneg hq
    have hA' : ContDiffOn ℝ ∞ (A ∘ puncturePoint c) (Orientation.endRegion (-1) R) :=
      h.contDiffOn_lead.comp hcp hmaps
    have hfac : ∀ {f : ℝ × ℝ → Fin d → ℂ}, ContDiffOn ℝ ∞ f (Orientation.endRegion (-1) R) →
        ContDiffOn ℝ ∞ (fun q => Punctured.cornerFactor (A (puncturePoint c q))
          (cornerDerivative q) (f q)) (Orientation.endRegion (-1) R) := fun hf => by
      simp only [Punctured.cornerFactor_apply]
      exact ((Complex.reCLM.contDiff.comp_contDiffOn hk').smul hf).sub
        ((Complex.imCLM.contDiff.comp_contDiffOn hk').smul (hA'.clm_apply hf))
    have hB' : ContDiffOn ℝ ∞ (cornerField (A ∘ moveTime (-c)) (B ∘ moveTime (-c)))
        (Orientation.endRegion (-1) R) := by
      refine contDiffOn_clm_apply.2 fun v => ?_
      simp only [cornerField, scaleBy_conj, ContinuousLinearMap.comp_apply]
      exact hfac ((h.contDiffOn_zero.comp hcp hmaps).clm_apply contDiffOn_const)
    have hside : ∀ q ∈ Orientation.endRegion (-1) R, q.1 = 0 ∨ q.1 = 1 →
        (puncturePoint c q).1 = 0 := fun q hq he => by
      rcases he with h1 | h1
      · rw [show q = (0, q.2) from Prod.ext h1 rfl]
        exact (cornerPoint_edge (hneg hq)).1.1
      · rw [show q = (1, q.2) from Prod.ext h1 rfl]
        exact (cornerPoint_edge (hneg hq)).2.1
    have hequ : ∀ q ∈ openStrip ∩ Orientation.endRegion (-1) R,
        fderiv ℝ (u ∘ puncturePoint c) q (1, 0) +
          (A ∘ puncturePoint c) q (fderiv ℝ (u ∘ puncturePoint c) q (0, 1)) +
            cornerField (A ∘ moveTime (-c)) (B ∘ moveTime (-c)) q ((u ∘ puncturePoint c) q) =
          G q := fun q hq => by
      have hq0 := hneg hq.2
      have hx := cornerPoint_mem_openStrip hq.1 hq0
      have hx' : moveTime (-c) (cornerPoint q) ∈ openStrip := ⟨hx.1, mem_univ _⟩
      have hd : DifferentiableWithinAt ℝ (u ∘ moveTime (-c)) strip (cornerPoint q) :=
        (show DifferentiableWithinAt ℝ u strip (moveTime (-c) (cornerPoint q)) from
          differentiableWithinAt_of_punctured hu (hmaps hq.2)).comp _
            ((contDiff_moveTime (-c) (n := 1)).differentiable_one _).differentiableWithinAt
              fun z hz => moveTime_mem_strip.2 hz
      have key := cornerEquation (A := A ∘ moveTime (-c)) (B := B ∘ moveTime (-c)) hq.2.1 hq0 hd
        (h.sq _ (hmaps hq.2))
      rw [fderivWithin_comp_moveTime, fderivWithin_of_mem_nhds (strip_mem_nhds hx'),
        fderivWithin_of_mem_nhds (strip_mem_nhds hq.1)] at key
      exact key.symm.trans (congrArg _ (heq _ hx'))
    obtain ⟨T₃, hT₃⟩ := hasBoundedDerivs_beyond (u := u ∘ puncturePoint c) hA' hB'
      (hfac (hg₀s.comp hcp hmaps)) (Transverse.hasBoundedDerivs_mono hT hA)
      (Transverse.hasBoundedDerivs_mono hT hB) hGb (fun q hq => h.sq _ (hmaps hq))
      (fun q hq he => hk _ (hmaps hq) (Or.inl (hside q hq he))) (hu.comp hcp hmaps)
      (fun q _ => hbound _) hequ fun q hq he => hedge' _ (Or.inl (hside q hq he))
    refine ⟨contDiffOn_const, max T₃ 5, δ, K * Real.exp δ, hδ,
      Transverse.hasBoundedDerivs_mono (le_max_left _ _) hT₃, fun x hx => ?_⟩
    rw [sub_zero, mul_assoc, ← Real.exp_add]
    refine (hdec _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
    have hx2 : 5 ≤ x.2 := (le_max_right T₃ 5).trans hx.2
    have hτ : (endMap (-1) x).2 = -x.2 := by simp [endMap_apply]
    have h1 := (abs_cornerHeight_cornerPoint (q := endMap (-1) x) (by linarith)).1
    have h2 := (le_endWeight (cornerPoint (endMap (-1) x))).2
    have h3 := endWeight_le_stripWeight hc (puncturePoint c (endMap (-1) x))
    rw [moveTime_puncturePoint] at h3
    rw [hτ] at h1
    nlinarith

end Links5

end
