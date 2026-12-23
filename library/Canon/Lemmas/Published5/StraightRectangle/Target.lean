/-
Right-hand sides along the straight rectangle that are no values of the linearised operator.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndFactors
import Canon.Lemmas.Published5.StraightRectangle.Field

/-!
# The range of the linearised operator

## Main definitions

* `Published5.StraightRectangle.heightTarget`: for a real vector `c`, the right-hand side of a
  change of height with the speeds `c` in the entries.

## Main results

* `Published5.StraightRectangle.eq_zero_of_operator_eq`: these are no values of the operator.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs
open Published5.TurnedTriangle

noncomputable section

namespace Published5.StraightRectangle

variable {d : ℕ} {h : ℝ}

/-- The right-hand side of a change of the heights of the entries with the speeds `c`. -/
def heightTarget (r : StripRep d (Fin d → ℂ)) (h : ℝ) (χ : ℝ → ℝ) (c : Fin d → ℝ) :
    ℝ × ℝ → Fin d → ℂ :=
  (strip \ {(0, 0), (0, h)}).indicator fun p => (triangleWeight (p - (0, h)) * triangleWeight p) •
    r.coframe p fun k => c k * I * deriv χ p.2 * (slowness h (pt p))⁻¹

/-- The right-hand sides are smooth and vanish near the vertices. -/
theorem heightTarget_mem {χ : ℝ → ℝ} (hh : 0 < h) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (h0 : χ =ᶠ[𝓝 0] 0) (h1 : χ =ᶠ[𝓝 h] 1) {r : StripRep d (Fin d → ℂ)}
    (hr : IsFramedOn r (strip \ {(0, 0), (0, h)})) (c : Fin d → ℝ) :
    (∀ p ∉ strip \ {(0, 0), (0, h)}, heightTarget r h χ c p = 0) ∧
      ContDiffOn ℝ ∞ (heightTarget r h χ c) (strip \ {(0, 0), (0, h)}) ∧
      (∀ σ, ConvergesAtEnd (heightTarget r h χ c) (fun _ => 0) σ) ∧
      ∀ k, k = 0 ∨ k = h →
        ConvergesAtEnd (fun q => heightTarget r h χ c (cornerPoint q + (0, k))) (fun _ => 0)
          (-1) := by
  have hzero : ∀ p : ℝ × ℝ, deriv χ p.2 = 0 → heightTarget r h χ c p = 0 := fun p hp => by
    rw [heightTarget, indicator_apply_eq_zero]
    intro _
    rw [show (fun k => (c k : ℂ) * I * (deriv χ p.2 : ℝ) * (slowness h (pt p))⁻¹) = 0 from
      funext fun k => by simp [hp], map_zero, smul_zero]
  refine ⟨fun p hp => indicator_of_notMem hp _, ?_, fun σ => ?_, fun k hk => ?_⟩
  · have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
    have hv : ContDiffOn ℝ ∞ (fun p => r.coframe p fun k =>
        (c k : ℂ) * I * (deriv χ p.2 : ℝ) * (slowness h (pt p))⁻¹) (strip \ {(0, 0), (0, h)}) :=
      (contDiffOn_coframe hr).clm_apply (contDiffOn_pi.2 fun k => (contDiffOn_const.mul
        (ofRealCLM.contDiff.comp (hχ'.comp contDiff_snd)).contDiffOn).mul
          ((contDiffOn_slowness h).inv fun p _ => slowness_ne_zero h _))
    exact ((contDiffOn_weights h).smul hv).congr fun p hp => indicator_of_mem hp _
  · obtain ⟨R, hR⟩ := hχc.deriv.isCompact.isBounded.exists_norm_le
    refine convergesAtEnd_zero_of_eventually (R := R) fun p _ ht => hzero p ?_
    refine image_eq_zero_of_notMem_tsupport fun h2 => (hR _ h2).not_gt (ht.trans_le ?_)
    rw [Real.norm_eq_abs]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using le_abs_self p.2
    · simpa using neg_le_abs p.2
  · have hd : deriv χ =ᶠ[𝓝 k] 0 := by
      rcases hk with rfl | rfl
      · simpa using h0.deriv
      · simpa using h1.deriv
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hd
    obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt hε
    refine convergesAtEnd_zero_of_eventually (R := R) fun q _ ht => hzero _ (hb ?_)
    have h2 := (norm_snd_le (cornerPoint q)).trans_lt (hR q (by simp at ht; linarith))
    rw [Real.dist_eq]
    simpa using h2

/-- The linearised equation for the constant complex structure. -/
theorem linearizedEquation_flat (r : StripRep d (Fin d → ℂ)) (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
        (show Fin d → ℂ from flat d (stripPoint p) (r.map p)
          (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
        fderiv ℝ (fun e => FloerAnalysis.familyInChart 𝓘(ℝ, Fin d → ℂ) (flat d) (r.map p)
              (stripPoint p, e))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1)) =
      fderiv ℝ (fun q => r.frame q (ξ q)) p (1, 0) +
        I • fderiv ℝ (fun q => r.frame q (ξ q)) p (0, 1) := by
  have h1 : (fun e => FloerAnalysis.familyInChart 𝓘(ℝ, Fin d → ℂ) (X := Fin d → ℂ)
      (fun _ _ => FloerAnalysis.Gauge.mulI d) (r.map p) (stripPoint p, e)) =
      fun _ => FloerAnalysis.Gauge.mulI d := funext fun e => familyInChart_vectorSpace _ _ e _
  rw [frameInChart_vectorSpace]
  erw [h1, fderiv_const_apply]
  exact add_zero _

/-- **The right-hand side of a change of height is no value of the linearised operator.** -/
theorem eq_zero_of_operator_eq (hh : 0 < h) {A B : ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (h0 : χ 0 ≠ χ h) {r : StripRep d (Fin d → ℂ)}
    {ξ : ℝ × ℝ → Fin d → ℂ} (hr : IsFramedOn r (strip \ {(0, 0), (0, h)}))
    (he : ∀ t : ℝ, r.frame (1, t) '' realVectors d = tangentVectors (level d 0) (r.map (1, t)) ∧
      (t < 0 → r.frame (0, t) '' realVectors d = tangentVectors (column d 0) (r.map (0, t))) ∧
      (0 < t → t < h →
        r.frame (0, t) '' realVectors d = tangentVectors (level d A) (r.map (0, t))) ∧
      (h < t → r.frame (0, t) '' realVectors d = tangentVectors (column d B) (r.map (0, t))))
    (hend : ∀ σ, ∃ x, r.HasEnd x σ)
    (hcorner : ∀ k, k = 0 ∨ k = h → ∃ (r' : StripRep d (Fin d → ℂ)) (x : Fin d → ℂ),
      r'.HasEnd x (-1) ∧ ∀ q, r'.frame q = r.frame (cornerPoint q + (0, k)))
    (hξ0 : ∀ p ∉ strip \ {(0, 0), (0, h)}, ξ p = 0)
    (hξ : ContDiffOn ℝ ∞ ξ (strip \ {(0, 0), (0, h)}))
    (hξe : ∀ σ, ConvergesAtEnd ξ (fun _ => 0) σ)
    (hξc : ∀ k, k = 0 ∨ k = h →
      ConvergesAtEnd (fun q => ξ (cornerPoint q + (0, k))) (fun _ => 0) (-1))
    (hξr : ∀ t : ℝ, ξ (0, t) ∈ realVectors d ∧ ξ (1, t) ∈ realVectors d) {c : Fin d → ℝ}
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      r.frame p (heightTarget r h χ c p) = (triangleWeight (p - (0, h)) * triangleWeight p) •
        (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
          (show Fin d → ℂ from flat d (stripPoint p) (r.map p)
            (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
          fderiv ℝ (fun e => FloerAnalysis.familyInChart 𝓘(ℝ, Fin d → ℂ) (flat d) (r.map p)
                (stripPoint p, e))
              (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
            (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1)))) :
    c = 0 := by
  funext k
  refine eq_zero_of_section hh hχ hχc h0 hr he hend hcorner hξ0 hξ hξe hξc hξr k fun p hp => ?_
  have hpS : p ∈ strip \ {(0, 0), (0, h)} := ⟨⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩, fun e => by
    rcases e with rfl | rfl <;> exact lt_irrefl _ hp.1.1⟩
  have h2 := heq p hp
  rw [linearizedEquation_flat, heightTarget, indicator_of_mem hpS, map_smul,
    hr.frame_coframe hpS] at h2
  exact (congrFun (smul_right_injective _ (weights_pos hpS).ne' h2) k).symm

end Published5.StraightRectangle

end
