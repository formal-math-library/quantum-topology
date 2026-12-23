/-
The linearised equation of the straight rectangle in the plane, with a change of height.
-/
import Canon.Lemmas.Published5.StraightRectangle.Weights

/-!
# The linearised equation in the plane

## Main results

* `Published5.StraightRectangle.exists_section`: up to a change of height the linearised equation
  along the straight rectangle in the plane has a solution.
-/

open scoped ContDiff Real Topology ComplexConjugate
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h : ℝ}

/-- Holomorphic functions solve the equation without a right-hand side. -/
theorem dbar_eq_zero_of_dz {f : ℝ × ℝ → ℂ} {c : ℂ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hf : HasFDerivWithinAt f (dz c) strip p) : dbar f p = 0 := by
  rw [dbar, hf.fderivWithin (uniqueDiffOn_strip p hp), dz_apply, dz_apply, pt_eq (1, 0),
    pt_eq (0, 1), ofReal_zero, ofReal_one]
  linear_combination c * I_sq

/-- **The equation in the frame of a holomorphic function.**  For a holomorphic function `K` without
zeros the Cauchy-Riemann equation for `η` is that for `η / ‖K‖` in the frame `‖K‖ / K`. -/
theorem dbar_direction {K η : ℝ × ℝ → ℂ} {c : ℂ} {p : ℝ × ℝ} (hK0 : ∀ p, K p ≠ 0) (hp : p ∈ strip)
    (hK : HasFDerivWithinAt K (dz c) strip p) (hη : DifferentiableWithinAt ℝ η strip p) :
    dbar (fun q => ‖K q‖ / K q * (η q / ‖K q‖)) p = dbar η p / K p := by
  have hi : HasFDerivWithinAt (fun q => (K q)⁻¹) (dz (-(K p ^ 2)⁻¹ * c)) strip p := by
    refine (((hasDerivAt_inv (hK0 p)).hasFDerivAt.restrictScalars ℝ).comp_hasFDerivWithinAt p
      hK).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have e1 : (fun q => ‖K q‖ / K q * (η q / ‖K q‖)) = fun q => η q * (K q)⁻¹ := funext fun q => by
    have := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hK0 q))
    field_simp
  rw [e1, dbar_mul hp hη hi.differentiableWithinAt, dbar_eq_zero_of_dz hp hi, mul_zero, zero_add,
    div_eq_inv_mul]

/-- **Solutions in the plane.**  In the frame given by the direction of the velocity the linearised
equation has a solution, up to a change of height. -/
theorem exists_section (hh : 0 < h) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (h0 : χ 0 = 0) (h1 : χ h = 1) {G : ℝ × ℝ → ℂ}
    (hG : ContDiffOn ℝ ∞ G (strip \ {(0, 0), (0, h)})) (hGe : ∀ σ, EndLimit G (fun _ => 0) σ)
    (hGc : ∀ k, k = 0 ∨ k = h → EndLimit (fun q => G (cornerPoint q + (0, k))) (fun _ => 0) (-1)) :
    ∃ (c : ℝ) (ζ : ℝ × ℝ → ℂ), ContDiffOn ℝ ∞ ζ (strip \ {(0, 0), (0, h)}) ∧
      (∀ t, (ζ (0, t)).im = 0 ∧ (ζ (1, t)).im = 0) ∧ (∀ σ, EndLimit ζ (fun _ => 0) σ) ∧
      (∀ k, k = 0 ∨ k = h → EndLimit (fun q => ζ (cornerPoint q + (0, k))) (fun _ => 0) (-1)) ∧
      ∀ p ∈ strip \ {(0, 0), (0, h)}, ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ) *
        ((direction h p)⁻¹ * (dbar (fun q => direction h q * ζ q) p -
          c * I * deriv χ p.2 * (slowness h (pt p))⁻¹)) = G p := by
  have hN : ∀ p, (‖slowness h (pt p)‖ : ℂ) ≠ 0 := fun p =>
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (slowness_ne_zero h _))
  have hNs : ContDiffOn ℝ ∞ (fun p => (‖slowness h (pt p)‖ : ℂ)) (strip \ {(0, 0), (0, h)}) :=
    ofRealCLM.contDiff.comp_contDiffOn ((contDiffOn_slowness h).norm ℝ
      fun p _ => slowness_ne_zero h _)
  have hW0 : ∀ p ∈ strip \ {((0 : ℝ), (0 : ℝ)), (0, h)},
      ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ) ≠ 0 := fun p hp =>
    ofReal_ne_zero.2 (weights_pos hp).ne'
  have hWs : ContDiffOn ℝ ∞ (fun p => ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ))
      (strip \ {(0, 0), (0, h)}) := ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_weights h)
  have hgs : ContDiffOn ℝ ∞ (fun p => ‖slowness h (pt p)‖ *
      ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ)⁻¹ * G p)
        (strip \ {(0, 0), (0, h)}) := (hNs.mul (hWs.inv hW0)).mul hG
  have hexp : ∀ q : ℝ × ℝ, ((Real.exp (π / 2 * q.2))⁻¹ : ℝ) = Real.exp (-(π / 2 * q.2)) :=
    fun q => (Real.exp_neg _).symm
  obtain ⟨c, η, hη, hηr, hηe, hηl, hηc⟩ := exists_solution hh hχ hχc h0 h1 hgs (fun σ => by
      obtain ⟨l, -, hl, hK⟩ := exists_endLimit_slowness h σ
      exact endLimit_datum h (fun _ => Real.exp_pos _) hK hl (hGe σ)) fun k hk => by
      obtain ⟨l, -, hl, hK⟩ := exists_endLimit_slowness_corner hh hk
      simp only [hexp]
      exact endLimit_datum_corner hh hk (fun _ => Real.exp_pos _) hK hl (hGc k hk)
  refine ⟨c, fun p => η p / ‖slowness h (pt p)‖, hη.mul (hNs.inv fun p _ => hN p), fun t => ?_,
    fun σ => ?_, fun k hk => ?_, fun p hp => ?_⟩
  · simp [div_im, (hηr t).1, (hηr t).2]
  · obtain ⟨l, -, hl, hK⟩ := exists_endLimit_slowness h σ
    exact endLimit_div_norm (fun _ => Real.exp_pos _) hK hl (hηl σ)
  · obtain ⟨l, -, hl, hK⟩ := exists_endLimit_slowness_corner hh hk
    have h2 := hηc k hk
    simp only [hexp] at h2
    exact endLimit_div_norm (fun _ => Real.exp_pos _) hK hl h2
  · have h2 := dbar_direction (fun q => slowness_ne_zero h (pt q)) hp.1 (hasFDerivWithinAt_comp_pt
      (analyticAt_slowness hp).differentiableAt.hasDerivAt) (differentiableWithinAt_marked hη hp)
    have h3 := hN p
    have h4 := slowness_ne_zero h (pt p)
    have h5 := hW0 p hp
    simp only [direction]
    rw [h2, hηe p hp]
    field_simp
    ring

end Published5.StraightRectangle

end
