/-
The weights of the equation on the rectangle at its four vertices.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Symmetries
import Canon.Lemmas.Published5.StraightRectangle.Direction

/-!
# The weights at the vertices

The lengths of the unknowns of the rectangle are measured by a function without zeros that, times a
weight of the equation on the strip, has a limit without zeros at each of the four vertices.

## Main results

* `Published5.StraightRectangle.endLimit_datum`,
  `Published5.StraightRectangle.endLimit_datum_corner`: right-hand sides of the operator give
  right-hand sides of the Cauchy-Riemann equation.
* `Published5.StraightRectangle.endLimit_div_norm`: solutions of this give unknowns.
-/

open scoped ContDiff Real Topology ComplexConjugate
open Set Complex Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Published5.StraightRectangle

variable {h k : ℝ}

/-- The lengths of functions with limits without zeros. -/
theorem endLimit_norm {f : ℝ × ℝ → ℂ} {l : ℝ → ℂ} {σ : ℤˣ} (hf : EndLimit f l σ)
    (h0 : ∀ s, l s ≠ 0) : EndLimit (fun p => (‖f p‖ : ℂ)) (fun s => (‖l s‖ : ℂ)) σ :=
  hf.comp (isOpen_ne.preimage continuous_snd) (Φ := fun a : ℝ × ℂ => (‖a.2‖ : ℂ))
    (fun a ha => (ofRealCLM.contDiff.contDiffAt.comp a
      ((contDiffAt_norm ℝ ha.2).comp a contDiffAt_snd)).contDiffWithinAt) fun s _ => h0 s

/-- The inverse weight at a moved point is smooth off this point. -/
theorem contDiffAt_inv_triangleWeight {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => (triangleWeight p)⁻¹) p :=
  (contDiffAt_triangleWeight hp).inv (triangleWeight_pos hp).ne'

/-- The weight of the second marked point at the ends of the strip. -/
theorem endLimit_triangleWeight_sub (h : ℝ) (σ : ℤˣ) :
    EndLimit (fun p => (triangleWeight (p - (0, h)))⁻¹) (fun _ => 1) σ := by
  refine endLimit_of_convergesAtEnd (R := |h|) (fun p hp => ?_) contDiffOn_const ?_
  · have hp0 : p - (0, h) ≠ 0 := fun e => by
      have h2 := hp.2
      rw [sub_eq_zero.1 e] at h2
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h2 <;> cases abs_cases h <;> linarith
    exact ((contDiffAt_inv_triangleWeight hp0).comp p
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  · have h1 := convergesAtEnd_translate (endLimit_triangleWeight σ).2.convergesAtEnd h
    rwa [show (fun q : ℝ × ℝ => (triangleWeight (q.1, q.2 - h))⁻¹) =
      fun p => (triangleWeight (p - (0, h)))⁻¹ from funext fun p => by
        rw [show p - (0, h) = (p.1, p.2 - h) from Prod.ext (sub_zero p.1) rfl]] at h1

/-- The weight of one marked point at the other one. -/
theorem endLimit_triangleWeight_add (hk : k ≠ 0) :
    EndLimit (fun q => (triangleWeight (cornerPoint q + (0, k)))⁻¹)
      (fun _ => (triangleWeight (0, k))⁻¹) (-1) := by
  refine (endLimit_cornerPoint.comp (Φ := fun a : ℝ × ℝ × ℝ => (triangleWeight (a.2 + (0, k)))⁻¹)
    (V := {a | a.2 + (0, k) ≠ 0}) (isOpen_ne_fun (by fun_prop) continuous_const)
    (fun a ha => ((contDiffAt_inv_triangleWeight ha.2).comp a
      (contDiffAt_snd.add contDiffAt_const)).contDiffWithinAt) fun s _ => ?_).congr_limit
        fun _ _ => by simp
  simp [Prod.ext_iff, hk]

variable {K G η : ℝ × ℝ → ℂ} {e : ℝ × ℝ → ℝ} {l : ℝ → ℂ} {σ : ℤˣ}

/-- The length of a function whose product with a positive weight has a limit. -/
theorem endLimit_mul_norm (he : ∀ p, 0 < e p) (hK : EndLimit (fun p => (e p : ℂ) * K p) l σ)
    (hl : ∀ s, l s ≠ 0) : EndLimit (fun p => (e p : ℂ) * ‖K p‖) (fun s => (‖l s‖ : ℂ)) σ :=
  (endLimit_norm hK hl).congr (T₀ := 0) fun p _ _ => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (he p).le, ofReal_mul]

/-- **The right-hand sides at the ends of the strip.** -/
theorem endLimit_datum (h : ℝ) (he : ∀ p, 0 < e p) (hK : EndLimit (fun p => (e p : ℂ) * K p) l σ)
    (hl : ∀ s, l s ≠ 0) (hG : EndLimit G (fun _ => 0) σ) : EndLimit (fun p => (e p : ℂ) *
      (‖K p‖ * ((triangleWeight (p - (0, h)) * triangleWeight p : ℝ) : ℂ)⁻¹ * G p)) (fun _ => 0)
        σ := by
  have h1 := ((endLimit_triangleWeight_sub h σ).comp_contDiff ofRealCLM.contDiff)
  have h2 := (endLimit_triangleWeight σ).2.comp_contDiff ofRealCLM.contDiff
  refine (endLimit_mul_zero (endLimit_mul (endLimit_mul_norm he hK hl) (endLimit_mul h1 h2))
    hG).congr (T₀ := 0) fun p _ _ => ?_
  simp only [ofRealCLM_apply]
  push_cast
  rw [mul_inv]
  ring

/-- **The right-hand sides at the marked points.** -/
theorem endLimit_datum_corner (hh : 0 < h) (hk : k = 0 ∨ k = h) (he : ∀ q, 0 < e q)
    (hK : EndLimit (fun q => (e q : ℂ) * K q) l (-1)) (hl : ∀ s, l s ≠ 0)
    (hG : EndLimit G (fun _ => 0) (-1)) :
    EndLimit (fun q => (e q : ℂ) * (conj (cornerDerivative q) * (‖K q‖ *
      ((triangleWeight (cornerPoint q + (0, k) - (0, h)) *
        triangleWeight (cornerPoint q + (0, k)) : ℝ) : ℂ)⁻¹ * G q))) (fun _ => 0) (-1) := by
  obtain ⟨-, l', -, hE⟩ := exists_endLimit_cornerFactor
  obtain ⟨c, hc, hW⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ q, triangleWeight (cornerPoint q + (0, k) - (0, h)) *
      triangleWeight (cornerPoint q + (0, k)) =
        triangleWeight (cornerPoint q + (0, c)) * triangleWeight (cornerPoint q) := by
    rcases hk with rfl | rfl
    · refine ⟨-h, neg_ne_zero.2 hh.ne', fun q => ?_⟩
      rw [show cornerPoint q + (0, 0) - (0, h) = cornerPoint q + (0, -h) by
        ext <;> simp [sub_eq_add_neg], show cornerPoint q + (0, 0) = cornerPoint q from add_zero _]
    · exact ⟨k, hh.ne', fun q => by rw [add_sub_cancel_right, mul_comm]⟩
  refine (endLimit_mul_zero (endLimit_mul (endLimit_mul_norm he hK hl) (endLimit_mul
    ((endLimit_triangleWeight_add hc).comp_contDiff ofRealCLM.contDiff)
    (hE.comp_contDiff conjCLE.contDiff))) hG).congr (T₀ := 0) fun q _ _ => ?_
  rw [hW]
  simp only [ofRealCLM_apply, conjCLE_apply, map_div₀, conj_ofReal]
  push_cast
  rw [mul_inv]
  ring

/-- **The solutions at the four vertices.** -/
theorem endLimit_div_norm (he : ∀ p, 0 < e p) (hK : EndLimit (fun p => (e p : ℂ) * K p) l σ)
    (hl : ∀ s, l s ≠ 0) (hη : EndLimit (fun p => (e p : ℂ) * η p) (fun _ => 0) σ) :
    EndLimit (fun p => η p / ‖K p‖) (fun _ => 0) σ := by
  refine (endLimit_mul_zero (endLimit_inv (endLimit_mul_norm he hK hl) fun s => ofReal_ne_zero.2
    (norm_ne_zero_iff.2 (hl s))) hη).congr (T₀ := 0) fun p _ _ => ?_
  have h1 : (e p : ℂ) ≠ 0 := ofReal_ne_zero.2 (he p).ne'
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ h1, one_mul, div_eq_inv_mul]

end Published5.StraightRectangle

end
