/-
The curves that lead the points of the curves of a diagram to the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLines

/-!
# The curve of a constant edge

Lemmas only.  If the edge of a disc is one point, then nothing moves, and the field behind the pages
follows one real curve.

## Main results

* `SeibergWitten.HeegaardPlug.stillCurve`: the curve.
* `SeibergWitten.HeegaardPlug.curlField_cutForm_const`: the field near the curve.
-/

open Complex Filter Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w σ μ d D y : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ}

/-- The curve of a constant edge. -/
def stillCurve (μ d D y t : ℝ) : ℝ :=
  neckCut μ d D t * y + Real.smoothTransition (2 - 16 * t / μ) * (y - neckCut μ d D t * y)

/-- The curve is smooth. -/
theorem contDiff_stillCurve : ContDiff ℝ ∞ (stillCurve μ d D y) := by
  have h1 : ContDiff ℝ ∞ (neckCut μ d D) := contDiff_neckCut
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (2 - 16 * t / μ) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (h1.mul contDiff_const).add (h2.mul (contDiff_const.sub (h1.mul contDiff_const)))

/-- This is the curve of the guide. -/
theorem curve_edgeGuide (x : ℝ × ℝ) :
    (edgeGuide w σ μ d D ν h fun _ => (y : ℂ)).curve x = stillCurve μ d D y x.2 := by
  simp [edgeGuide, edgeCurve, stillCurve, neckCut]

/-- The curve does not move. -/
theorem fderiv_curve_edgeGuide (x : ℝ × ℝ) :
    fderiv ℝ (edgeGuide w σ μ d D ν h fun _ => (y : ℂ)).curve x =
      ofRealCLM.comp (deriv (stillCurve μ d D y) x.2 • .snd ℝ ℝ ℝ) := by
  rw [funext curve_edgeGuide]
  exact (ofRealCLM.hasFDerivAt.comp x ((contDiff_stillCurve.differentiable (by simp)
    x.2).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd)).fderiv

/-- The vector and the one-form of a constant edge. -/
theorem vector_edgeGuide_const (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D)
    (hh : ∀ t, 0 < h t) (x : ℝ × ℂ × ℝ) :
    let E := edgeGuide w σ μ d D ν h fun _ => (y : ℂ)
    let β := deriv (stillCurve μ d D y) x.2.2
    let k := (√(h x.2.2 * β ^ 2 + 1))⁻¹
    (E.vector (x.1, x.2.2)).2 = k ∧ E.form x = ((1 - k) * x.2.1.im, k * β * x.2.1.im) := by
  intro E β k
  obtain ⟨s, z, t⟩ := x
  have h1 : fderiv ℝ E.curve (s, t) = ofRealCLM.comp (β • .snd ℝ ℝ ℝ) :=
    fderiv_curve_edgeGuide (s, t)
  rcases lt_or_ge t μ with ht | ht
  · have h2 : t < D - μ * (d - 1) := by linarith
    have h3 : β = 0 := by
      have h3 : stillCurve μ d D y =ᶠ[𝓝 t] fun _ => y := by
        filter_upwards [gt_mem_nhds h2] with t ht
        have h3 : neckCut μ d D t = 1 := by
          refine Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 ?_)
          linarith [(le_div_iff₀ hμ).2 (show (d - 1) * μ ≤ D - t by linarith)]
        simp [stillCurve, h3]
      exact h3.deriv_eq.trans (deriv_const t y)
    have h4 : k = 1 := by simp [k, h3]
    constructor
    · rw [h4]
      simp [Guide.vector, h1, h3, quarterTurn, turnSq]
    · have h5 := cutForm_edgeGuide_eq_zero (w := w) (σ := σ) (ν := ν) (h := h)
        (r := fun _ => |z.im|) y hμ hd hD (.inl h2) s z
      rw [Guide.cutForm, smoothTransition_eq_one le_rfl, one_smul] at h5
      refine h5.trans (Prod.ext ?_ ?_) <;> simp [h4, h3]
  · have h2 (z : ℂ) : E.turn (z, t) = h t * I := if_neg ht.not_gt
    have h3 : E.vector (s, t) = k • ((β : ℂ), (1 : ℝ)) := by
      have h4 : turnSq (h t * I) ((β : ℂ), (1 : ℝ)) = h t * β ^ 2 + 1 := by
        simp [turnSq_mul_I (hh t).ne']
      simp [Guide.vector, h1, h2, quarterTurn, h4, k]
    have h4 : E.tilt (s, t) = 0 := tilt_edgeGuide ht (hh t) <|
      (congrArg (fun v : ℂ × ℝ => v.1.im) h3).trans (by simp)
    constructor
    · simp [h3]
    · simp [Guide.form, h3, h4, curve_edgeGuide, E]

/-- The cut-off functions are constant to first order where they are one. -/
theorem hasFDerivAt_cut {r : ℝ → ℝ} {x : ℂ × ℝ} (hr : DifferentiableAt ℝ r x.2)
    (h0 : 0 < r x.2) (hx : |x.1.im| ≤ r x.2) :
    HasFDerivAt (fun x : ℂ × ℝ => Real.smoothTransition (2 - (x.1.im / r x.2) ^ 2))
      (0 : ℂ × ℝ →L[ℝ] ℝ) x := by
  have h1 : DifferentiableAt ℝ (fun x : ℂ × ℝ => 2 - (x.1.im / r x.2) ^ 2) x := by
    have h1 : DifferentiableAt ℝ (fun x : ℂ × ℝ => x.1.im) x :=
      imCLM.differentiableAt.comp x differentiableAt_fst
    have h2 : DifferentiableAt ℝ (fun x : ℂ × ℝ => r x.2) x := hr.comp x differentiableAt_snd
    have h3 := h0.ne'
    fun_prop (disch := assumption)
  have h2 : 1 ≤ 2 - (x.1.im / r x.2) ^ 2 := by
    have h2 : |x.1.im / r x.2| ≤ 1 := by
      rw [abs_div, abs_of_pos h0]
      exact div_le_one_of_le₀ hx h0.le
    linarith [(sq_le_one_iff_abs_le_one _).2 h2]
  have h3 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 - (x.1.im / r x.2) ^ 2)).hasDerivAt.comp_hasFDerivAt x h1.hasFDerivAt
  rwa [Real.deriv_smoothTransition_of_one_le h2, zero_smul] at h3

/-- The speed along the curve is smooth. -/
theorem contDiff_speed (hh : ContDiff ℝ ∞ h) (hh0 : ∀ t, 0 < h t) :
    ContDiff ℝ ∞ fun t => (√(h t * deriv (stillCurve μ d D y) t ^ 2 + 1))⁻¹ := by
  have hβ : ContDiff ℝ ∞ (deriv (stillCurve μ d D y)) :=
    (contDiff_infty_iff_deriv.1 contDiff_stillCurve).2
  have h1 (t) : 0 < h t * deriv (stillCurve μ d D y) t ^ 2 + 1 := by have := hh0 t; positivity
  exact (((hh.mul (hβ.pow 2)).add contDiff_const).sqrt fun t => (h1 t).ne').inv fun t =>
    (Real.sqrt_pos.2 (h1 t)).ne'

/-- **The field of a constant edge** follows the curve, and the height above it times the speed does
not change. -/
theorem curlField_cutForm_const (hμ : 0 < μ) (hd : 2 < d) (hD : μ * d ≤ D) (hh : ContDiff ℝ ∞ h)
    (hh0 : ∀ t, 0 < h t) {r : ℝ → ℝ} {z : ℂ} {t : ℝ} (hr : DifferentiableAt ℝ r t) (h0 : 0 < r t)
    (hz : |z.im| ≤ r t) :
    let κ (t : ℝ) := (√(h t * deriv (stillCurve μ d D y) t ^ 2 + 1))⁻¹
    curlField ((edgeGuide w σ μ d D ν h fun _ => (y : ℂ)).cutForm r) (0, z, t) =
      (⟨κ t * deriv (stillCurve μ d D y) t, -(deriv κ t * z.im)⟩, κ t) := by
  intro κ
  let E := edgeGuide w σ μ d D ν h fun _ => (y : ℂ)
  let β := deriv (stillCurve μ d D y)
  have hβ : ContDiff ℝ ∞ β := (contDiff_infty_iff_deriv.1 contDiff_stillCurve).2
  have hκ : ContDiff ℝ ∞ κ := contDiff_speed hh hh0
  have hκ' : HasDerivAt κ (deriv κ t) t := (hκ.differentiable (by simp) t).hasDerivAt
  have h5 : HasFDerivAt Prod.snd (.snd ℝ ℝ (ℂ × ℝ)) ((0 : ℝ), z, t) := hasFDerivAt_snd
  have h1 := imCLM.hasFDerivAt.comp _ ((hasFDerivAt_fst (𝕜 := ℝ)).comp _ h5)
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ)).comp _ h5
  have h3 := ((hκ.mul hβ).differentiable (by simp) t).hasDerivAt
  have h4 : HasFDerivAt (E.cutForm r) _ (0, z, t) :=
    (((hasFDerivAt_cut (x := (z, t)) hr h0 hz).comp (0, z, t) h5).smul
      ((((hκ'.comp_hasFDerivAt (0, z, t) h2).const_sub 1).mul h1).prodMk
        ((h3.comp_hasFDerivAt (0, z, t) h2).mul h1))).congr_of_eventuallyEq
          (.of_forall fun x => congrArg _ (vector_edgeGuide_const hμ hd hD hh0 x).2)
  rw [curlField, h4.fderiv]
  simp [smoothTransition_eq_one hz, mul_comm, β]

end SeibergWitten.HeegaardPlug
