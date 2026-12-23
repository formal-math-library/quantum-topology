/-
The vectors of the guides from edges to handles, behind the front.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowEdge

/-!
# The vectors of guides behind the front

Behind the front the real axis and its quarter turn are orthogonal. So the vector of a guide has a
simple form there, and the numbers which must not be zero are not zero if the handle is small.

## Main results

* `SeibergWitten.HeegaardPlug.Guide.vector_pos`: the vector, if the quarter turn is orthogonal.
* `SeibergWitten.HeegaardPlug.eventually_edgeGuide_vector_pos`: the numbers are not zero.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The square of the length, if the quarter turn takes `1` to `r * I`. -/
theorem turnSq_mul_I {r : ℝ} (hr : r ≠ 0) (u : ℂ × ℝ) :
    turnSq (r * I) u = r * u.1.re ^ 2 + u.1.im ^ 2 / r + u.2 ^ 2 := by
  simp [turnSq, quarterTurn]
  field_simp

namespace Guide

variable {E : Guide} {x : ℝ × ℝ} {r : ℝ}

/-- The pairing with the vector, if its first component is real. -/
theorem pairing_eq (hr : 0 < r) (hν : E.turn (E.curve x, x.2) = r * I)
    (hE : (E.vector x).1.im = 0) (b : ℝ) : E.pairing x (b * I, 1) = (E.vector x).2 := by
  have h0 : (E.turn (E.curve x, x.2)).im ≠ 0 := by simpa [hν] using hr.ne'
  have h1 : DifferentiableAt ℝ (turnSq (E.turn (E.curve x, x.2))) (E.vector x) :=
    ((contDiffAt_turnSq h0 _).comp (E.vector x) (contDiffAt_const.prodMk contDiffAt_id)
      |>.differentiableAt (by simp))
  have h2 := h1.hasFDerivAt.hasLineDerivAt (b * I, (1 : ℝ))
  have h3 : HasDerivAt (fun t : ℝ => r * (E.vector x).1.re ^ 2 + (t * b) ^ 2 / r +
      ((E.vector x).2 + t) ^ 2) (2 * (E.vector x).2) 0 := by
    refine ((((((hasDerivAt_id (0 : ℝ)).mul_const b).pow 2).div_const r).const_add _).add
      (((hasDerivAt_id (0 : ℝ)).const_add (E.vector x).2).pow 2)).congr_deriv ?_
    simp
  have h4 := h2.unique (h3.congr_of_eventuallyEq (.of_forall fun t => ?_))
  · rw [pairing, h4]
    ring
  · dsimp only
    rw [hν, turnSq_mul_I hr.ne']
    simp [hE]

/-- The vector, if the real axis and its quarter turn are orthogonal. -/
theorem vector_pos {a a' b : ℝ} (hr : 0 < r) (hν : E.turn (E.curve x, x.2) = r * I)
    (h1 : fderiv ℝ E.curve x (1, 0) = a + a' * I)
    (h2 : fderiv ℝ E.curve x (0, 1) = b - (E.sign * r * a : ℝ) * I)
    (h0 : 0 < 1 + (E.sign ^ 2 * r * a ^ 2 + E.sign * a' * b)) :
    (E.vector x).1.im = 0 ∧ 0 < (E.vector x).2 := by
  have h3 : fderiv ℝ E.curve x (0, 1) + E.sign *
      quarterTurn (E.turn (E.curve x, x.2)) (fderiv ℝ E.curve x (1, 0)) =
        (b - E.sign * a' / r : ℝ) := by
    rw [h1, h2, hν]
    simp [quarterTurn]
    ring
  have h4 : 1 - E.sign * (conj (fderiv ℝ E.curve x (1, 0)) * fderiv ℝ E.curve x (0, 1)).im =
      1 + (E.sign ^ 2 * r * a ^ 2 + E.sign * a' * b) := by
    rw [h1, h2]
    simp
    ring
  have h5 : E.vector x = (√(turnSq (E.turn (E.curve x, x.2)) ((b - E.sign * a' / r : ℝ),
      1 + (E.sign ^ 2 * r * a ^ 2 + E.sign * a' * b))))⁻¹ • (((b - E.sign * a' / r : ℝ) : ℂ),
        1 + (E.sign ^ 2 * r * a ^ 2 + E.sign * a' * b)) := by
    rw [← h3, ← h4]
    rfl
  rw [h5, hν, turnSq_mul_I hr.ne']
  refine ⟨by simp, mul_pos (inv_pos.2 (Real.sqrt_pos.2 ?_)) h0⟩
  have := pow_pos h0 2
  simp only [ofReal_re, ofReal_im]
  positivity

end Guide

variable {w σ κ ℓ μ d D : ℝ} {C : ℕ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ} {h : ℝ → ℝ}

/-- The derivatives of the curve behind the front. -/
theorem IsEdge.fderiv_edgeCurve (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hh : Continuous h) {x : ℝ × ℝ} (hx : x.2 ∈ Ioo μ D) :
    let θ (s : ℝ) : ℝ := (f (s, 0)).re
    let ξ := edgeCurve σ μ d D (stripTurn μ ν h) f
    fderiv ℝ ξ x (1, 0) = (neckCut μ d D x.2 * deriv θ x.1 : ℝ) +
      (σ * deriv (deriv θ) x.1 * (∫ t in x.2..D, neckCut μ d D t * h t) : ℝ) * I ∧
    fderiv ℝ ξ x (0, 1) = (deriv (neckCut μ d D) x.2 * θ x.1 : ℝ) -
      (σ * h x.2 * (neckCut μ d D x.2 * deriv θ x.1) : ℝ) * I := by
  intro θ ξ
  have hc : ContDiff ℝ ∞ (neckCut μ d D) := contDiff_neckCut
  have hθ : ContDiff ℝ ∞ θ := hf.contDiff_re hℓ
  have hθ' : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have hG : HasDerivAt (fun r => ∫ t in r..D, neckCut μ d D t * h t)
      (-(neckCut μ d D x.2 * h x.2)) x.2 :=
    intervalIntegral.integral_hasDerivAt_left ((hc.continuous.mul hh).intervalIntegrable _ _)
      ((hc.continuous.mul hh).stronglyMeasurableAtFilter _ _) (hc.continuous.mul hh).continuousAt
  have h1 : ξ =ᶠ[𝓝 x] fun x => ((neckCut μ d D x.2 * θ x.1 : ℝ) : ℂ) +
      ((σ * deriv θ x.1 * (∫ t in x.2..D, neckCut μ d D t * h t) : ℝ) : ℂ) * I := by
    filter_upwards [continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx)] with y hy
    refine (edgeCurve_eq_of_ge hμ hy.1.le hy.2.le).trans ?_
    push_cast
    ring
  have hs : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have ht : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have d1 := (hc.differentiable (by simp) x.2).hasDerivAt.comp_hasFDerivAt x ht
  have d2 := (hθ.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x hs
  have d3 := (hθ'.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x hs
  have d4 := hG.comp_hasFDerivAt x ht
  have h2 := ((ofRealCLM.hasFDerivAt.comp x (d1.mul d2)).add ((ofRealCLM.hasFDerivAt.comp x
    ((d3.const_mul σ).mul d4)).mul_const I)).congr_of_eventuallyEq h1
  rw [h2.fderiv]
  constructor <;>
  · simp
    ring

/-- **The numbers which must not be zero** are not zero behind the front, if the handle is small. -/
theorem eventually_edgeGuide_vector_pos (hσ : σ = 1 ∨ σ = -1) (hκ : 0 ≤ κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)
    (ν : ℂ × ℝ → ℂ) (hd : 2 < d) (H : Handle w d) :
    ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f →
      let E := edgeGuide w σ μ d D ν (neckHeight H.stretch μ D) f
      ∀ s, ∀ t ∈ Ioo μ D, 0 < (E.vector (s, t)).2 ∧
        E.pairing (s, t) ((fderiv ℝ E.curve (s, t) (0, 1)).im * I, 1) ≠ 0 := by
  have h1 : ∀ᶠ μ : ℝ in 𝓝[>] 0, C 0 * C 2 * (2 / (d - 2)) * d * μ ^ 2 < 1 := by
    have h2 : Tendsto (fun μ : ℝ => C 0 * C 2 * (2 / (d - 2)) * d * μ ^ 2) (𝓝 0)
        (𝓝 (C 0 * C 2 * (2 / (d - 2)) * d * 0 ^ 2)) := (tendsto_id.pow 2).const_mul _
    exact (h2.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simp))
  filter_upwards [h1, self_mem_nhdsWithin] with μ h1 hμ D f hf E s t ht
  replace hμ : 0 < μ := hμ
  have hh : ContDiff ℝ ∞ (neckHeight H.stretch μ D) := contDiff_neckHeight H.contDiff_stretch
  have hh0 (t : ℝ) : 0 < neckHeight H.stretch μ D t := neckHeight_pos H.stretch_pos hμ.ne' t
  obtain ⟨h2, h3⟩ := hf.fderiv_edgeCurve (d := d) hℓ hμ hh.continuous (x := (s, t)) ht
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re
  set G := ∫ τ in t..D, neckCut μ d D τ * neckHeight H.stretch μ D τ
  have h4 : E.turn (E.curve (s, t), t) = neckHeight H.stretch μ D t * I := if_neg ht.1.not_gt
  have h5 : |σ * (σ * deriv (deriv θ) s * G) * (deriv (neckCut μ d D) t * θ s)| < 1 := by
    have h6 := abs_deriv_neckCut_le (D := D) hd hμ t
    split_ifs at h6 with h7
    · rw [abs_nonpos_iff.1 h6, zero_mul, mul_zero, abs_zero]
      exact one_pos
    rw [not_le] at h7
    have h8 : |θ s| ≤ C 0 := (abs_re_le_norm _).trans (hf.norm_le s 0 ⟨by linarith, hℓ⟩)
    have h9 : |deriv (deriv θ) s| ≤ C 2 :=
      (hf.abs_deriv_le hℓ s 1).trans (mul_le_of_le_one_right (hf.nonneg hℓ 2)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])))
    have h10 : |G| ≤ μ ^ 2 * (μ * d) := by
      have g1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := D) (C := μ ^ 2)
        (f := fun τ => neckCut μ d D τ * neckHeight H.stretch μ D τ) fun τ hτ => ?_
      · refine g1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ))
        rw [abs_of_nonneg (sub_nonneg.2 ht.2.le)]
        linarith
      · rw [uIoc_of_le ht.2.le] at hτ
        have g2 : (D - τ) / μ ≤ d := by
          rw [div_le_iff₀ hμ]
          linarith [hτ.1]
        rw [neckHeight, H.stretch_eq_one _ g2, one_pow, mul_one, norm_mul,
          Real.norm_of_nonneg (sq_nonneg μ)]
        exact mul_le_of_le_one_left (sq_nonneg μ) (abs_neckCut_le τ)
    have h11 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, h11, one_mul, one_mul]
    have h12 := hf.nonneg hℓ 0
    have h13 := hf.nonneg hℓ 2
    refine lt_of_le_of_lt ((mul_le_mul (mul_le_mul h9 h10 (abs_nonneg _) h13) (mul_le_mul h6 h8
      (abs_nonneg _) ((abs_nonneg _).trans h6)) (by positivity) (by positivity)).trans_eq ?_) h1
    field_simp
  obtain ⟨h6, h7⟩ := Guide.vector_pos (E := E) (hh0 t) h4 h2 h3 (by
    have h8 : 0 ≤ σ ^ 2 * neckHeight H.stretch μ D t * (neckCut μ d D t * deriv θ s) ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg σ) (hh0 t).le) (sq_nonneg _)
    have h9 := neg_lt_of_abs_lt h5
    show 0 < 1 + (σ ^ 2 * neckHeight H.stretch μ D t * (neckCut μ d D t * deriv θ s) ^ 2 +
      σ * (σ * deriv (deriv θ) s * G) * (deriv (neckCut μ d D) t * θ s))
    linarith)
  exact ⟨h7, (Guide.pairing_eq (hh0 t) h4 h6 _).trans_ne h7.ne'⟩

end SeibergWitten.HeegaardPlug
