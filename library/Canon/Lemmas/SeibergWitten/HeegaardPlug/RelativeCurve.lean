/-
A criterion for one-forms that vanish on the surface of a curve to be positive near this surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeFar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeNear

/-!
# Positive one-forms near a curve

The one-form of a guide vanishes on the surface of its curve. Near the curve it is positive if a
quadratic form, given by the derivatives of the curve and of its vector, is large enough.

## Main result

* `SeibergWitten.HeegaardPlug.Guide.exists_isPositiveForm`
-/

open Complex Set
open scoped ComplexConjugate Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A one-form is positive near the curve** if a quadratic form is positive. -/
theorem Guide.exists_isPositiveForm {E : Guide} {r p q : ℝ → ℝ} {g s t : ℝ} {z ν : ℂ} {V : ℂ × ℝ}
    (hσ : E.sign ≠ 0) (hw : E.period ≠ 0) (hν : 0 < ν.im)
    (hξ : ContDiffAt ℝ 2 E.curve (s, t)) (hv : DifferentiableAt ℝ E.vector (s, t))
    (hl : 0 < (E.vector (s, t)).2) (hr : ContinuousAt r t) (hz : |z.im| < r t)
    (hp : DifferentiableAt ℝ p t) (hp' : 0 < deriv p t) (hq : HasDerivAt q (-g) t) (hg : 0 < g) :
    let l := (E.vector (s, t)).2
    let u := z - E.curve (s, t)
    let D (a : ℝ × ℝ) : ℂ := fderiv ℝ E.curve (s, t) a -
      (u.im * (fderiv ℝ E.vector (s, t) a).2 / l : ℝ) * I
    let φ := 2 * π * u.re / E.period
    let k := deriv p t * (l * u.im) ^ 2 + g * (1 - Real.cos φ)
    let A := E.relativeForm r p q
    V.2 + (conj V.1 * quarterTurn ν (D (0, 1))).im ≠ 0 →
    (∀ c ∈ Icc (-1 : ℝ) 1, ∀ v : ℂ × ℝ, let w := fieldTurn E.sign ν V v
      let β := v.1 - v.2 * D (0, 1)
      (k * w.1 ^ 2 + turnSq ν (β, 0)) / 16 ≤
        l * (conj β * (w.2.1 - w.2.2 * D (0, 1) - w.1 * D (1, 0))).im + E.sign * w.1 * (k * v.2 +
          (2 * p t * l ^ 2 * u.im * β.im - q t * (2 * π / E.period) * Real.sin φ * β.re)) +
            c * w.1 * (-(l * u.im) * β.re)) →
    ∃ m, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
      ((∀ k : ℤ, z ≠ E.curve (s, t) + k * E.period) → 0 < m) ∧
        IsPositiveForm E.sign m ν V A (s, z, t) := by
  intro l u D φ k A h1 h2
  have h3 : 0 ≤ g * (1 - Real.cos φ) := mul_nonneg hg.le (sub_nonneg.2 (Real.cos_le_one φ))
  have h4 : 0 ≤ deriv p t * (l * u.im) ^ 2 := by positivity
  refine ⟨k / 32, ?_, fun h5 => ?_, ?_⟩
  · have h5 : Real.smoothTransition (2 - (z.im / r t) ^ 2) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h6 : 0 < r t := (abs_nonneg _).trans_lt hz
      have h7 : |z.im / r t| ≤ 1 := by
        rw [abs_div, abs_of_pos h6, div_le_one h6]
        exact hz.le
      linarith [(sq_le_one_iff_abs_le_one _).2 h7]
    have h6 : (A (s, z, t)).1.1 = z.im - l * u.im := by
      simp only [A, Guide.relativeForm, h5, one_mul, l, u]
    rw [h6, sub_sub_cancel]
    linarith
  · refine div_pos ?_ (by norm_num)
    rcases ne_or_eq u.im 0 with h6 | h6
    · have : 0 < deriv p t * (l * u.im) ^ 2 := by positivity
      linarith
    · have h7 : Real.cos φ ≠ 1 := by
        intro h7
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff φ).1 h7
        have h8 : u.re = n * E.period := by
          have h9 : (n : ℝ) * (2 * π) * E.period = 2 * π * u.re := by
            rw [hn]
            exact div_mul_cancel₀ _ hw
          refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
          linarith
        refine h5 n (eq_add_of_sub_eq' (Complex.ext ?_ ?_))
        · exact h8.trans (by simp)
        · exact h6.trans (by simp)
      have : 0 < g * (1 - Real.cos φ) :=
        mul_pos hg (sub_pos.2 ((Real.cos_le_one φ).lt_of_ne h7))
      linarith
  · refine isPositiveForm_of_near hσ hν (add_nonneg h4 h3) h1 fun c hc v => ?_
    intro w
    have h5 := E.timeFormDeriv_relativeForm (x := (s, z, t)) hξ hv hl.ne' hp hq.differentiableAt
      hr hz v w
    rw [h5.1, h5.2, hq.deriv]
    refine (h2 c hc v).trans_eq ?_
    simp only [k, w, φ, u, l, D]
    ring

end SeibergWitten.HeegaardPlug
