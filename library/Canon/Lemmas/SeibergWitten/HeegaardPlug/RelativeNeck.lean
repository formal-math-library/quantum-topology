/-
One-forms that vanish on the surface of a curve from an edge to a handle are positive near this
surface in the neck of the handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckQuadratic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeCurve

/-!
# Positive one-forms in the neck, near the curve

In the neck of a handle the lines that follow a curve from an edge turn fast. Still the one-form
that vanishes on the surface of the curve is positive near this surface, if it grows fast enough.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_isPositiveForm_near_neck`
-/

open Complex Filter Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A one-form is positive near the curve, if the curve is given by small numbers. -/
private theorem exists_isPositiveForm_of_numbers {E : Guide} {r p q : ℝ → ℝ} {z : ℂ} {V : ℂ × ℝ}
    {μ s t l t' a u x y o m n K g : ℝ} (hσ : E.sign ^ 2 = 1) (hw : E.period ≠ 0) (hμ : 0 < μ)
    (hξ : ContDiffAt ℝ 2 E.curve (s, t)) (hv : DifferentiableAt ℝ E.vector (s, t))
    (hr : ContinuousAt r t) (hz : |z.im| < r t) (hp : DifferentiableAt ℝ p t)
    (hq : HasDerivAt q (-g) t) (hg : 0 < g) (hy : (z - E.curve (s, t)).im = μ ^ 2 * y)
    (hl : (E.vector (s, t)).2 = l) (hV : V = (⟨-(l * t') / μ, -(l * m * μ * (y + o))⟩, l))
    (h1 : fderiv ℝ E.curve (s, t) (0, 1) -
      (μ ^ 2 * y * (fderiv ℝ E.vector (s, t) (0, 1)).2 / l : ℝ) * I =
        ⟨-a / μ, -(E.sign * μ ^ 2 * x) - μ * y * m⟩)
    (h2 : fderiv ℝ E.curve (s, t) (1, 0) -
      (μ ^ 2 * y * (fderiv ℝ E.vector (s, t) (1, 0)).2 / l : ℝ) * I =
        ⟨x, E.sign * μ * u - μ ^ 2 * y * n⟩)
    (h : t' * (1 + (μ * x) ^ 2 - a * u) = a + u) (hK : 1 ≤ K) (hμK : 400000 * K ^ 4 * μ ≤ 1)
    (hl1 : l ∈ Icc (99 / 100) 1) (ht : |t'| ≤ 1 / 100) (hm : |m| ≤ 1 / 100) (hn : |n| ≤ 1 / 100)
    (hx : |x| ≤ K) (hu : |u| ≤ K * μ ^ 2) (ha : |a| ≤ K) (hy1 : |y| ≤ 1)
    (hp1 : 8 * μ ^ 2 * p t ^ 2 ≤ deriv p t) (hp2 : 1 ≤ μ ^ 3 * deriv p t)
    (hp3 : μ ^ 4 * deriv p t * y ^ 2 ≤ 1) :
    let φ := 2 * π * (z - E.curve (s, t)).re / E.period
    let G := √(g * (1 - Real.cos φ))
    let A := E.relativeForm r p q
    |q t * (2 * π / E.period) * Real.sin φ| / μ ≤ G / 4 → 26 * K ^ 2 * |o| ≤ G / 4 →
      g * (1 - Real.cos φ) ≤ 1 →
        ∃ m, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
          ((∀ k : ℤ, z ≠ E.curve (s, t) + k * E.period) → 0 < m) ∧
            IsPositiveForm E.sign m ((μ ^ 2 : ℝ) * I) V A (s, z, t) := by
  intro φ G A hR hqG hG
  have hp0 : 0 < deriv p t := by
    by_contra hp0
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos hμ 3).le (not_lt.1 hp0)
    linarith
  have hG2 : G ^ 2 = g * (1 - Real.cos φ) :=
    Real.sq_sqrt (mul_nonneg hg.le (sub_nonneg.2 (Real.cos_le_one φ)))
  have hl0 : 0 < l := by linarith [hl1.1]
  have ho : |o| ≤ 1 := by
    have e1 : |o| ≤ K ^ 2 * |o| := le_mul_of_one_le_left (abs_nonneg o) (one_le_pow₀ hK)
    have e2 : G ≤ 1 := Real.sqrt_le_one.2 hG
    linarith
  have hk : deriv p t * (l * (μ ^ 2 * y)) ^ 2 + G ^ 2 ≤ 2 := by
    rw [hG2]
    have e1 : deriv p t * (l * (μ ^ 2 * y)) ^ 2 = l ^ 2 * (μ ^ 4 * deriv p t * y ^ 2) := by ring
    have e2 : l ^ 2 ≤ 1 := pow_le_one₀ hl0.le hl1.2
    have e3 : l ^ 2 * (μ ^ 4 * deriv p t * y ^ 2) ≤ 1 * 1 := by gcongr
    linarith
  obtain ⟨m1, m2⟩ := neck_quadratic_le hσ hμ h hK hμK hl1 ht hm hn hx hu ha hy1 ho hp1 hp2 hR hqG hk
  subst hV
  refine E.exists_isPositiveForm (fun h0 => by norm_num [h0] at hσ) hw
    (by rw [mul_I_im, ofReal_re]; positivity) hξ hv
    (hl ▸ hl0) hr hz hp hp0 hq hg ?_ ?_
  · simp only [hy, hl, h1]
    exact m1
  · simp only [hy, hl, h1, h2]
    intro c hc v
    rw [← hG2]
    exact m2 c hc v

/-- The terms of the curve and of the weight are small. -/
private theorem weight_le {μ K B c d r e S W A Y : ℝ} (hμ : 0 < μ)
    (hB : 2 * (104 * K ^ 2 * c * d) ^ 2 ≤ B) (hr : r ∈ Icc 0 1) (he : e ∈ Icc 0 2)
    (hS : S ^ 2 ≤ 2 * e) (hA : A ∈ Icc 0 (d * r)) (hY : |Y| ≤ c * (μ ^ 3 * A))
    (hμB : 2 * B * μ ^ 2 ≤ 1) (hμW : 32 * B * μ ^ 2 * d ^ 2 * W ^ 2 ≤ 1) :
    |B * (μ ^ 3 * A) * W * S| / μ ≤ √(B * (r * μ ^ 2) * e) / 4 ∧
      26 * K ^ 2 * |Y * e / μ ^ 2| ≤ √(B * (r * μ ^ 2) * e) / 4 ∧ B * (r * μ ^ 2) * e ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨he0, he2⟩ := he
  obtain ⟨hA0, hA1⟩ := hA
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hA2 : A ^ 2 ≤ d ^ 2 * r := by
    calc A ^ 2 ≤ (d * r) ^ 2 := by gcongr
      _ = d ^ 2 * (r * r) := by ring
      _ ≤ d ^ 2 * (r * 1) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    calc _ = 16 * B ^ 2 * μ ^ 4 * W ^ 2 * A ^ 2 * S ^ 2 := by
          rw [mul_pow, div_pow, sq_abs]
          field_simp
          ring
      _ ≤ 16 * B ^ 2 * μ ^ 4 * W ^ 2 * (d ^ 2 * r) * (2 * e) := by gcongr
      _ = 32 * B * μ ^ 2 * d ^ 2 * W ^ 2 * (B * (r * μ ^ 2) * e) := by ring
      _ ≤ 1 * (B * (r * μ ^ 2) * e) := by gcongr
      _ = _ := one_mul _
  · rw [le_div_iff₀ (by norm_num)]
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : |Y * e / μ ^ 2| ≤ c * (μ * A) * e := by
      rw [abs_div, abs_mul, abs_of_nonneg he0, abs_of_pos (pow_pos hμ 2),
        div_le_iff₀ (pow_pos hμ 2)]
      calc _ ≤ c * (μ ^ 3 * A) * e := by gcongr
        _ = _ := by ring
    calc _ ≤ (26 * K ^ 2 * (c * (μ * A) * e) * 4) ^ 2 := by gcongr
      _ = (104 * K ^ 2 * c) ^ 2 * μ ^ 2 * A ^ 2 * (e * e) := by ring
      _ ≤ (104 * K ^ 2 * c) ^ 2 * μ ^ 2 * (d ^ 2 * r) * (e * 2) := by gcongr
      _ = 2 * (104 * K ^ 2 * c * d) ^ 2 * (r * μ ^ 2) * e := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ B * (1 * μ ^ 2) * 2 := by gcongr
      _ = 2 * B * μ ^ 2 := by ring
      _ ≤ _ := hμB

section

variable {w σ κ ℓ μ d D s t η K b : ℝ} {C : ℕ → ℝ} {S : ℝ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
  {z : ℂ}

/-- The derivatives of a product of functions of the two coordinates. -/
private theorem fderiv_mul_apply {A B : ℝ → ℝ} {y : ℝ × ℝ} (hA : DifferentiableAt ℝ A y.2)
    (hB : DifferentiableAt ℝ B y.1) :
    fderiv ℝ (fun y : ℝ × ℝ => A y.2 * B y.1) y (1, 0) = A y.2 * deriv B y.1 ∧
      fderiv ℝ (fun y : ℝ × ℝ => A y.2 * B y.1) y (0, 1) = deriv A y.2 * B y.1 := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y := hasFDerivAt_snd
  have h3 : fderiv ℝ (fun y : ℝ × ℝ => A y.2 * B y.1) y = _ :=
    ((hA.hasDerivAt.comp_hasFDerivAt y h2).mul (hB.hasDerivAt.comp_hasFDerivAt y h1)).fderiv
  rw [h3]
  simp [mul_comm]

/-- The derivative of the factor in the neck. -/
private theorem deriv_neckCut : deriv (neckCut μ d D) t =
    -(deriv (neckFade d) ((D - t) / μ) / μ) := by
  have h1 : HasDerivAt (fun t => (D - t) / μ) (-1 / μ) t := by
    simpa using ((hasDerivAt_id t).const_sub D).div_const μ
  refine ((((contDiff_neckFade d).differentiable (by simp) ((D - t) / μ)).hasDerivAt).comp t
    h1).deriv.trans ?_
  ring

/-- Small angles. -/
private theorem cos_bounds {β : ℝ} (hβ : |β| ≤ 1 / 1000) : 0 < Real.cos β ∧
    Real.cos β ∈ Icc (99 / 100) 1 ∧ |Real.tan β| ≤ 1 / 100 ∧
      Real.tan β * Real.cos β = Real.sin β := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := β)
  have h2 : β ^ 2 ≤ 1 / 1000 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg β]
  have h3 := Real.cos_le_one β
  have h4 : 0 < Real.cos β := by linarith
  have h5 : Real.tan β * Real.cos β = Real.sin β := Real.tan_mul_cos h4.ne'
  refine ⟨h4, ⟨by linarith, h3⟩, ?_, h5⟩
  have h6 : |Real.tan β| * Real.cos β ≤ 1 / 1000 := by
    rw [← abs_of_pos h4, ← abs_mul, h5]
    exact Real.abs_sin_le_abs.trans hβ
  nlinarith [abs_nonneg (Real.tan β)]

/-- The numbers that describe a guide near its curve, in the neck. -/
private theorem exists_numbers (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1) (hμ : 0 < μ)
    (hw : w ≠ 0) (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (ht : t ∈ Ioo μ D) (hS1 : S ((D - t) / μ) = 1) (hz : |z.im| < η * neckHeight S μ D t / 2)
    (hX : JetLE K (fun y : ℝ × ℝ => neckFade d y.2 * (f (y.1, 0)).re) (s, (D - t) / μ))
    (hY : JetLE (K * μ ^ 3) (fun y : ℝ × ℝ => σ * deriv (fun s => (f (s, 0)).re) y.1 *
      (μ ^ 3 * neckArea S d y.2)) (s, (D - t) / μ))
    (hβ : JetLE b (neckAngle S μ d fun s => (f (s, 0)).re) (s, (D - t) / μ)) (hb : b ≤ 1 / 1000) :
    let E := edgeGuide w σ μ d D ν (neckHeight S μ D) f
    let v := z - E.curve (s, t)
    let o := (E.curve (s, t)).im * (1 - Real.cos (2 * π * v.re / w)) / μ ^ 2
    ∀ y, v.im = μ ^ 2 * y → ∃ l t' a u x m n : ℝ, (E.vector (s, t)).2 = l ∧
      E.field η μ (neckHeight S μ D) (s, z, t) = (⟨-(l * t') / μ, -(l * m * μ * (y + o))⟩, l) ∧
      fderiv ℝ E.curve (s, t) (0, 1) -
        (μ ^ 2 * y * (fderiv ℝ E.vector (s, t) (0, 1)).2 / l : ℝ) * I =
          ⟨-a / μ, -(σ * μ ^ 2 * x) - μ * y * m⟩ ∧
      fderiv ℝ E.curve (s, t) (1, 0) -
        (μ ^ 2 * y * (fderiv ℝ E.vector (s, t) (1, 0)).2 / l : ℝ) * I =
          ⟨x, σ * μ * u - μ ^ 2 * y * n⟩ ∧
      t' * (1 + (μ * x) ^ 2 - a * u) = a + u ∧ l ∈ Icc (99 / 100) 1 ∧ |t'| ≤ 1 / 100 ∧
      |m| ≤ 1 / 100 ∧ |n| ≤ 1 / 100 ∧ |x| ≤ K ∧ |u| ≤ K * μ ^ 2 ∧ |a| ≤ K := by
  intro E v o y hy
  have hθ : ContDiff ℝ ∞ fun s => (f (s, 0)).re := hf.contDiff_re hℓ
  have h1 : E.curve (s, t) = _ := edgeCurve_eq hμ ht.1.le ht.2.le
  obtain ⟨h2, h3⟩ := hf.fderiv_edgeCurve (d := d) (h := neckHeight S μ D) hℓ hμ
    (contDiff_neckHeight hS).continuous (x := (s, t)) ht
  obtain ⟨-, h4, h5⟩ := fderiv_vector_edgeGuide (s := s) w hf hℓ hσ hμ hS hS0 hN ht
  have h6 := vector_edgeGuide (s := s) w hf hℓ hσ hμ ht hS (hS0 _) (hN s t ht)
  have h7 := field_edgeGuide (s := s) hf hℓ hσ hμ hw hS hS0 hN ht hz
  have h8 : neckHeight S μ D t = μ ^ 2 := by rw [neckHeight, hS1, one_pow, mul_one]
  rw [integral_neckHeight hμ, show neckCut μ d D t = neckFade d ((D - t) / μ) from rfl] at h2
  rw [deriv_neckCut, h8, show neckCut μ d D t = neckFade d ((D - t) / μ) from rfl] at h3
  have hθ' : ContDiff ℝ ∞ (deriv fun s => (f (s, 0)).re) := (contDiff_infty_iff_deriv.1 hθ).2
  have b1 := (fderiv_mul_apply (y := (s, (D - t) / μ))
    ((contDiff_neckFade d).differentiable (by simp) _) (hθ.differentiable (by simp) s))
  have b2 := (fderiv_mul_apply (A := fun r => μ ^ 3 * neckArea S d r)
    (B := fun s => σ * deriv (fun s => (f (s, 0)).re) s) (y := (s, (D - t) / μ))
    (((contDiff_neckArea hS d).differentiable (by simp) _).const_mul _)
      ((hθ'.differentiable (by simp) s).const_mul _)).1
  have b3 := hX.norm_fderiv_le
  have b4 := hY.norm_fderiv_le
  have b5 : (fun y : ℝ × ℝ => σ * deriv (fun s => (f (s, 0)).re) y.1 * (μ ^ 3 * neckArea S d y.2)) =
    fun y => μ ^ 3 * neckArea S d y.2 * (σ * deriv (fun s => (f (s, 0)).re) y.1) :=
      funext fun y => mul_comm _ _
  rw [b5] at b4
  have b6 {L : ℝ × ℝ →L[ℝ] ℝ} {B : ℝ} (h : ‖L‖ ≤ B) : |L (1, 0)| ≤ B ∧ |L (0, 1)| ≤ B := by
    constructor
    · simpa using L.le_of_opNorm_le h (1, 0)
    · simpa using L.le_of_opNorm_le h (0, 1)
  have b7 := b6 b3
  rw [b1.1, b1.2] at b7
  have b8 := (b6 b4).1
  rw [b2, deriv_const_mul_field] at b8
  have b9 := b6 hβ.norm_fderiv_le
  have b10 := hβ.abs_le
  have b11 : Real.tan (neckAngle S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ)) *
      (1 + μ ^ 2 * ((neckFade d ((D - t) / μ) * deriv (fun s => (f (s, 0)).re) s) ^ 2 -
        (f (s, 0)).re * deriv (deriv fun s => (f (s, 0)).re) s *
          (deriv (neckFade d) ((D - t) / μ) * neckArea S d ((D - t) / μ)))) =
      deriv (neckFade d) ((D - t) / μ) * (f (s, 0)).re +
        μ ^ 2 * deriv (deriv fun s => (f (s, 0)).re) s * neckArea S d ((D - t) / μ) := by
    have c1 := (hN s t ht).ne'
    rw [neckAngle, Real.tan_arctan, neckTangent]
    rw [neckRun] at c1 ⊢
    simp only [hS1, mul_one, one_mul, inv_one] at c1 ⊢
    rw [inv_mul_cancel_right₀ c1]
  simp only at b7 b8 h2 h3
  simp only [hS1, mul_one] at h6
  simp only [neckField, hS1, mul_one] at h7
  generalize neckAngle S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ) = β at *
  generalize fderiv ℝ (neckAngle S μ d fun s => (f (s, 0)).re) (s, (D - t) / μ) = β' at *
  generalize β' (1, 0) = β₁ at *
  generalize β' (0, 1) = β₂ at *
  generalize neckFade d ((D - t) / μ) = c₀ at *
  generalize deriv (neckFade d) ((D - t) / μ) = c₁ at *
  generalize neckArea S d ((D - t) / μ) = G at *
  generalize deriv (deriv fun s => (f (s, 0)).re) s = θ₂ at *
  generalize deriv (fun s => (f (s, 0)).re) s = θ₁ at *
  generalize (f (s, 0)).re = θ at *
  obtain ⟨d4, d3, d6, d5⟩ := cos_bounds (b10.trans hb)
  have d7 {a : ℝ} (ha : |a| ≤ b) : |Real.tan β * a| ≤ 1 / 100 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ha.trans (hb.trans (by norm_num)))).trans d6
  rw [← d5] at h4 h5 h6 h7
  refine ⟨Real.cos β, Real.tan β, c₁ * θ, μ ^ 2 * θ₂ * G, c₀ * θ₁, Real.tan β * β₂,
    -(Real.tan β * β₁), congrArg Prod.snd h6, ?_, ?_, ?_, ?_, d3, d6, d7 b9.2, ?_, b7.1, ?_, b7.2⟩
  · refine h7.trans (Prod.ext (Complex.ext ?_ ?_) rfl)
    · simp only [mul_comm]
    · have c1 : y = (z.im - σ * θ₁ * (μ ^ 3 * G)) / μ ^ 2 := by
        rw [eq_div_iff (by positivity), mul_comm, ← hy]
        simp only [v, h1, sub_im]
      simp only [c1, o, v, h1, sub_re]
      field_simp
      ring
  · refine (congrArg₂ (fun (a : ℂ) (b : ℝ) => a - (μ ^ 2 * y * b / Real.cos β : ℝ) * I) h3
      h5).trans (Complex.ext ?_ ?_)
    · simp only [sub_re, ofReal_re, mul_I_re, ofReal_im]
      ring
    · simp only [sub_im, ofReal_re, mul_I_im, ofReal_im]
      field_simp
      ring
  · refine (congrArg₂ (fun (a : ℂ) (b : ℝ) => a - (μ ^ 2 * y * b / Real.cos β : ℝ) * I) h2
      h4).trans (Complex.ext ?_ ?_)
    · simp only [sub_re, add_re, ofReal_re, mul_I_re, ofReal_im]
      ring
    · simp only [sub_im, add_im, ofReal_re, mul_I_im, ofReal_im]
      field_simp
      ring
  · rw [← b11]
    ring
  · rw [abs_neg]
    exact d7 b9.1
  · have e1 : μ ^ 3 * G * (σ * θ₂) = σ * (μ * (μ ^ 2 * θ₂ * G)) := by ring
    have e2 : |σ| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
    rw [e1, abs_mul, abs_mul, e2, one_mul, abs_of_pos hμ] at b8
    refine le_of_mul_le_mul_left (b8.trans_eq ?_) hμ
    ring

/-- The distance from the curve is small. -/
private theorem distance_le {μ K C₀ η P y z ξ : ℝ} (hμ : 0 < μ) (hη : η ∈ Ioc 0 (|C₀| + 1)⁻¹)
    (hμη : K * μ ≤ η / 2) (hz : |z| < η * μ ^ 2 / 2) (hξ : |ξ| ≤ K * μ ^ 3) (hy : z - ξ = μ ^ 2 * y)
    (hP : μ ^ 2 * μ ^ 2 * P ≤ C₀) : η ≤ 1 ∧ |y| ≤ 1 ∧ μ ^ 4 * P * y ^ 2 ≤ 1 := by
  have h1 : (|C₀| + 1) * η ≤ 1 :=
    (le_inv_mul_iff₀ (by positivity)).1 (hη.2.trans_eq (mul_one _).symm)
  have h2 := abs_nonneg C₀
  have h3 : |C₀| * η ≤ 1 := by linarith [hη.1]
  have h4 : η ≤ 1 := by linarith [mul_nonneg h2 hη.1.le]
  have h5 : |y| ≤ η := by
    refine le_of_mul_le_mul_left (a := μ ^ 2) ?_ (pow_pos hμ 2)
    calc _ = |z - ξ| := by rw [hy, abs_mul, abs_of_pos (pow_pos hμ 2)]
      _ ≤ |z| + |ξ| := abs_sub _ _
      _ ≤ η * μ ^ 2 / 2 + K * μ * μ ^ 2 := by
        gcongr
        exact hξ.trans_eq (by ring)
      _ ≤ η * μ ^ 2 / 2 + η / 2 * μ ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨h4, h5.trans h4, ?_⟩
  calc _ = μ ^ 2 * μ ^ 2 * P * y ^ 2 := by ring
    _ ≤ C₀ * y ^ 2 := by gcongr
    _ ≤ |C₀| * |y| ^ 2 := by
      rw [sq_abs]
      gcongr
      exact le_abs_self C₀
    _ ≤ |C₀| * η ^ 2 := by gcongr
    _ = |C₀| * η * η := by ring
    _ ≤ 1 * 1 := by
      have := hη.1
      gcongr
    _ = 1 := one_mul 1

/-- The one-form is positive near the curve at a point of the neck. -/
private theorem exists_isPositiveForm_neck {c B C₀ : ℝ} {p : ℝ → ℝ} (H : Handle w d)
    (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1) (hμ : 0 < μ) (hw : 0 < w) (hd : 3 ≤ d)
    (hD : μ * (d + 2) ≤ D) (ht : t ∈ Ioo (D - μ * d) (D - μ))
    (hN : ∀ s, ∀ t ∈ Ioo μ D,
      0 < neckRun H.stretch μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (hX : JetLE K (fun y : ℝ × ℝ => neckFade d y.2 * (f (y.1, 0)).re) (s, (D - t) / μ))
    (hY : JetLE (K * μ ^ 3) (fun y : ℝ × ℝ => σ * deriv (fun s => (f (s, 0)).re) y.1 *
      (μ ^ 3 * neckArea H.stretch d y.2)) (s, (D - t) / μ))
    (hβ : JetLE b (neckAngle H.stretch μ d fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (hb : b ≤ 1 / 1000) (hc : |deriv (fun s => (f (s, 0)).re) s| ≤ c) (hK : 1 ≤ K)
    (hB : 2 * (104 * K ^ 2 * c * d) ^ 2 < B) (hη : η ∈ Ioc 0 (|C₀| + 1)⁻¹)
    (hμK : 400000 * K ^ 4 * μ ≤ 1) (hμη : K * μ ≤ η / 2) (hμB : 2 * B * μ ^ 2 ≤ 1)
    (hμR : 32 * B * μ ^ 2 * d ^ 2 * (2 * π / w) ^ 2 ≤ 1) :
    let h := neckHeight H.stretch μ D
    let E := edgeGuide w σ μ d D ν h f
    |z.im| < η * collarHeight μ h t / 2 → IsSteepAt C₀ 1 η μ E.turn h p t →
      let A := E.edgeRelativeForm B η μ d D h p
      ∃ m, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
        ((∀ k : ℤ, z ≠ E.curve (s, t) + k * w) → 0 < m) ∧
        IsPositiveForm σ m (E.turn (z, t)) (E.field η μ h (s, z, t)) A (s, z, t) := by
  intro h E hz hp A
  have hS := H.contDiff_stretch
  have hS0 := H.stretch_pos
  have htD : t ∈ Ioo μ D := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hr : (D - t) / μ ∈ Ioo 1 d :=
    ⟨by rw [lt_div_iff₀ hμ]; linarith [ht.2], by rw [div_lt_iff₀ hμ]; linarith [ht.1]⟩
  have hS1 : H.stretch ((D - t) / μ) = 1 := H.stretch_eq_one _ hr.2.le
  have hht : h t = μ ^ 2 := by simp only [h, neckHeight, hS1, one_pow, mul_one]
  have hch : collarHeight μ h t = h t := collarHeight_eq hμ (by linarith [htD.1])
  have hr0 : 0 < neckFade d ((D - t) / μ) :=
    Real.smoothTransition.pos_of_pos (div_pos (by linarith [hr.1]) (by linarith))
  have hA := neckArea_mem_Icc (by linarith) H.stretch_eq_one (r := (D - t) / μ)
    ⟨by linarith [hr.1], hr.2.le⟩
  have hB0 : 0 < B := lt_of_le_of_lt (by positivity) hB
  have hW := hasDerivAt_collarWeight (B := B) (μ := μ) (d := d) (D := D) (t := t) (h := h)
    (contDiff_neckHeight hS).continuous
  have hW1 := collarWeight_eq (B := B) (d := d) (S := H.stretch) hμ
    (by linarith [htD.1] : μ / 16 ≤ t) htD.2.le
  rw [hch, hht, show neckCut μ d D t = neckFade d ((D - t) / μ) from rfl] at hW
  have hν : E.turn (z, t) = (μ ^ 2 : ℝ) * I := by
    rw [← hht]
    exact if_neg htD.1.le.not_gt
  have hp1 := hp.le_mul (hμ.trans htD.1)
  have hp2 := hp.mul_le (hμ.trans htD.1)
  have hp3 := hp.mul_sq_le z (by linarith [abs_nonneg z.im])
  have hpt := hp.differentiableAt
  rw [hch] at hz
  have hnum := exists_numbers (η := η) hf hℓ hσ hμ hw.ne' hS hS0 hN htD hS1 hz hX hY hβ hb
  have hξ : E.curve (s, t) = _ := edgeCurve_eq hμ htD.1.le htD.2.le
  have hY1 : |(E.curve (s, t)).im| ≤ K * μ ^ 3 := by
    rw [hξ]
    exact hY.abs_le
  have hY2 : |(E.curve (s, t)).im| ≤ c * (μ ^ 3 * neckArea H.stretch d ((D - t) / μ)) := by
    have e1 : |σ| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
    have e2 := mul_nonneg (pow_pos hμ 3).le hA.1
    rw [hξ, abs_mul, abs_mul, e1, one_mul, abs_of_nonneg e2]
    exact mul_le_mul_of_nonneg_right hc e2
  have hξ1 : ContDiffAt ℝ 2 E.curve (s, t) :=
    (contDiffAt_edgeCurve hf hℓ hμ hS htD).of_le (by norm_cast)
  have hv1 : DifferentiableAt ℝ E.vector (s, t) :=
    (fderiv_vector_edgeGuide w hf hℓ hσ hμ hS hS0 hN htD).1
  have hhc : Continuous (collarHeight μ h) :=
    continuous_collarHeight (contDiff_neckHeight hS).continuous
  obtain ⟨y, hy⟩ : ∃ y, (z - E.curve (s, t)).im = μ ^ 2 * y :=
    ⟨(z - E.curve (s, t)).im / μ ^ 2, by field_simp⟩
  obtain ⟨l, t', a, u, x, m, n, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hnum y hy
  have e2' : E.field η μ h (s, z, t) = _ := e2
  rw [hν] at hp3 ⊢
  rw [hht] at hp1 hp2 hz
  rw [mul_I_im, ofReal_re] at hp3
  clear hX hY hβ hN hf hξ hS hS0 hν
  obtain ⟨hη1, hy1, hy2⟩ := distance_le hμ hη hμη hz hY1 hy hp2
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = 2 * π * (z - E.curve (s, t)).re / w := ⟨_, rfl⟩
  obtain ⟨k1, k2, k3⟩ := weight_le (W := 2 * π / w) (S := Real.sin φ) (e := 1 - Real.cos φ) hμ hB.le
    ⟨hr0.le, (neckFade_mem_Icc d _).2⟩
    ⟨by linarith [Real.cos_le_one φ], by linarith [Real.neg_one_le_cos φ]⟩
    (by rw [Real.sin_sq]; linarith [sq_nonneg (1 - Real.cos φ)])
    ⟨hA.1, hA.2.trans (mul_le_mul_of_nonneg_right hr.2.le hr0.le)⟩ hY2 hμB hμR
  rw [hφ] at k1 k2 k3
  exact exists_isPositiveForm_of_numbers (E := E) (r := fun t => η * collarHeight μ h t / 2)
    hσ hw.ne' hμ hξ1 hv1 ((hhc.continuousAt.const_mul η).div_const 2) (by rw [hch, hht]; exact hz)
    hpt hW (mul_pos hB0 (mul_pos hr0 (pow_pos hμ 2))) hy e1 e2' e3 e4 e5 hK hμK e6 e7 e8 e9 e10 e11
    e12 hy1 hp3 (by linarith) hy2 (by rw [hW1]; exact k1) k2 k3

end

variable {w δ σ κ ℓ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ}

/-- **The one-form is positive near the curve**, in the neck. -/
theorem IsSqueeze.exists_isPositiveForm_near_neck (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) (C₀ : ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ B₀, ∀ B ≥ B₀, ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∃ C₁ ℓ₁ : ℝ,
      0 < ℓ₁ ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
        let h := neckHeight H.stretch μ D
        let E := edgeGuide w σ μ d D ν h f
        ∀ p s t z, t ∈ Ioo (D - μ * d) (D - μ) → |z.im| < η * collarHeight μ h t / 2 →
          IsSteepAt C₀ C₁ η μ E.turn h p t →
            let A := E.edgeRelativeForm B η μ d D h p
            ∃ m, deriv p t * (z.im - (A (s, z, t)).1.1) ^ 2 / 32 ≤ m ∧
              ((∀ k : ℤ, z ≠ E.curve (s, t) + k * w) → 0 < m) ∧
              IsPositiveForm σ m (E.turn (z, t)) (E.field η μ h (s, z, t)) A (s, z, t) := by
  set c := ∑ k ∈ Finset.range 5, |C k|
  have hc : 0 ≤ c := Finset.sum_nonneg fun k _ => abs_nonneg _
  obtain ⟨d₀, hd₀, h0⟩ := hν.exists_neck_bounds hδ hσ hc (B := 1000) (by norm_num)
  refine ⟨d₀, fun d hd H => ?_⟩
  obtain ⟨K, hK1, h1⟩ := h0 d hd H
  refine ⟨2 * (104 * K ^ 2 * c * d) ^ 2 + 1, fun B hB => ⟨(|C₀| + 1)⁻¹, by positivity, fun η hη =>
    ⟨1, 1, one_pos, ?_⟩⟩⟩
  filter_upwards [h1, self_mem_nhdsWithin,
    eventually_le_of_continuous (g := fun μ => 400000 * K ^ 4 * μ) (ε := 1) (by fun_prop) (by simp),
    eventually_le_of_continuous (g := fun μ => K * μ) (ε := η / 2) (by fun_prop)
      (by simpa using hη.1),
    eventually_le_of_continuous (g := fun μ => 2 * B * μ ^ 2) (ε := 1) (by fun_prop) (by simp),
    eventually_le_of_continuous (g := fun μ => 32 * B * μ ^ 2 * d ^ 2 * (2 * π / w) ^ 2) (ε := 1)
      (by fun_prop) (by simp)] with μ h2 hμ hμK hμη hμB hμR D f hf hD
  intro h E p s t z ht hz hp
  have hμ0 : 0 < μ := hμ
  have hθc (k : ℕ) (hk : k ≤ 4) (s : ℝ) : |iteratedDeriv k (fun s => (f (s, 0)).re) s| ≤ c :=
    (hf.abs_iteratedDeriv_le hκ hℓ k s).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
  have h3 := h2 D hD _ (hf.contDiff_re hℓ) hθc
  have hD1 := hD.le
  obtain ⟨-, -, g1, g2, b, -, g3, g4, -⟩ := h3 s t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hS1 : H.stretch ((D - t) / μ) = 1 := by
    refine H.stretch_eq_one _ ?_
    rw [div_le_iff₀ hμ0]
    linarith [ht.1]
  have hb : 0 ≤ b ^ 2 * (H.stretch ((D - t) / μ) + |deriv H.stretch ((D - t) / μ)|) := by
    have := H.stretch_pos ((D - t) / μ)
    positivity
  exact exists_isPositiveForm_neck H hf hℓ (by rcases hσ with rfl | rfl <;> norm_num) hμ0 hw
    (hd₀.trans hd) hD1 ht (fun s t ht => (h3 s t ht).1) g1
    (g2.mono (by rw [hS1]; exact le_of_eq (by ring))) g3 (by linarith)
    (by simpa only [iteratedDeriv_one] using hθc 1 (by norm_num) s) hK1 (by linarith) hη hμK hμη hμB
    hμR hz hp

end SeibergWitten.HeegaardPlug
