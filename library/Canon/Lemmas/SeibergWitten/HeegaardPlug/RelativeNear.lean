/-
The derivatives of one-forms near a moving curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# One-forms near a moving curve

The derivative of a one-form that vanishes on the surface of a moving curve, on complex lines near
this surface. It is a quadratic form, which is positive if the one-form grows fast.

## Main results

* `SeibergWitten.HeegaardPlug.mul_sq_fieldTurn_le`: the quadratic form is positive.
* `SeibergWitten.HeegaardPlug.Guide.timeFormDeriv_relativeForm`: the derivative of the one-form.
-/

open Complex Filter Topology
open scoped ComplexConjugate Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- In suitable coordinates the quarter turn is the multiplication by `I`. -/
private theorem exists_coordinate {ν : ℂ} (hν : 0 < ν.im) : ∃ φ : ℂ → ℂ, ∀ a b,
    (conj a * b).im = (conj (φ a) * φ b).im ∧
      (conj a * quarterTurn ν b).im = (conj (φ a) * φ b).re := by
  have h1 : √ν.im ≠ 0 := (Real.sqrt_pos.2 hν).ne'
  have h2 : √ν.im ^ 2 = ν.im := Real.sq_sqrt hν.le
  refine ⟨fun a => ⟨(ν.im * a.re - ν.re * a.im) / √ν.im, a.im / √ν.im⟩, fun a b => ⟨?_, ?_⟩⟩
  · simp only [mul_im, conj_re, conj_im]
    field_simp
    rw [h2]
    ring
  · have h3 : ν.im ≠ 0 := hν.ne'
    simp only [quarterTurn, mul_im, mul_re, conj_re, conj_im, sub_re, sub_im, add_re, add_im,
      ofReal_re, ofReal_im, one_re, one_im, ← ofReal_div]
    field_simp
    rw [h2]
    ring

/-- The length of a vector, and its square. -/
private theorem sqrt_turnSq {ν : ℂ} {φ : ℂ → ℂ}
    (hφ : ∀ a b, (conj a * quarterTurn ν b).im = (conj (φ a) * φ b).re) (a : ℂ) :
    √(turnSq ν (a, 0)) = ‖φ a‖ ∧ (conj a * quarterTurn ν a).im = ‖φ a‖ ^ 2 := by
  have h1 : (conj a * quarterTurn ν a).im = ‖φ a‖ ^ 2 := by
    rw [hφ, conj_mul', ← ofReal_pow, ofReal_re]
  refine ⟨?_, h1⟩
  rw [turnSq, h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- **The inequality of Cauchy and Schwarz** for the length that belongs to the quarter turn. -/
theorem abs_im_conj_mul_le {ν : ℂ} (hν : 0 < ν.im) (a b : ℂ) :
    |(conj a * b).im| ≤ √(turnSq ν (a, 0)) * √(turnSq ν (b, 0)) ∧
      |(conj a * quarterTurn ν b).im| ≤ √(turnSq ν (a, 0)) * √(turnSq ν (b, 0)) := by
  obtain ⟨φ, hφ⟩ := exists_coordinate hν
  have h1 (a : ℂ) := (sqrt_turnSq (fun a b => (hφ a b).2) a).1
  rw [h1, h1, (hφ a b).1, (hφ a b).2, ← norm_conj (φ a), ← norm_mul]
  exact ⟨abs_im_le_norm _, abs_re_le_norm _⟩

/-- A quadratic form in two variables is positive, up to small terms. -/
private theorem quadratic_le {σ l k L E X m q y A T W b c w₁ w₂ w₃ r V : ℝ} (hσ : σ ^ 2 = 1)
    (hl : |l - 1| ≤ 1 / 16) (hV : |V - 1| ≤ 1 / 16) (hT : |T - 1| ≤ 1 / 8) (hX : 0 ≤ X) (hm : 0 ≤ m)
    (hq : 0 ≤ q) (hE : 0 ≤ E) (hqk : q ^ 2 = k) (hqE : L + 2 * E ≤ q)
    (hqm : q * m ≤ 1 / 16) (hb : m * (b + c) ≤ 1 / 16) (hA : |A| ≤ m * X) (hW : |W| ≤ m * X)
    (h1 : |w₁| ≤ X * c) (h2 : |w₂| ≤ X * b) (h3 : |w₃| ≤ X * E) (hr : |r| ≤ L * X) :
    (k * (σ * (A + y * T)) ^ 2 + X ^ 2) / 16 ≤
      l * (V * X ^ 2 - W * w₁ - σ * A * w₂ + y * w₃) +
        σ * (σ * (A + y * T)) * (k * y + r) := by
  have hσ' : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg σ) zero_le_one, sq_abs, hσ, one_pow]
  have hy := abs_nonneg y
  rw [abs_le] at hl hV hT
  have hT' : |T| ≤ 9 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have hlm : m * L ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_left (by linarith) hm).trans ((mul_comm m q).trans_le hqm)
  have k1 : |W * w₁| ≤ m * X * (X * c) := by rw [abs_mul]; gcongr
  have k2 : |σ * A * w₂| ≤ m * X * (X * b) := by rw [abs_mul, abs_mul, hσ', one_mul]; gcongr
  have k3 : |y * w₃| ≤ |y| * (X * E) := by rw [abs_mul]; gcongr
  have k4 : |A * r| ≤ m * X * (L * X) := by rw [abs_mul]; gcongr
  have k5 : |y * A| ≤ |y| * (m * X) := by rw [abs_mul]; gcongr
  have k6 : |y * T * r| ≤ |y| * (9 / 8) * (L * X) := by rw [abs_mul, abs_mul]; gcongr
  have k7 : |q * (A + y * T)| ≤ q * (m * X + |y| * (9 / 8)) := by
    rw [abs_mul, abs_of_nonneg hq]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add hA (by rw [abs_mul]; gcongr))
  rw [abs_le] at k1 k2 k3 k4 k5 k6
  have hX2 := sq_nonneg X
  have hqy : 0 ≤ q * |y| := mul_nonneg hq hy
  have f1 : l * (W * w₁ + σ * A * w₂) ≤ 17 / 16 * (X ^ 2 / 16) := by
    refine (mul_le_mul_of_nonneg_left ?_ (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    linarith only [k1.2, k2.2, mul_le_mul_of_nonneg_left hb hX2]
  have f2 : 225 / 256 * X ^ 2 ≤ l * V * X ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hX2
    linarith [mul_le_mul (by linarith : 15 / 16 ≤ l) (by linarith : 15 / 16 ≤ V) (by norm_num)
      (by linarith : 0 ≤ l)]
  have f3 : -(17 / 16 * (|y| * (X * E))) ≤ l * (y * w₃) := by
    have h := mul_le_mul_of_nonneg_left k3.1 (by linarith : 0 ≤ l)
    have h' := mul_le_mul_of_nonneg_right (by linarith : l ≤ 17 / 16)
      (by positivity : 0 ≤ |y| * (X * E))
    linarith only [h, h']
  have f4 : -(q * |y| * X / 16) ≤ k * (y * A) := by
    rw [← hqk]
    linarith only [mul_le_mul_of_nonneg_left k5.1 (sq_nonneg q),
      mul_le_mul_of_nonneg_left hqm (mul_nonneg hqy hX)]
  have f5 : -(X ^ 2 / 16) ≤ A * r := by
    linarith only [k4.1, mul_le_mul_of_nonneg_left hlm hX2]
  have f6 : 7 / 8 * (q * |y|) ^ 2 ≤ T * (k * y ^ 2) := by
    rw [mul_pow, sq_abs, hqk]
    exact mul_le_mul_of_nonneg_right (by linarith) (hqk ▸ by positivity)
  have f7 : (q * (A + y * T)) ^ 2 ≤ (X / 16 + 9 / 8 * (q * |y|)) ^ 2 := by
    have h : q * (m * X + |y| * (9 / 8)) ≤ X / 16 + 9 / 8 * (q * |y|) := by
      linarith only [mul_le_mul_of_nonneg_right hqm hX]
    exact sq_le_sq' (abs_le.1 (k7.trans h)).1 (abs_le.1 (k7.trans h)).2
  have f8 : 17 / 16 * (|y| * (X * E)) + |y| * (9 / 8) * (L * X) ≤ 9 / 8 * (q * |y| * X) := by
    linarith only [mul_le_mul_of_nonneg_left hqE (mul_nonneg hy hX),
      (by positivity : 0 ≤ |y| * (X * E))]
  have f9 : k * (σ * (A + y * T)) ^ 2 = (q * (A + y * T)) ^ 2 := by
    rw [← hqk]
    linear_combination q ^ 2 * (A + y * T) ^ 2 * hσ
  have f10 : σ * (σ * (A + y * T)) * (k * y + r) =
      k * (y * A) + A * r + T * (k * y ^ 2) + y * T * r := by
    linear_combination (A + y * T) * (k * y + r) * hσ
  rw [f9, f10]
  generalize q * |y| = Y at *
  linarith only [f1, f2, f3, f4, f5, f6, f7, f8, k6.1, sq_nonneg (X - Y), sq_nonneg Y, hX2]

/-- **A quadratic form is positive.** -/
theorem mul_sq_fieldTurn_le {σ l k L E : ℝ} {ν b c : ℂ} {V : ℂ × ℝ} {a : ℂ →L[ℝ] ℝ} (hσ : σ ^ 2 = 1)
    (hν : 0 < ν.im) (hl : |l - 1| ≤ 1 / 16) (hV : |V.2 - 1| ≤ 1 / 16)
    (h1 : √(turnSq ν (V.1, 0)) * (1 + √(turnSq ν (b, 0)) + √(turnSq ν (c, 0))) ≤ 1 / 16)
    (hk : k * turnSq ν (V.1, 0) ≤ 1 / 256) (ha : ∀ z, |a z| ≤ L * √(turnSq ν (z, 0)))
    (hE : √(turnSq ν (V.2 * quarterTurn ν c - quarterTurn ν V.1 - (conj V.1 * c).im * c -
      σ * ((conj V.1 * quarterTurn ν c).im + V.2) * b, 0)) ≤ E)
    (hLE : (L + 2 * E) ^ 2 ≤ k) (v : ℂ × ℝ) : let w := fieldTurn σ ν V v
    (k * w.1 ^ 2 + turnSq ν (v.1 - v.2 * c, 0)) / 16 ≤
      l * (conj (v.1 - v.2 * c) * (w.2.1 - w.2.2 * c - w.1 * b)).im +
        σ * w.1 * (k * v.2 + a (v.1 - v.2 * c)) := by
  intro w
  obtain ⟨β, hβ⟩ : ∃ β, β = v.1 - v.2 * c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = V.2 * quarterTurn ν c - quarterTurn ν V.1 - (conj V.1 * c).im * c -
    σ * ((conj V.1 * quarterTurn ν c).im + V.2) * b := ⟨_, rfl⟩
  rw [← he] at hE
  have hv : v.1 = β + v.2 * c := by rw [hβ]; ring
  have h2 : w.1 = σ * ((conj V.1 * quarterTurn ν β).im +
      v.2 * (V.2 + (conj V.1 * quarterTurn ν c).im)) := by
    simp only [w, fieldTurn, hv]
    congr 1
    simp [quarterTurn]
    ring
  have h3 : (conj β * (w.2.1 - w.2.2 * c - w.1 * b)).im =
      V.2 * (conj β * quarterTurn ν β).im - (conj V.1 * β).im * (conj β * c).im -
        σ * (conj V.1 * quarterTurn ν β).im * (conj β * b).im + v.2 * (conj β * e).im := by
    simp only [w, fieldTurn, hv, he]
    simp [quarterTurn]
    ring
  have h4 : (conj β * quarterTurn ν β).im = √(turnSq ν (β, 0)) ^ 2 := by
    obtain ⟨φ, hφ⟩ := exists_coordinate hν
    have h := sqrt_turnSq (fun a b => (hφ a b).2) β
    rw [h.1, h.2]
  have hk0 : 0 ≤ k := (sq_nonneg _).trans hLE
  have h5 := abs_im_conj_mul_le hν V.1 β
  have h6 := (abs_im_conj_mul_le hν V.1 c).2
  have h7 (a : ℂ) := (abs_im_conj_mul_le hν β a).1
  have h8 (a : ℂ) : 0 ≤ √(turnSq ν (a, 0)) := Real.sqrt_nonneg _
  have h9 := mul_nonneg (h8 V.1) (h8 b)
  have h10 : √(turnSq ν (V.1, 0)) * √(turnSq ν (c, 0)) ≤ 1 / 16 := by
    linarith only [h1, h9, h8 V.1]
  have h11 : turnSq ν (β, 0) = (conj β * quarterTurn ν β).im := by simp [turnSq]
  rw [← hβ, h3, h2, h11, h4]
  refine quadratic_le hσ hl hV ?_ (h8 β) (h8 V.1) (Real.sqrt_nonneg k) ((h8 e).trans hE)
    (Real.sq_sqrt hk0) (Real.le_sqrt_of_sq_le hLE) ?_ ?_ h5.2 h5.1 (h7 c) (h7 b)
    ((h7 e).trans (mul_le_mul_of_nonneg_left hE (h8 β))) (ha β)
  · rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [← Real.sqrt_mul hk0]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  · linarith only [h1, h8 V.1]

/-- The derivative of the one-form near the curve. -/
theorem Guide.timeFormDeriv_relativeForm (E : Guide) {r p q : ℝ → ℝ} {x : ℝ × ℂ × ℝ}
    (hξ : ContDiffAt ℝ 2 E.curve (x.1, x.2.2))
    (hv : DifferentiableAt ℝ E.vector (x.1, x.2.2)) (hv0 : (E.vector (x.1, x.2.2)).2 ≠ 0)
    (hp : DifferentiableAt ℝ p x.2.2) (hq : DifferentiableAt ℝ q x.2.2)
    (hr : ContinuousAt r x.2.2) (hx : |x.2.1.im| < r x.2.2) (v : ℂ × ℝ) (w : ℝ × ℂ × ℝ) :
    let y : ℝ × ℝ := (x.1, x.2.2)
    let l := (E.vector y).2
    let u := x.2.1 - E.curve y
    let D (a : ℝ × ℝ) : ℂ := fderiv ℝ E.curve y a -
      (u.im * (fderiv ℝ E.vector y a).2 / l : ℝ) * I
    let β := v.1 - v.2 * D (0, 1)
    timeForm (E.relativeForm r p q) x (0, v) = -(l * u.im) * β.re ∧
    timeFormDeriv (E.relativeForm r p q) x (0, v) w =
      l * (conj β * (w.2.1 - w.2.2 * D (0, 1) - w.1 * D (1, 0))).im + E.sign * w.1 *
        ((deriv p x.2.2 * (l * u.im) ^ 2 - deriv q x.2.2 *
            (1 - Real.cos (2 * π * u.re / E.period))) * v.2 +
          (2 * p x.2.2 * l ^ 2 * u.im * β.im - q x.2.2 * (2 * π / E.period) *
            Real.sin (2 * π * u.re / E.period) * β.re)) := by
  intro y l u D β
  let Ψ (x : ℝ × ℂ × ℝ) : ℝ := (E.vector (x.1, x.2.2)).2 * (x.2.1 - E.curve (x.1, x.2.2)).im
  have h1 : ∀ᶠ x' in 𝓝 x, E.relativeForm r p q x' = ((x'.2.1.im - Ψ x',
      Ψ x' * (fderiv ℝ E.curve (x'.1, x'.2.2) (0, 1)).re),
      Ψ x' * (fderiv ℝ E.curve (x'.1, x'.2.2) (1, 0)).re + E.sign * (p x'.2.2 * Ψ x' ^ 2 -
        q x'.2.2 * (1 - Real.cos (2 * π * (x'.2.1 - E.curve (x'.1, x'.2.2)).re / E.period)))) := by
    have h2 : ContinuousAt (fun x' : ℝ × ℂ × ℝ => |x'.2.1.im|) x := by fun_prop
    have h3 : ContinuousAt (fun x' : ℝ × ℂ × ℝ => r x'.2.2) x :=
      hr.comp (f := fun x' : ℝ × ℂ × ℝ => x'.2.2) (by fun_prop)
    filter_upwards [h2.eventually_lt h3 hx] with x' hx'
    have h4 : Real.smoothTransition (2 - (x'.2.1.im / r x'.2.2) ^ 2) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h5 : |x'.2.1.im / r x'.2.2| ≤ 1 := by
        rw [abs_div, abs_of_pos ((abs_nonneg _).trans_lt hx')]
        exact (div_lt_one ((abs_nonneg _).trans_lt hx')).2 hx' |>.le
      linarith [(sq_le_one_iff_abs_le_one _).2 h5]
    simp only [relativeForm, h4, one_mul, Ψ, sub_sub_cancel, mul_one]
  let P : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))
  have hP : HasFDerivAt (fun x : ℝ × ℂ × ℝ => (x.1, x.2.2)) P x := P.hasFDerivAt
  have h0 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)) x := hasFDerivAt_snd
  have hz := (hasFDerivAt_fst (𝕜 := ℝ)).comp x h0
  have ht := (hasFDerivAt_snd (𝕜 := ℝ)).comp x h0
  have hu := hz.sub ((hξ.differentiableAt (by norm_num)).hasFDerivAt.comp x hP)
  have hl := (hasFDerivAt_snd (𝕜 := ℝ)).comp x (hv.hasFDerivAt.comp x hP)
  have hΨ := hl.mul (imCLM.hasFDerivAt.comp x hu)
  have hξ' := (hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD (a : ℝ × ℝ) := reCLM.hasFDerivAt.comp x
    ((ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp x (hξ'.hasFDerivAt.comp x hP))
  have hp' := hp.hasDerivAt.comp_hasFDerivAt x ht
  have hq' := hq.hasDerivAt.comp_hasFDerivAt x ht
  have hcos := (((reCLM.hasFDerivAt.comp x hu).const_mul (2 * π)).mul_const E.period⁻¹).cos
  have h2 := ((((imCLM.hasFDerivAt.comp x hz).sub hΨ).prodMk (hΨ.mul (hD (0, 1)))).prodMk
    ((hΨ.mul (hD (1, 0))).add (((hp'.mul (hΨ.pow 2)).sub
      (hq'.mul (hcos.const_sub 1))).const_mul E.sign))).congr_of_eventuallyEq h1
  have hL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F) (a b : ℝ) :
      L (a, b) = a • L (1, 0) + b • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hS := (hξ.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  refine ⟨?_, ?_⟩
  · rw [timeForm, h1.self_of_nhds]
    simp [Ψ, β, D, l, u, y]
    ring
  · obtain ⟨k, hk⟩ : ∃ k : ℝ × ℝ → ℝ, ∀ a, (fderiv ℝ E.vector (x.1, x.2.2) a).2 =
        (E.vector (x.1, x.2.2)).2 * k a :=
      ⟨fun a => (fderiv ℝ E.vector y a).2 / l, fun a => (mul_div_cancel₀ _ hv0).symm⟩
    have hk' (a : ℝ × ℝ) : D a = fderiv ℝ E.curve (x.1, x.2.2) a - (u.im * k a : ℝ) * I := by
      simp only [D, l, y, hk, mul_left_comm u.im, mul_div_cancel_left₀ _ hv0]
    simp only [timeFormDeriv, h2.fderiv, β, hk']
    simp [P, hL _ w.1 w.2.2, hL _ 0 v.2, hk, l, u, y, hS, div_eq_mul_inv]
    ring

end SeibergWitten.HeegaardPlug
