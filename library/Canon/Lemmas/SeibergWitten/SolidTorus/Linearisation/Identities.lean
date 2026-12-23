/-
Second order identities for the kernel of the linearised operator on the twisted solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Linearisation.Equations

/-!
# The decoupled second order equations

At a point let `dp`, `dP` be the derivatives of the two coordinates of the spinor `p + P i` of the
monopole, `A` those of its gauge field and `d`, `db`, `df` those of an element `(φ, b, f)` of the
kernel; `S`, `B`, `T` are second derivatives, `G` are derivatives of `g₁`, `g₂`.  Differentiating
the kernel equations once gives `Δ f = (|α|² / 4) f`, for `f = 0` the same for `b 0`, and for both
zero a Weitzenböck formula for the part `β` of `φ`.

## Main results

* `SeibergWitten.SolidTorus.LinearisedEquations.function_laplacian`,
  `SeibergWitten.SolidTorus.LinearisedEquations.core_laplacian`,
  `SeibergWitten.SolidTorus.LinearisedEquations.beta_laplacian`: the three identities.
-/

open scoped Quaternion
open Quaternion

noncomputable section

namespace SeibergWitten.SolidTorus.LinearisedEquations

variable {r K s g₁ g₂ p P : ℝ} {a dp dP : Fin 3 → ℝ} {A : Fin 3 → Fin 3 → ℝ} {φ : ℍ[ℝ]}
  {b : Fin 3 → ℝ} {f : ℝ} {d : Fin 3 → ℍ[ℝ]} {db : Fin 3 → Fin 3 → ℝ} {df : Fin 3 → ℝ}
  {S : Fin 3 → Fin 3 → ℍ[ℝ]} {B : Fin 3 → Fin 3 → Fin 3 → ℝ} {T : Fin 3 → Fin 3 → ℝ}
  {G : Fin 3 → Fin 3 → ℝ}

/-- **The equation of the function.**  `G l 1`, `G l 2` are the derivatives of `g₁`, `g₂`. -/
theorem function_laplacian (h : LinearisedEquations s g₁ g₂ p P a φ b f d db df)
    (hp₀ : dp 0 + (a 0 - s) / 2 * P = 0) (hP₀ : dP 0 - (a 0 - s) / 2 * p = 0)
    (hp₁ : dp 1 + (a 1 - g₂) / 2 * P + dP 2 - (a 2 + g₁) / 2 * p = 0)
    (hP₁ : dP 1 - (a 1 - g₂) / 2 * p - dp 2 - (a 2 + g₁) / 2 * P = 0)
    (hB01 : ∀ i, B 0 1 i = B 1 0 i + s * db 2 i) (hB20 : ∀ i, B 2 0 i = B 0 2 i + s * db 1 i)
    (hB12 : ∀ i, B 1 2 i = B 2 1 i + g₁ * db 2 i - g₂ * db 1 i)
    (hG₁ : G 0 1 = s * g₂) (hG₂ : G 0 2 = -(s * g₁))
    (t₀ : (dp 0 * φ.re + p * (d 0).re + dP 0 * φ.imI + P * (d 0).imI) / 2 -
      (B 0 1 2 - B 0 2 1 + G 0 2 * b 1 + g₂ * db 0 1 - G 0 1 * b 2 - g₁ * db 0 2) + 2 * T 0 0 = 0)
    (t₁ : (dp 1 * φ.imK + p * (d 1).imK + dP 1 * φ.imJ + P * (d 1).imJ) / 2 -
      (B 1 2 0 - B 1 0 2 - s * db 1 1) + 2 * T 1 1 = 0)
    (t₂ : (dP 2 * φ.imK + P * (d 2).imK - dp 2 * φ.imJ - p * (d 2).imJ) / 2 -
      (B 2 0 1 - B 2 1 0 - s * db 2 2) + 2 * T 2 2 = 0) :
    f * (T 0 0 + T 1 1 + T 2 2 - g₁ * df 1 - g₂ * df 2) = (p ^ 2 + P ^ 2) / 4 * f ^ 2 := by
  have e₀ := h.spinor₀
  have e₁ := h.spinor₁
  simp [diracSum] at e₀ e₁
  linear_combination (norm := (simp only [hB01, hB20, hB12, hG₁, hG₂]; ring))
    f / 2 * (t₀ + t₁ + t₂ - g₁ * h.form₁ - g₂ * h.form₂) - f * φ.re / 4 * hp₀ -
      f * φ.imI / 4 * hP₀ - f * φ.imK / 4 * hp₁ - f * φ.imJ / 4 * hP₁ - f * p / 4 * e₁ +
      f * P / 4 * e₀

/-- **The equation of the component along the core**, where the function vanishes. -/
theorem core_laplacian (h : LinearisedEquations s g₁ g₂ p P a φ b 0 d db 0)
    (hp₀ : dp 0 + (a 0 - s) / 2 * P = 0) (hP₀ : dP 0 - (a 0 - s) / 2 * p = 0)
    (hp₁ : dp 1 + (a 1 - g₂) / 2 * P + dP 2 - (a 2 + g₁) / 2 * p = 0)
    (hP₁ : dP 1 - (a 1 - g₂) / 2 * p - dp 2 - (a 2 + g₁) / 2 * P = 0)
    (hB01 : ∀ i, B 0 1 i = B 1 0 i + s * db 2 i) (hB20 : ∀ i, B 2 0 i = B 0 2 i + s * db 1 i)
    (hG₁ : G 0 1 = s * g₂) (hG₂ : G 0 2 = -(s * g₁))
    (t : -2 * (B 0 0 0 + B 0 1 1 + B 0 2 2 - G 0 1 * b 1 - g₁ * db 0 1 - G 0 2 * b 2 -
      g₂ * db 0 2) - (dP 0 * φ.re + P * (d 0).re - dp 0 * φ.imI - p * (d 0).imI) = 0)
    (t₁ : (dP 1 * φ.imK + P * (d 1).imK - dp 1 * φ.imJ - p * (d 1).imJ) / 2 -
      (B 1 0 1 - B 1 1 0 - s * db 1 2) = 0)
    (t₂ : (dp 2 * φ.imK + p * (d 2).imK + dP 2 * φ.imJ + P * (d 2).imJ) / 2 -
      (B 2 2 0 - B 2 0 2 - s * db 2 1) = 0) :
    b 0 * (B 0 0 0 + B 1 1 0 + B 2 2 0 - g₁ * db 1 0 - g₂ * db 2 0) =
      (p ^ 2 + P ^ 2) / 4 * b 0 ^ 2 := by
  have e₀ := h.spinor₀
  have e₁ := h.spinor₁
  have f₁ := h.form₁
  have f₂ := h.form₂
  simp [diracSum] at e₀ e₁ f₁ f₂
  linear_combination (norm := (simp only [hB01, hB20, hG₁, hG₂]; ring))
    b 0 * (-(1 / 2) * t + t₁ - t₂ - g₁ * f₂ + g₂ * f₁) + b 0 * φ.imI / 2 * hp₀ -
      b 0 * φ.re / 2 * hP₀ + b 0 * φ.imJ / 2 * hp₁ - b 0 * φ.imK / 2 * hP₁ -
      b 0 * P / 2 * e₁ - b 0 * p / 2 * e₀

/-- **The Weitzenböck formula of the part `β`**, where the function and the component along the
core vanish.  `G l k` is the derivative along `e l` of the spin coefficient `c k`; `A` are the
derivatives of the gauge field and `r + K` is the perturbation. -/
theorem beta_laplacian (h : LinearisedEquations s g₁ g₂ p P a φ b 0 d db 0) (hb : b 0 = 0)
    (hdb : ∀ l, db l 0 = 0)
    (hp₀ : dp 0 + (a 0 - s) / 2 * P = 0) (hP₀ : dP 0 - (a 0 - s) / 2 * p = 0)
    (f₀ : A 1 2 - A 2 1 + g₂ * a 1 - g₁ * a 2 = (p ^ 2 + P ^ 2) / 4 - (r + K))
    (f₁ : A 2 0 - A 0 2 - s * a 1 = 0) (f₂ : A 0 1 - A 1 0 - s * a 2 = 0)
    (hS01 : S 0 1 = S 1 0 + s • d 2) (hS20 : S 2 0 = S 0 2 + s • d 1)
    (hS12 : S 1 2 = S 2 1 + g₁ • d 2 - g₂ • d 1)
    (hG0 : ∀ l, G l 0 = 0) (hG01 : G 0 1 = -(s * g₁)) (hG02 : G 0 2 = -(s * g₂))
    (hK : G 2 1 - G 1 2 - (g₁ ^ 2 + g₂ ^ 2) = K)
    (t : ∀ l, let D := diracSum fun k =>
      torusCovDeriv (a k) (![s, g₂, -g₁] k) (d l) (S l k) +
        torusCovDeriv (A l k) (G l k) φ 0
      D.re = 0 ∧ D.imI = 0 ∧
        D.imJ = (db l 2 * p + b 2 * dp l - db l 1 * P - b 1 * dP l) / 2 ∧
        D.imK = -(db l 1 * p + b 1 * dp l + db l 2 * P + b 2 * dP l) / 2) :
    ∑ k, ((d k).imJ ^ 2 + (d k).imK ^ 2 + φ.imJ * (S k k).imJ + φ.imK * (S k k).imK) =
      ∑ k, Cylinder.betaSq (torusCovDeriv (a k) (![s, g₂, -g₁] k) φ (d k)) +
        ((p ^ 2 + P ^ 2) / 8 + r / 2 + K) * Cylinder.betaSq φ +
        g₁ * (φ.imJ * (d 1).imJ + φ.imK * (d 1).imK) +
        g₂ * (φ.imJ * (d 2).imJ + φ.imK * (d 2).imK) := by
  have e₀ := h.spinor₀
  have e₁ := h.spinor₁
  have e₂ := h.spinor₂
  have e₃ := h.spinor₃
  have q₁ := h.form₁
  have q₂ := h.form₂
  have t0 := fun l => (t l).1
  have t1 := fun l => (t l).2.1
  have t2 := fun l => (t l).2.2.1
  have t3 := fun l => (t l).2.2.2
  simp [diracSum, hb, hdb] at e₀ e₁ e₂ e₃ q₁ q₂ t0 t1 t2 t3
  simp only [Cylinder.betaSq, torusCovDeriv_imJ, torusCovDeriv_imK,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (norm := (simp [hS01, hS20, hS12, hG0, hG01, hG02, ← hK]; ring))
    (-φ.imJ) * (-(t3 0 + ((a 0 + s) / 2) * e₂) + (t0 1 + ((a 1 + g₂) / 2) * e₁) +
      (t1 2 - ((a 2 - g₁) / 2) * e₀))
    - φ.imK * ((t2 0 - ((a 0 + s) / 2) * e₃) - (t1 1 - ((a 1 + g₂) / 2) * e₀) +
      (t0 2 + ((a 2 - g₁) / 2) * e₁))
    + (-(b 1 * φ.imJ) - b 2 * φ.imK) / 2 * hp₀ + (b 1 * φ.imK - b 2 * φ.imJ) / 2 * hP₀
    - (φ.imJ ^ 2 + φ.imK ^ 2) / 2 * f₀ + (φ.re * φ.imK + φ.imI * φ.imJ) / 2 * f₁
    + (φ.imI * φ.imK - φ.re * φ.imJ) / 2 * f₂
    - (P * φ.imJ + p * φ.imK) / 2 * q₁ + (p * φ.imJ - P * φ.imK) / 2 * q₂
    + (g₂ * φ.imJ - g₁ * φ.imK) * e₁ + (g₁ * φ.imJ + g₂ * φ.imK) * e₀

end SeibergWitten.SolidTorus.LinearisedEquations

end
