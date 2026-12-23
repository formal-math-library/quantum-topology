/-
The trigonometric identities behind the derivative of the maximum of the 6j exponent.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Identities at the critical point of the exponent of a quantum 6j-symbol

Let `a, b, z, f, g, w` be half the six angles of a tetrahedron, named around an edge `a`: the
triads are `(a, b, z)`, `(a, f, g)`, `(b, f, w)`, `(z, g, w)`.  The exponent is critical at the
zero of `VolumeConjecture.critFun`.  Its derivative there is the square root of the Gram
determinant, and the ratio deciding the derivative of the exponent in the angle `2a` is an
exponential of the length of that edge.

## Main results

* `VolumeConjecture.edge_identity`, `VolumeConjecture.discriminant_identity`.
* `VolumeConjecture.critFun_eq`: `critFun` is a trigonometric polynomial of degree one in `2 y`.
-/

noncomputable section

open Real

namespace VolumeConjecture

/-- The difference of the products of cosines and of sines whose zero is the critical point. -/
def critFun (a b z f g w y : ℝ) : ℝ :=
  cos (y + (a + b + z)) * cos (y + (a + f + g)) * cos (y + (b + f + w)) * cos (y + (z + g + w)) -
    sin (y + (a + w + b + g)) * sin (y + (a + w + f + z)) * sin (y + (b + g + f + z)) * sin y

/-- The derivative of `critFun` in `y`. -/
def critFunDeriv (a b z f g w y : ℝ) : ℝ :=
  let p₁ := y + (a + b + z); let p₂ := y + (a + f + g)
  let p₃ := y + (b + f + w); let p₄ := y + (z + g + w)
  let s₁ := y + (a + w + b + g); let s₂ := y + (a + w + f + z); let s₃ := y + (b + g + f + z);
  -(sin p₁ * cos p₂ * cos p₃ * cos p₄ + cos p₁ * sin p₂ * cos p₃ * cos p₄ +
      cos p₁ * cos p₂ * sin p₃ * cos p₄ + cos p₁ * cos p₂ * cos p₃ * sin p₄) -
    (cos s₁ * sin s₂ * sin s₃ * sin y + sin s₁ * cos s₂ * sin s₃ * sin y +
      sin s₁ * sin s₂ * cos s₃ * sin y + sin s₁ * sin s₂ * sin s₃ * cos y)

/-- The constant coefficient of `critFun` as a trigonometric polynomial in `2 y`. -/
def critFunMean (a b z f g w : ℝ) : ℝ :=
  (cos (2 * a - 2 * w) / 2 + cos (b + z - f - g) * cos (b + f - z - g) -
    cos (b + g - f - z) * cos (b + g + f + z) - cos (2 * a + 2 * w) / 2) / 4

/-- The derivative of the critical function. -/
theorem hasDerivAt_critFun (a b z f g w y : ℝ) :
    HasDerivAt (critFun a b z f g w) (critFunDeriv a b z f g w y) y := by
  have hc : ∀ c, HasDerivAt (fun t => cos (t + c)) (-sin (y + c)) y := fun c => by
    simpa using ((hasDerivAt_id y).add_const c).cos
  have hs : ∀ c, HasDerivAt (fun t => sin (t + c)) (cos (y + c)) y := fun c => by
    simpa using ((hasDerivAt_id y).add_const c).sin
  exact (((((hc (a + b + z)).mul (hc (a + f + g))).mul (hc (b + f + w))).mul
    (hc (z + g + w))).sub ((((hs (a + w + b + g)).mul (hs (a + w + f + z))).mul
      (hs (b + g + f + z))).mul (Real.hasDerivAt_sin y))).congr_deriv (by
        simp only [critFunDeriv, Pi.mul_apply]; ring)

private abbrev expI (x : ℂ) : ℂ := Complex.exp (x * Complex.I)

/-- The exponential of a sum. -/
private theorem expI_add (x y : ℂ) : expI (x + y) = expI x * expI y := by
  rw [expI, add_mul, Complex.exp_add]

/-- The exponential of a difference. -/
private theorem expI_sub (x y : ℂ) : expI (x - y) = expI x / expI y := by
  rw [expI, sub_mul, Complex.exp_sub]

/-- The cosine in exponentials. -/
private theorem cos_eq_expI (x : ℂ) : Complex.cos x = (expI x + (expI x)⁻¹) / 2 := by
  rw [expI, Complex.cos, ← Complex.exp_neg, neg_mul]

/-- The sine in exponentials. -/
private theorem sin_eq_expI (x : ℂ) :
    Complex.sin x = (expI x - (expI x)⁻¹) * (-Complex.I / 2) := by
  rw [expI, Complex.sin, ← Complex.exp_neg, neg_mul]
  ring

/-- The sixth power of `i` is minus one. -/
private theorem I_pow_six : Complex.I ^ 6 = -1 := by
  rw [show Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 by ring, Complex.I_sq]
  norm_num

/-- The eighth power of `i` is one. -/
private theorem I_pow_eight : Complex.I ^ 8 = 1 := by
  rw [show Complex.I ^ 8 = (Complex.I ^ 2) ^ 4 by ring, Complex.I_sq]
  norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- The harmonics of degree four cancel in `critFun`. -/
theorem critFun_eq (a b z f g w y : ℝ) :
    critFun a b z f g w y =
      (critFun a b z f g w 0 - critFunMean a b z f g w) * cos (2 * y) +
        critFunDeriv a b z f g w 0 / 2 * sin (2 * y) + critFunMean a b z f g w := by
  apply Complex.ofReal_injective
  simp only [critFun, critFunDeriv, critFunMean, zero_add, Real.sin_zero, Real.cos_zero]
  push_cast
  simp only [two_mul (a : ℂ), two_mul (w : ℂ), two_mul (y : ℂ)]
  simp only [cos_eq_expI]
  simp only [sin_eq_expI]
  simp only [expI_add, expI_sub]
  have hne : ∀ x, expI x ≠ 0 := fun x => Complex.exp_ne_zero _
  have ha := hne a; have hb := hne b; have hz := hne z; have hf := hne f
  have hg := hne g; have hw := hne w; have hy := hne y
  generalize expI a = A', expI b = B', expI z = Z', expI f = F', expI g = G', expI w = W',
    expI y = Y' at *
  field_simp
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- The Gram determinant in terms of `critFun` and its derivative at any point. -/
theorem discriminant_identity (a b z f g w y : ℝ) :
    let A := cos (2 * a); let B := cos (2 * b); let Z := cos (2 * z)
    let F := cos (2 * f); let G := cos (2 * g); let W := cos (2 * w);
    -(1 - A ^ 2 - B ^ 2 - Z ^ 2 - F ^ 2 - G ^ 2 - W ^ 2 + A ^ 2 * W ^ 2 + B ^ 2 * G ^ 2 +
        Z ^ 2 * F ^ 2 - 2 * (A * B * Z + A * F * G + B * F * W + Z * G * W) -
          2 * (A * B * W * G + A * Z * W * F + B * Z * G * F)) =
      4 * critFunDeriv a b z f g w y ^ 2 +
        16 * critFun a b z f g w y * (critFun a b z f g w y - 2 * critFunMean a b z f g w) := by
  intro A B Z F G W
  apply Complex.ofReal_injective
  simp only [A, B, Z, F, G, W, critFun, critFunDeriv, critFunMean]
  push_cast
  simp only [two_mul (a : ℂ), two_mul (b : ℂ), two_mul (z : ℂ), two_mul (f : ℂ), two_mul (g : ℂ),
    two_mul (w : ℂ)]
  simp only [cos_eq_expI]
  simp only [sin_eq_expI]
  simp only [expI_add, expI_sub]
  have hne : ∀ x, expI x ≠ 0 := fun x => Complex.exp_ne_zero _
  have ha := hne a; have hb := hne b; have hz := hne z; have hf := hne f
  have hg := hne g; have hw := hne w; have hy := hne y
  generalize expI a = A', expI b = B', expI z = Z', expI f = F', expI g = G', expI w = W',
    expI y = Y' at *
  field_simp
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, I_pow_six, I_pow_eight]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- The identity of an edge, at any point `y`. -/
theorem edge_identity (a b z f g w y : ℝ) :
    4 * (cos (a + b + z) * cos (b + z - a)) * (cos (a + f + g) * cos (f + g - a)) *
        (sin (y + (a + w + b + g)) * sin (y + (a + w + f + z))) -
      ((cos (2 * a) * cos (2 * b) + cos (2 * z)) * (cos (2 * a) * cos (2 * f) + cos (2 * g)) +
          sin (2 * a) ^ 2 * (cos (2 * b) * cos (2 * f) + cos (2 * w)) -
            2 * sin (2 * a) * critFunDeriv a b z f g w y) *
        (cos (y + (a + b + z)) * cos (y + (a + f + g))) =
    -2 * (sin (2 * a) * sin (2 * y + (a + b + z) + (a + f + g)) +
        cos (2 * a) * cos (b + z - f - g) + cos (b + z + f + g)) * critFun a b z f g w y := by
  apply Complex.ofReal_injective
  simp only [critFun, critFunDeriv]
  push_cast
  simp only [two_mul (a : ℂ), two_mul (b : ℂ), two_mul (z : ℂ), two_mul (f : ℂ), two_mul (g : ℂ),
    two_mul (w : ℂ), two_mul (y : ℂ)]
  simp only [cos_eq_expI]
  simp only [sin_eq_expI]
  simp only [expI_add, expI_sub]
  have hne : ∀ x, expI x ≠ 0 := fun x => Complex.exp_ne_zero _
  have ha := hne a; have hb := hne b; have hz := hne z; have hf := hne f
  have hg := hne g; have hw := hne w; have hy := hne y
  generalize expI a = A', expI b = B', expI z = Z', expI f = F', expI g = G', expI w = W',
    expI y = Y' at *
  field_simp
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, I_pow_six]
  ring

end VolumeConjecture
