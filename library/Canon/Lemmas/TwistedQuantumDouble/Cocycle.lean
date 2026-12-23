import Canon.GroupCohomology.Cocycle3OnProd
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.Double

/-!
# The scalars of the twisted quantum double of a normalized 3-cocycle

For a normalized 3-cocycle `ω` on a group, the scalars `θ` of the product and `γ` of the
coproduct of the twisted quantum double are trivial at the identity and satisfy the identities
behind associativity, quasi-coassociativity and multiplicativity of the coproduct.
-/

namespace TwistedQuantumDouble

open groupCohomology

variable {k : Type*} {G : Type*} [CommRing k] [Group G] {ω : G × G × G → kˣ}
  (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c))

include hω

/-- A normalized cocycle is `1` at a triple with the identity in the middle. -/
theorem omega_one_mid (g h : G) : ω (g, 1, h) = 1 :=
  hω.2 g h

/-- A normalized cocycle is `1` at a triple that begins with the identity. -/
theorem omega_one_left (g h : G) : ω (1, g, h) = 1 := by
  have e := hω.1 1 1 g h
  simp only [one_mul, omega_one_mid hω] at e
  exact (mul_left_cancel e).symm

/-- A normalized cocycle is `1` at a triple that ends with the identity. -/
theorem omega_one_right (g h : G) : ω (g, h, 1) = 1 := by
  have e := hω.1 g h 1 1
  simp only [mul_one, omega_one_mid hω] at e
  exact (mul_right_cancel e).symm

/-- `θ_g(1, y) = 1`. -/
theorem theta_one_fst (g y : G) : theta ω g 1 y = 1 := by
  simp [theta, omega_one_left hω, omega_one_mid hω]

/-- `θ_1(x, y) = 1`. -/
theorem theta_one_base (x y : G) : theta ω 1 x y = 1 := by
  simp [theta, omega_one_left hω, omega_one_mid hω, omega_one_right hω]

/-- `γ_1(g, h) = 1`. -/
theorem gamma_one_point (g h : G) : gamma ω 1 g h = 1 := by
  simp [gamma, omega_one_left hω, omega_one_mid hω, omega_one_right hω]

/-- `γ_x(1, h) = 1`. -/
theorem gamma_one_fst (x h : G) : gamma ω x 1 h = 1 := by
  simp [gamma, omega_one_left hω, omega_one_mid hω]

/-- `γ_x(g, 1) = 1`. -/
theorem gamma_one_snd (x g : G) : gamma ω x g 1 = 1 := by
  simp [gamma, omega_one_mid hω, omega_one_right hω]

/-- The scalars behind quasi-coassociativity: with `a' = x a x⁻¹`, `b' = x b x⁻¹` and
`c' = x c x⁻¹`,
`γ_x(a' b', c') γ_x(a', b') ω(a, b, c) = γ_x(a', b' c') γ_x(b', c') ω(a', b', c')`. -/
theorem gamma_gamma_omega (x a b c : G) :
    gamma ω x (x * a * x⁻¹ * (x * b * x⁻¹)) (x * c * x⁻¹) *
        gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) * ω (a, b, c) =
      gamma ω x (x * a * x⁻¹) (x * b * x⁻¹ * (x * c * x⁻¹)) *
        gamma ω x (x * b * x⁻¹) (x * c * x⁻¹) *
        ω (x * a * x⁻¹, x * b * x⁻¹, x * c * x⁻¹) := by
  have h1 := hω.1 (x * a * x⁻¹) (x * b * x⁻¹) (x * c * x⁻¹) x
  have h2 := hω.1 (x * a * x⁻¹) (x * b * x⁻¹) x c
  have h3 := hω.1 (x * a * x⁻¹) x b c
  have h4 := hω.1 x a b c
  simp only [show x * a * x⁻¹ * x = x * a by group, show x * b * x⁻¹ * x = x * b by group,
    show x * c * x⁻¹ * x = x * c by group] at h1 h2 h3 h4
  simp only [gamma, show x⁻¹ * (x * a * x⁻¹) * x = a by group,
    show x⁻¹ * (x * b * x⁻¹) * x = b by group, show x⁻¹ * (x * c * x⁻¹) * x = c by group,
    show x⁻¹ * (x * a * x⁻¹ * (x * b * x⁻¹)) * x = a * b by group,
    show x⁻¹ * (x * b * x⁻¹ * (x * c * x⁻¹)) * x = b * c by group]
  apply Additive.ofMul.injective
  replace h1 := congrArg Additive.ofMul h1
  replace h2 := congrArg Additive.ofMul h2
  replace h3 := congrArg Additive.ofMul h3
  replace h4 := congrArg Additive.ofMul h4
  simp only [ofMul_mul, ofMul_inv] at h1 h2 h3 h4 ⊢
  linear_combination (norm := abel) h1 - h2 + h3 - h4

/-- The scalars behind multiplicativity of the coproduct: with `a₁ = y a y⁻¹`,
`a₂ = x a₁ x⁻¹` and the same for `c`,
`γ_x(a₂, c₂) γ_y(a₁, c₁) θ_{a₂}(x, y) θ_{c₂}(x, y) = θ_{a₂ c₂}(x, y) γ_{xy}(a₂, c₂)`. -/
theorem gamma_gamma_theta (x y a c : G) :
    gamma ω x (x * (y * a * y⁻¹) * x⁻¹) (x * (y * c * y⁻¹) * x⁻¹) *
        gamma ω y (y * a * y⁻¹) (y * c * y⁻¹) *
        theta ω (x * (y * a * y⁻¹) * x⁻¹) x y * theta ω (x * (y * c * y⁻¹) * x⁻¹) x y =
      theta ω (x * (y * a * y⁻¹) * x⁻¹ * (x * (y * c * y⁻¹) * x⁻¹)) x y *
        gamma ω (x * y) (x * (y * a * y⁻¹) * x⁻¹) (x * (y * c * y⁻¹) * x⁻¹) := by
  obtain ⟨p, hp⟩ : ∃ p, p = x * (y * a * y⁻¹) * x⁻¹ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x * (y * c * y⁻¹) * x⁻¹ := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', p' = y * a * y⁻¹ := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q', q' = y * c * y⁻¹ := ⟨_, rfl⟩
  have s1 := hω.1 p q x y
  have s2 := hω.1 p x q' y
  have s3 := hω.1 p x y c
  have s4 := hω.1 x p' q' y
  have s5 := hω.1 x p' y c
  have s6 := hω.1 x y a c
  rw [← hp, ← hq, ← hp', ← hq']
  simp only [theta, gamma,
    show x⁻¹ * p * x = p' by rw [hp, hp']; group, show x⁻¹ * q * x = q' by rw [hq, hq']; group,
    show x⁻¹ * (p * q) * x = p' * q' by rw [hp, hq, hp', hq']; group,
    show (x * y)⁻¹ * p * (x * y) = a by rw [hp]; group,
    show (x * y)⁻¹ * q * (x * y) = c by rw [hq]; group,
    show (x * y)⁻¹ * (p * q) * (x * y) = a * c by rw [hp, hq]; group,
    show y⁻¹ * p' * y = a by rw [hp']; group, show y⁻¹ * q' * y = c by rw [hq']; group]
  simp only [show q * x = x * q' by rw [hq, hq']; group,
    show p * x = x * p' by rw [hp, hp']; group,
    show q' * y = y * c by rw [hq']; group, show p' * y = y * a by rw [hp']; group]
    at s1 s2 s3 s4 s5 s6
  apply Additive.ofMul.injective
  replace s1 := congrArg Additive.ofMul s1
  replace s2 := congrArg Additive.ofMul s2
  replace s3 := congrArg Additive.ofMul s3
  replace s4 := congrArg Additive.ofMul s4
  replace s5 := congrArg Additive.ofMul s5
  replace s6 := congrArg Additive.ofMul s6
  simp only [ofMul_mul, ofMul_inv] at s1 s2 s3 s4 s5 s6 ⊢
  linear_combination (norm := abel) -s1 + s2 - s3 - s4 + s5 - s6

omit hω in
/-- The scalars behind `R Δ(x) = Δ^op(x) R`, for every `ω`: with `a' = x a x⁻¹` and
`b'' = a' x b (a' x)⁻¹`,
`γ_x(a', x b x⁻¹) θ_{b''}(a', x) = γ_x(b'', a') θ_{b''}(x, a)`. -/
theorem gamma_theta_swap (x a b : G) :
    gamma ω x (x * a * x⁻¹) (x * b * x⁻¹) *
        theta ω (x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹) (x * a * x⁻¹) x =
      gamma ω x (x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹) (x * a * x⁻¹) *
        theta ω (x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹) x a := by
  simp only [theta, gamma, show x⁻¹ * (x * a * x⁻¹) * x = a by group,
    show x⁻¹ * (x * b * x⁻¹) * x = b by group,
    show (x * a * x⁻¹)⁻¹ * (x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹) * (x * a * x⁻¹) =
      x * b * x⁻¹ by group,
    show (x * a * x⁻¹ * x)⁻¹ * (x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹) *
        (x * a * x⁻¹ * x) = b by group,
    show (x * a)⁻¹ * (x * a * x⁻¹ * (x * b * x⁻¹) * (x * a * x⁻¹)⁻¹) * (x * a) = b by group]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The two scalars of an element and its inverse agree,
`θ_{x⁻¹ g x}(x⁻¹, x) = θ_g(x, x⁻¹)`. -/
theorem theta_inv_comm (g x : G) : theta ω (x⁻¹ * g * x) x⁻¹ x = theta ω g x x⁻¹ := by
  have e1 := hω.1 g x x⁻¹ x
  have e2 := hω.1 x (x⁻¹ * g * x) x⁻¹ x
  have e3 := hω.1 x x⁻¹ g x
  have e4 := hω.1 x x⁻¹ x (x⁻¹ * g * x)
  simp only [theta, mul_inv_cancel, inv_mul_cancel, one_mul, mul_one, omega_one_mid hω,
    omega_one_left hω, omega_one_right hω, inv_one,
    show x * (x⁻¹ * g * x) = g * x by group,
    show x⁻¹ * g * x * x⁻¹ = x⁻¹ * g by group] at e1 e2 e3 e4 ⊢
  simp only [inv_inv, show x * (x⁻¹ * g * x) * x⁻¹ = g by group] at *
  apply Additive.ofMul.injective
  replace e1 := congrArg Additive.ofMul e1
  replace e2 := congrArg Additive.ofMul e2
  replace e3 := congrArg Additive.ofMul e3
  replace e4 := congrArg Additive.ofMul e4
  simp only [ofMul_mul, ofMul_inv] at e1 e2 e3 e4 ⊢
  linear_combination (norm := abel) e1 - e2 + e3 - e4

end TwistedQuantumDouble
