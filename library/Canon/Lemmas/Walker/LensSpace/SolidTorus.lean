/-
The normal vectors of the representations that extend to a solid torus.
-/
import Canon.Lemmas.Walker.LensSpace.TorusFrame
import Canon.Lemmas.Walker.Perturbation.Velocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The Lagrangian line of a solid torus

Let the generators `c 0`, `c 1` of the group of a punctured torus be homotopic to the powers `n 0`
and `n 1` of the core of a solid torus, and let a character have the value `exp (i θ)` at the core.
The crossed homomorphisms that are tangent to the representations of the solid torus form a line.
In the coordinates of `Torus.hermitianForm_frame` it is spanned by the vector with the components
`sin (n 0 * θ) / sin θ` and `sin (n 1 * θ) / sin θ`.

## Main definitions and results

* `Torus.sineRatio n θ`: the quotient of `sin (n θ)` by `sin θ`.
* `Torus.mem_normalVectors_solidTorus_iff`: the normal vectors of a solid torus.
* `Torus.isGraph_solidTorus`: the line of a solid torus as a graph in a frame.
-/

open Matrix Set
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

section Generators

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)

/-- The value of the character with a given logarithm. -/
theorem LensSpace.character_apply (v : Additive F →+ ℝ) (γ : F) :
    character v γ = Circle.exp (2 * π * v (Additive.ofMul γ)) := rfl

/-- In genus one, the first family of generators is `c 0`. -/
theorem LensSpace.evenTerms_eq :
    Casson.IsCassonOrientation.evenTerms (g := 1) c = fun _ => c 0 := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

/-- In genus one, the second family of generators is `c 1`. -/
theorem LensSpace.oddTerms_eq :
    Casson.IsCassonOrientation.oddTerms (g := 1) c = fun _ => c 1 := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

end Generators

namespace Torus

section SineRatio

/-- The quotient of `sin (n θ)` by `sin θ`, a polynomial in `cos θ`. -/
def sineRatio (n : ℤ) (θ : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ (n - 1)).eval (Real.cos θ)

/-- The product of this quotient and `sin θ`. -/
theorem sineRatio_mul_sin (n : ℤ) (θ : ℝ) : sineRatio n θ * Real.sin θ = Real.sin (n * θ) := by
  rw [sineRatio, Polynomial.Chebyshev.U_real_cos]
  congr 2
  push_cast
  ring

/-- The addition formula for `sin (n θ + θ)`, divided by `sin θ`. -/
theorem sineRatio_add_one (n : ℤ) (θ : ℝ) :
    sineRatio (n + 1) θ = Real.cos θ * sineRatio n θ + Real.cos (n * θ) := by
  have h := Polynomial.Chebyshev.U_eq_X_mul_U_add_T ℝ (n - 1)
  rw [sub_add_cancel] at h
  rw [sineRatio, add_sub_cancel_right, h, sineRatio, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.Chebyshev.T_real_cos]

/-- The quotient is odd in `n`. -/
theorem sineRatio_neg (n : ℤ) (θ : ℝ) : sineRatio (-n) θ = -sineRatio n θ := by
  rw [sineRatio, Polynomial.Chebyshev.U_neg_sub_one, Polynomial.eval_neg, sineRatio]

/-- The quotient is even in `θ`. -/
theorem sineRatio_abs (n : ℤ) (θ : ℝ) : sineRatio n |θ| = sineRatio n θ := by
  rw [sineRatio, Real.cos_abs, sineRatio]

/-- The quotient tends to `n` for `θ = 0`. -/
theorem sineRatio_zero_right (n : ℤ) : sineRatio n 0 = n := by
  rw [sineRatio, Real.cos_zero, Polynomial.Chebyshev.U_eval_one]
  push_cast
  ring

/-- The quotient is continuous in `θ`. -/
theorem continuous_sineRatio (n : ℤ) : Continuous (sineRatio n) :=
  (Polynomial.continuous _).comp Real.continuous_cos

end SineRatio

variable {F : Type*} [Group F]

/-- The value of a crossed homomorphism at a power of an element `δ`. -/
theorem apply_zpow {χ : F →* Circle} {z : F → ℂ} (hz : IsCrossed χ z) {δ : F} {θ : ℝ}
    (hδ : χ δ = Circle.exp θ) (n : ℤ) :
    z (δ ^ n) = z δ * (Circle.exp ((n - 1) * θ) * sineRatio n θ) := by
  have hstep (n : ℤ) : (Circle.exp (((n + 1 : ℤ) - 1) * θ) * sineRatio (n + 1) θ : ℂ) =
      Circle.exp ((n - 1) * θ) * sineRatio n θ + Circle.exp (n * θ) ^ 2 := by
    have h1 : Circle.exp ((n - 1) * θ) = Circle.exp (n * θ) * (Circle.exp θ)⁻¹ := by
      rw [← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      ring
    have h2 (x : ℝ) : (Circle.exp x : ℂ) = Real.cos x + Real.sin x * Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have h3 : (sineRatio n θ * Real.sin θ : ℂ) = Real.sin (n * θ) :=
      mod_cast sineRatio_mul_sin n θ
    have h4 : ((Circle.exp θ)⁻¹ : Circle) = (Real.cos θ - Real.sin θ * Complex.I : ℂ) := by
      rw [← Circle.exp_neg, h2, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [sineRatio_add_one, h1, Int.cast_add, Int.cast_one, add_sub_cancel_right, Circle.coe_mul, h4,
      Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (Circle.exp (n * θ) : ℂ) * Complex.I * h3 -
      (Circle.exp (n * θ) : ℂ) * h2 (n * θ)
  have hadd (n : ℤ) : z (δ ^ (n + 1)) = z (δ ^ n) + (Circle.exp (n * θ) : ℂ) ^ 2 * z δ := by
    rw [_root_.zpow_add, hz, zpow_one, map_zpow, hδ, ← Circle.exp_zsmul, zsmul_eq_mul]
  induction n using Int.induction_on with
  | zero => simp [isCrossed_one hz, sineRatio]
  | succ n ih =>
    rw [hadd, ih, hstep]
    ring
  | pred n ih =>
    have h1 := hadd (-n - 1)
    have h2 := hstep (-n - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2] at h1
    linear_combination -h1

variable {c : FreeGroupBasis (Fin (2 * 1)) F} {n : Fin (2 * 1) → ℤ} {δ : F} {χ : F →* Circle}

/-- The abelian representation of a character with the values `exp (i n θ)` at the generators. -/
theorem abelianRep_apply_basis {θ : ℝ} (hχ : ∀ k, χ (c k) = Circle.exp (n k * θ))
    (k : Fin (2 * 1)) : abelianRep χ (c k) = Gauge.torusSU2 (Circle.exp θ) ^ n k := by
  rw [← map_zpow, ← Circle.exp_zsmul, zsmul_eq_mul, ← hχ]
  rfl

/-- The representations that extend to a solid torus are closed under conjugation. -/
theorem conj_mem_solidTorus (g : specialUnitaryGroup (Fin 2) ℂ)
    {ρ : F →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ∈ solidTorus c n) :
    SU2Rep.conj g ρ ∈ solidTorus c n := by
  obtain ⟨C, hC⟩ := hρ
  exact ⟨g * C * g⁻¹, fun k => by rw [conj_zpow, ← hC]; rfl⟩

section Core

variable (hδ : ∀ C : specialUnitaryGroup (Fin 2) ℂ, c.lift (fun k => C ^ n k) δ = C)

include hδ

/-- The value at the core `δ` of a representation that extends to a solid torus. -/
theorem apply_core {ρ : F →* specialUnitaryGroup (Fin 2) ℂ} {C : specialUnitaryGroup (Fin 2) ℂ}
    (hC : ∀ k, ρ (c k) = C ^ n k) : ρ δ = C := by
  rw [← hδ C]
  exact DFunLike.congr_fun (c.ext_hom ρ _ fun k => by rw [hC, lift_basis]) δ

/-- A representation that extends to a solid torus is determined by its value at the core `δ`. -/
theorem apply_eq_zpow_core {ρ : F →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ∈ solidTorus c n)
    (k : Fin (2 * 1)) : ρ (c k) = ρ δ ^ n k := by
  obtain ⟨C, hC⟩ := hρ
  rw [hC, apply_core hδ hC]

/-- A character that extends to a solid torus is determined by its value at the core `δ`. -/
theorem character_apply_eq_zpow (hχ : abelianRep χ ∈ solidTorus c n) (k : Fin (2 * 1)) :
    χ (c k) = χ δ ^ n k := by
  refine torusSU2_injective ?_
  rw [map_zpow]
  exact apply_eq_zpow_core hδ hχ k

/-- A normal vector of a solid torus has at `c k` the same value as at the `n k`-th power of the
core `δ`. -/
theorem apply_eq_of_mem_normalVectors {z : F → ℂ} (hz : z ∈ normalVectors (solidTorus c n) χ)
    (k : Fin (2 * 1)) : z (c k) = z (δ ^ n k) := by
  obtain ⟨ρ, X, hρ, -, hX, hzX⟩ := hz
  rw [hzX, hzX]
  have h (t : ℝ) : ρ t (c k) = ρ t (δ ^ n k) := by
    rw [map_zpow, apply_eq_zpow_core hδ (hρ t)]
  refine (hX (c k) 0 1).unique ?_
  simpa only [h] using hX (δ ^ n k) 0 1

/-- The normal vectors of a solid torus are the crossed homomorphisms that have at `c k` the same
value as at the `n k`-th power of the core `δ`. -/
theorem mem_normalVectors_solidTorus_iff (hχ : abelianRep χ ∈ solidTorus c n) {z : F → ℂ} :
    z ∈ normalVectors (solidTorus c n) χ ↔ IsCrossed χ z ∧ ∀ k, z (c k) = z (δ ^ n k) := by
  refine ⟨fun h => ⟨isCrossed_of_mem_normalVectors h, apply_eq_of_mem_normalVectors hδ h⟩, ?_⟩
  rintro ⟨hz, h⟩
  obtain ⟨ρ, X, hρ, h0, hX, h1⟩ := exists_curve c hδ hχ (z δ)
  have hw : (fun γ => X γ 0 1) ∈ normalVectors (solidTorus c n) χ :=
    ⟨ρ, X, hρ, h0, hX, fun _ => rfl⟩
  rw [isCrossed_ext c hz (isCrossed_of_mem_normalVectors hw) fun k => ?_]
  · exact hw
  · rw [h, apply_eq_of_mem_normalVectors hδ hw k]
    exact zpow_mem (K := equalizer hz (isCrossed_of_mem_normalVectors hw)) h1.symm _

/-- The normal vectors of a solid torus are the multiples of one crossed homomorphism. -/
theorem normalVectors_solidTorus_eq_range {θ : ℝ} (hχ : ∀ k, χ (c k) = Circle.exp (n k * θ)) :
    normalVectors (solidTorus c n) χ = range fun ζ : ℂ => crossed c χ
      (ζ * (Circle.exp ((n 0 - 1) * θ) * sineRatio (n 0) θ))
      (ζ * (Circle.exp ((n 1 - 1) * θ) * sineRatio (n 1) θ)) := by
  have hmem := abelianRep_apply_basis hχ
  have hχδ : χ δ = Circle.exp θ := torusSU2_injective (apply_core hδ hmem)
  have hsub : ∀ z ∈ normalVectors (solidTorus c n) χ, z = crossed c χ
      (z δ * (Circle.exp ((n 0 - 1) * θ) * sineRatio (n 0) θ))
      (z δ * (Circle.exp ((n 1 - 1) * θ) * sineRatio (n 1) θ)) := by
    intro z hz
    have hz' := isCrossed_of_mem_normalVectors hz
    refine isCrossed_ext c hz' (crossed_mul c _ _ _) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [apply_eq_of_mem_normalVectors hδ hz, apply_zpow hz' hχδ, crossed_zero]
    · rw [apply_eq_of_mem_normalVectors hδ hz, apply_zpow hz' hχδ, crossed_one]
  ext z
  constructor
  · intro hz
    exact ⟨z δ, (hsub z hz).symm⟩
  · rintro ⟨ζ, rfl⟩
    obtain ⟨ρ, X, hρ, h0, hX, h1⟩ := exists_curve c hδ ⟨_, hmem⟩ ζ
    have hz : (fun γ => X γ 0 1) ∈ normalVectors (solidTorus c n) χ :=
      ⟨ρ, X, hρ, h0, hX, fun _ => rfl⟩
    have h2 := hsub _ hz
    simp only [h1] at h2
    rwa [h2] at hz

end Core

section Coordinates

/-- The first value is continuous in the parameters and coordinates. -/
theorem continuous_frameZero {P : Type*} [TopologicalSpace P] {p q : P → Circle} {r s : P → ℂ}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (h : ∀ x, (p x : ℂ) ^ 2 + 1 ≠ 0) : Continuous fun x => frameZero (p x) (q x) (r x) (s x) := by
  have h' : ∀ x, 2 * ((p x : ℂ) + (p x : ℂ)⁻¹) ≠ 0 := fun x =>
    mul_ne_zero two_ne_zero (add_inv_ne_zero (Circle.coe_ne_zero _) (h x))
  simp only [frameZero, ← Circle.coe_mul, ← Circle.coe_inv] at h' ⊢
  fun_prop (disch := exact h')

/-- The second value is continuous in the parameters and coordinates. -/
theorem continuous_frameOne {P : Type*} [TopologicalSpace P] {p q : P → Circle} {r s : P → ℂ}
    (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) (hs : Continuous s)
    (h : ∀ x, (p x : ℂ) ^ 2 + 1 ≠ 0) : Continuous fun x => frameOne (p x) (q x) (r x) (s x) := by
  have h' : ∀ x, 2 * ((p x : ℂ) + (p x : ℂ)⁻¹) ≠ 0 := fun x =>
    mul_ne_zero two_ne_zero (add_inv_ne_zero (Circle.coe_ne_zero _) (h x))
  simp only [frameOne, ← Circle.coe_mul, ← Circle.coe_inv] at h' ⊢
  fun_prop (disch := exact h')

/-- The value at the first generator when the coordinates `r`, `s` are in the ratio of the sines. -/
theorem frameZero_eq {p q r s : ℂ} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hp : p ^ 2 + 1 ≠ 0)
    (h : r * (p * q⁻¹ - (p * q⁻¹)⁻¹) = s * (p * q - (p * q)⁻¹)) :
    frameZero p q r s = p * (p * q) * r := by
  have hp' := add_inv_ne_zero hp0 hp
  rw [frameZero, mul_div_assoc', div_eq_iff (mul_ne_zero two_ne_zero hp')]
  linear_combination (norm := skip) -(p * q) * (p * q + (p * q)⁻¹) * h
  field_simp
  ring

/-- The value at the second generator when the coordinates `r`, `s` are in the ratio of the
sines. -/
theorem frameOne_eq {p q r s : ℂ} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hp : p ^ 2 + 1 ≠ 0)
    (h : r * (p * q⁻¹ - (p * q⁻¹)⁻¹) = s * (p * q - (p * q)⁻¹)) :
    frameOne p q r s = p * (p * q⁻¹) * s := by
  have hp' := add_inv_ne_zero hp0 hp
  rw [frameOne, mul_div_assoc', div_eq_iff (mul_ne_zero two_ne_zero hp')]
  linear_combination (norm := skip) (p * q⁻¹) * (p * q⁻¹ + (p * q⁻¹)⁻¹) * h
  field_simp
  ring

variable (c) in
/-- The crossed homomorphism with the coordinates `r`, `s`, for the character with the values `p q`
and `p / q`. -/
def coordinateVector (χ : F →* Circle) (p q : Circle) (r s : ℂ) : F → ℂ :=
  crossed c χ (frameZero p q r s) (frameOne p q r s)

/-- The line of a solid torus is the graph of the number `ν` in a frame of two vectors, if
`e₀ + ν e₁` has the coordinates `sin (n 0 * θ)` and `sin (n 1 * θ)`, up to a factor. -/
theorem isGraph_solidTorus
    (hδ : ∀ C : specialUnitaryGroup (Fin 2) ℂ, c.lift (fun k => C ^ n k) δ = C) {θ : ℝ}
    (hχ : ∀ k, χ (c k) = Circle.exp (n k * θ)) {p q : Circle} (hp : (p : ℂ) ^ 2 + 1 ≠ 0)
    (h0 : χ (c 0) = p * q) (h1 : χ (c 1) = p * q⁻¹) {e : Fin 1 ⊕ Fin 1 → F → ℂ} {r s r' s' : ℂ}
    (he : e (.inl 0) = coordinateVector c χ p q r s)
    (he' : e (.inr 0) = coordinateVector c χ p q r' s') {ν : Circle} {μ : ℂ} (hμ : μ ≠ 0)
    (hr : r + ν * r' = μ * sineRatio (n 0) θ) (hs : s + ν * s' = μ * sineRatio (n 1) θ) :
    IsGraph e (unitaryOne ν) (normalVectors (solidTorus c n) χ) := by
  have key (y : ℂ) : y • e (.inl 0) + (ν * y) • e (.inr 0) = crossed c χ
      (y * (μ * p * Circle.exp θ) * (Circle.exp ((n 0 - 1) * θ) * sineRatio (n 0) θ))
      (y * (μ * p * Circle.exp θ) * (Circle.exp ((n 1 - 1) * θ) * sineRatio (n 1) θ)) := by
    have hexp (x : ℝ) : (Circle.exp x : ℂ) - (Circle.exp x : ℂ)⁻¹ = 2 * Complex.I * Real.sin x := by
      rw [← circle_conj, Complex.sub_conj, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      push_cast
      ring
    have h0' : (p * q : ℂ) = Circle.exp (n 0 * θ) := by rw [← hχ, h0, Circle.coe_mul]
    have h1' : (p * (q : ℂ)⁻¹ : ℂ) = Circle.exp (n 1 * θ) := by
      rw [← hχ, h1, Circle.coe_mul, Circle.coe_inv]
    have h : (r + ν * r') * (p * (q : ℂ)⁻¹ - (p * (q : ℂ)⁻¹)⁻¹) =
        (s + ν * s') * (p * q - (p * q : ℂ)⁻¹) := by
      have e0 : (sineRatio (n 0) θ * Real.sin θ : ℂ) = Real.sin (n 0 * θ) :=
        mod_cast sineRatio_mul_sin (n 0) θ
      have e1 : (sineRatio (n 1) θ * Real.sin θ : ℂ) = Real.sin (n 1 * θ) :=
        mod_cast sineRatio_mul_sin (n 1) θ
      rw [h0', h1', hexp, hexp, hr, hs, ← e0, ← e1]
      ring
    have hsplit (m : ℤ) : (Circle.exp (m * θ) : ℂ) = Circle.exp ((m - 1) * θ) * Circle.exp θ := by
      rw [← Circle.coe_mul, ← Circle.exp_add]
      congr 2
      ring
    have f0 := frameZero_eq (Circle.coe_ne_zero p) (Circle.coe_ne_zero q) hp h
    have f1 := frameOne_eq (Circle.coe_ne_zero p) (Circle.coe_ne_zero q) hp h
    rw [← frameZero_add, h0', hr, hsplit] at f0
    rw [← frameOne_add, h1', hs, hsplit] at f1
    rw [he, he']
    refine isCrossed_ext c (isCrossed_add (crossed_mul c χ _ _) (crossed_mul c χ _ _) _ _)
      (crossed_mul c _ _ _) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordinateVector, crossed_zero]
      linear_combination y * f0
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordinateVector, crossed_one]
      linear_combination y * f1
  have hne : μ * p * Circle.exp θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hμ (Circle.coe_ne_zero _)) (Circle.coe_ne_zero _)
  rw [IsGraph, normalVectors_solidTorus_eq_range hδ hχ]
  ext z
  simp only [mem_range, Fin.sum_univ_one, unitaryOne, mulVec_diagonal, key]
  constructor
  · rintro ⟨ζ, rfl⟩
    exact ⟨fun _ => ζ / (μ * p * Circle.exp θ), by rw [div_mul_cancel₀ _ hne]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, rfl⟩

end Coordinates

end Torus

end ComparisonTheorems.Walker
