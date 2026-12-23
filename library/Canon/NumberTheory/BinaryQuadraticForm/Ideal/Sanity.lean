import Canon.NumberTheory.BinaryQuadraticForm.Ideal
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix QuadraticMap
open scoped MatrixGroups NumberField nonZeroDivisors

namespace BinaryQuadraticForm

section Plumbing

variable {R : Type*} [CommRing R]

/-- The coefficients of `[a, b, c]` are `a`, `b`, `c`. -/
theorem idealSanity_coeffs_mk (a b c : R) :
    (mk a b c).coeffA = a ∧ (mk a b c).coeffB = b ∧ (mk a b c).coeffC = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeffA, coeffB, coeffC, polar]
  ring

/-- The discriminant of `[a, b, c]` is `b² − 4ac`. -/
theorem discr_mk (a b c : R) : (mk a b c).discr = b ^ 2 - 4 * a * c := by
  simp [discr, idealSanity_coeffs_mk, discrim]

/-- Every binary form is `[Q(1,0), polar Q (1,0) (0,1), Q(0,1)]`. -/
theorem idealSanity_eq_mk (Q : BinaryQuadraticForm R) : Q = mk Q.coeffA Q.coeffB Q.coeffC := by
  refine QuadraticMap.ext fun v => ?_
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hadd : ∀ x y : Fin 2 → R, Q (x + y) = Q x + Q y + polar Q x y := fun x y => by
    simp only [polar]; abel
  conv_lhs => rw [hv]
  rw [hadd, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
    mk_apply]
  simp only [coeffA, coeffB, coeffC, smul_eq_mul]
  ring

/-- `x² + 5y² = 2` has no integer solution (it has none modulo `5`). -/
theorem int_mul_self_add_five_ne_two (x y : ℤ) : x * x + 5 * (y * y) ≠ 2 := by
  intro h
  have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
  push_cast at h5
  revert h5
  generalize (x : ZMod 5) = a
  generalize (y : ZMod 5) = b
  revert a b
  decide

/-- `x² + y² = 1/4` has no integer solution. -/
theorem int_mul_self_add_ne_quarter (x y : ℤ) : (x : ℚ) * x + (y : ℚ) * y ≠ 1 / 4 := by
  intro h
  have h' : 4 * (x * x + y * y) = 1 := by
    have : (4 * ((x : ℚ) * x + (y : ℚ) * y)) = 1 := by rw [h]; norm_num
    exact_mod_cast this
  generalize x * x + y * y = t at h'
  omega

/-- No integral change of variables of determinant `1` turns `2x² + xy + 3y²` into
`2x² − xy + 3y²`: the equations on the images of `(1,0)`, `(0,1)`, `(1,1)`. -/
theorem no_proper_two_one_three (p q r s : ℤ) (hdet : p * s - q * r = 1)
    (h1 : 2 * (p * p) + p * r + 3 * (r * r) = 2)
    (h2 : 2 * (q * q) + q * s + 3 * (s * s) = 3)
    (h3 : 2 * ((p + q) * (p + q)) + (p + q) * (r + s) + 3 * ((r + s) * (r + s)) = 4) : False := by
  have hr2 : r * r < 1 := by nlinarith [sq_nonneg (4 * p + r)]
  have hr : r = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg r])
  subst hr
  have h4 : 2 * (2 * (p * q)) = -2 := by linear_combination h3 - h2 - h1 - hdet
  generalize p * q = t at h4
  omega

/-- On a field of degree `2` over `ℚ` the norm is quadratic:
`Nm(xa + yd) = x² Nm(a) + xy (Nm(a + d) − Nm(a) − Nm(d)) + y² Nm(d)`. -/
theorem norm_quadratic {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (h : Module.finrank ℚ K = 2) (a d : K) (x y : ℚ) :
    Algebra.norm ℚ ((x : K) * a + (y : K) * d) =
      x * x * Algebra.norm ℚ a + x * y * (Algebra.norm ℚ (a + d) - Algebra.norm ℚ a -
        Algebra.norm ℚ d) + y * y * Algebra.norm ℚ d := by
  let c := Module.finBasisOfFinrankEq ℚ K h
  simp only [Algebra.norm_eq_matrix_det c, map_add, map_mul, Matrix.det_fin_two]
  have hx : Algebra.leftMulMatrix c (x : K) = Matrix.scalar (Fin 2) x := by
    rw [← map_ratCast (algebraMap ℚ K), AlgHom.commutes]
    ext i j; simp only [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]; rfl
  have hy : Algebra.leftMulMatrix c (y : K) = Matrix.scalar (Fin 2) y := by
    rw [← map_ratCast (algebraMap ℚ K), AlgHom.commutes]
    ext i j; simp only [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]; rfl
  rw [hx, hy]
  simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  ring

end Plumbing

section Integral

variable {R : Type*} [CommRing R]

/-- `X² + XY + Y²` (over `ℚ`) is integral: an odd middle coefficient is allowed. -/
theorem isIntegral_mk_one_one_one : (mk (1 : ℚ) 1 1).IsIntegral := by
  intro v
  refine ⟨v 0 * v 0 + v 0 * v 1 + v 1 * v 1, ?_⟩
  simp only [mk_apply]
  push_cast
  ring

/-- `X²/2 + Y²` is not integral: its value at `(1, 0)` is `1/2`. -/
theorem not_isIntegral_mk_half_zero_one : ¬ (mk (1 / 2 : ℚ) 0 1).IsIntegral := by
  intro h
  obtain ⟨n, hn⟩ := h ![1, 0]
  simp only [mk_apply] at hn
  have : (2 * n : ℤ) = 1 := by
    have : (2 * (n : ℚ)) = 1 := by simp at hn; linarith
    exact_mod_cast this
  omega

/-- `X² + XY/2 + Y²` is not integral although `Q(1,0)` and `Q(0,1)` are: `Q(1,1) = 5/2`. -/
theorem not_isIntegral_mk_one_half_one : ¬ (mk (1 : ℚ) (1 / 2) 1).IsIntegral := by
  intro h
  obtain ⟨n, hn⟩ := h ![1, 1]
  simp only [mk_apply] at hn
  have : (2 * n : ℤ) = 5 := by
    have : (2 * (n : ℚ)) = 5 := by simp at hn; linarith
    exact_mod_cast this
  omega

/-- A form is integral iff its coefficients `a, b, c` are integers. -/
theorem isIntegral_iff_exists_mk (Q : BinaryQuadraticForm R) :
    Q.IsIntegral ↔ ∃ a b c : ℤ, Q = mk (a : R) b c := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h ![1, 0]
    obtain ⟨c, hc⟩ := h ![0, 1]
    obtain ⟨s, hs⟩ := h ![1, 1]
    have e10 : (fun i => (((![1, 0] : Fin 2 → ℤ) i : ℤ) : R)) = ![1, 0] := by
      ext i; fin_cases i <;> simp
    have e01 : (fun i => (((![0, 1] : Fin 2 → ℤ) i : ℤ) : R)) = ![0, 1] := by
      ext i; fin_cases i <;> simp
    have e11 : (fun i => (((![1, 1] : Fin 2 → ℤ) i : ℤ) : R)) = ![1, 0] + ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [e10] at ha
    rw [e01] at hc
    rw [e11] at hs
    refine ⟨a, s - a - c, c, ?_⟩
    conv_lhs => rw [idealSanity_eq_mk Q]
    have hb : Q.coeffB = ((s - a - c : ℤ) : R) := by
      simp only [coeffB, polar, hs, ha, hc]
      push_cast
      ring
    rw [hb]
    simp only [coeffA, coeffC, ha, hc]
  · rintro ⟨a, b, c, rfl⟩ v
    refine ⟨a * (v 0 * v 0) + b * (v 0 * v 1) + c * (v 1 * v 1), ?_⟩
    simp only [mk_apply]
    push_cast
    ring

end Integral

/-- `X² − Y²` (discriminant `4`, a positive square) is nondegenerate. -/
theorem isNondegenerate_mk_one_zero_neg_one : (mk (1 : ℤ) 0 (-1)).IsNondegenerate := by
  simp only [IsNondegenerate, discr_mk]
  norm_num

/-- `X² + 2XY + Y² = (X + Y)²` (discriminant `0`) is degenerate. -/
theorem not_isNondegenerate_mk_one_two_one : ¬ (mk (1 : ℤ) 2 1).IsNondegenerate := by
  simp only [IsNondegenerate, discr_mk]
  norm_num

/-- `X² + XY + Y²` over `ℚ` (discriminant `−3`) is nondegenerate. -/
theorem isNondegenerate_mk_one_one_one : (mk (1 : ℚ) 1 1).IsNondegenerate := by
  simp only [IsNondegenerate, discr_mk]
  norm_num

/-- `X² + Y²` is primitive and `2X² + 2Y²` is not (Basic's `IsPrimitive`). -/
theorem isPrimitive_mk_one_zero_one_and_not_two_zero_two :
    (mk (1 : ℤ) 0 1).IsPrimitive ∧ ¬ (mk (2 : ℤ) 0 2).IsPrimitive := by
  simp only [IsPrimitive, idealSanity_coeffs_mk]
  decide

/-- The zero form is not primitive: `gcd(0, 0, 0) = 0`. -/
theorem not_isPrimitive_zero : ¬ (0 : BinaryQuadraticForm ℤ).IsPrimitive := by
  simp only [IsPrimitive, coeffA, coeffB, coeffC, _root_.zero_apply, polar]
  decide

/-- `6X² + 10XY + 15Y²` is primitive: `gcd(6, 10, 15) = 1`, although every pair of its
coefficients has a common factor. -/
theorem isPrimitive_mk_six_ten_fifteen : (mk (6 : ℤ) 10 15).IsPrimitive := by
  simp only [IsPrimitive, idealSanity_coeffs_mk]
  decide

/-- `X² + Y²` is properly equivalent to `X² + 2XY + 2Y²`, via `(1 1; 0 1)`:
`(X + Y)² + Y² = X² + 2XY + 2Y²`. -/
theorem properlyEquivalent_mk_one_zero_one_mk_one_two_two :
    ProperlyEquivalent (mk (1 : ℤ) 0 1) (mk 1 2 2) := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, QuadraticMap.ext fun v => ?_⟩
  change mk (1 : ℤ) 0 1 (!![1, 1; 0, 1] *ᵥ v) = mk (1 : ℤ) 2 2 v
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- `X² + 5Y²` and `2X² + 2XY + 3Y²` (both of discriminant `−20`) are not properly equivalent:
`X² + 5Y²` does not represent `2`. -/
theorem not_properlyEquivalent_mk_one_zero_five_mk_two_two_three :
    ¬ ProperlyEquivalent (mk (1 : ℤ) 0 5) (mk 2 2 3) := by
  rintro ⟨γ, hγ⟩
  have h := congrArg (fun Q : BinaryQuadraticForm ℤ => Q ![1, 0]) hγ
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  exact int_mul_self_add_five_ne_two _ _ h

/-- `2X² + XY + 3Y²` and `2X² − XY + 3Y²` (discriminant `−23`) are equivalent under
`(1 0; 0 −1) ∈ GL₂(ℤ)` but not properly equivalent. -/
theorem not_properlyEquivalent_mk_two_one_three_mk_two_neg_one_three :
    ¬ ProperlyEquivalent (mk (2 : ℤ) 1 3) (mk 2 (-1) 3) := by
  rintro ⟨γ, hγ⟩
  have h1 := congrArg (fun Q : BinaryQuadraticForm ℤ => Q ![1, 0]) hγ
  have h2 := congrArg (fun Q : BinaryQuadraticForm ℤ => Q ![0, 1]) hγ
  have h3 := congrArg (fun Q : BinaryQuadraticForm ℤ => Q ![1, 1]) hγ
  have hdet := γ.prop
  rw [Matrix.det_fin_two] at hdet
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
  exact no_proper_two_one_three _ _ _ _ hdet (by linear_combination h1) (by linear_combination h2)
    (by linear_combination h3)

/-- Over `ℚ`, `X² + Y²` is not properly equivalent to `4X² + Y²/4 = (X² + Y²) ∘ diag(2, 1/2)`:
the matrices are integral, and `X² + Y²` takes integer values on `ℤ²`. -/
theorem not_properlyEquivalent_mk_one_zero_one_mk_four_zero_quarter :
    ¬ ProperlyEquivalent (mk (1 : ℚ) 0 1) (mk 4 0 (1 / 4)) := by
  rintro ⟨γ, hγ⟩
  have h := congrArg (fun Q : BinaryQuadraticForm ℚ => Q ![0, 1]) hγ
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  exact int_mul_self_add_ne_quarter _ _ (by rw [h]; norm_num)

section Ideal

variable {K : Type*} [Field K] [NumberField K]

/-- `Q_{a₁,a₂}` agrees with `N(𝔞)⁻¹ Nm(a₁X + a₂Y)` at `(1,0)`, `(0,1)` and `(1,1)`. -/
theorem ofFractionalIdeal_apply_basis (𝔞 : NonzeroFractionalIdeal (𝓞 K)⁰ K)
    (b : Module.Basis (Fin 2) ℤ 𝔞.1) :
    ofFractionalIdeal 𝔞 b ![1, 0] = Algebra.norm ℚ (b 0 : K) / FractionalIdeal.absNorm 𝔞.1 ∧
    ofFractionalIdeal 𝔞 b ![0, 1] = Algebra.norm ℚ (b 1 : K) / FractionalIdeal.absNorm 𝔞.1 ∧
    ofFractionalIdeal 𝔞 b ![1, 1] =
      Algebra.norm ℚ ((b 0 : K) + b 1) / FractionalIdeal.absNorm 𝔞.1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ofFractionalIdeal, mk_apply]
  ring

/-- For the unit ideal `𝒪_K` and a basis `(1, ω)`, the coefficient of `X²` is `Nm(1)/N(𝒪_K) = 1`,
as for the norm form `Nm(X + ωY)`. -/
theorem ofFractionalIdeal_one_apply_one_zero
    (b : Module.Basis (Fin 2) ℤ (1 : FractionalIdeal (𝓞 K)⁰ K)) (hb : (b 0 : K) = 1) :
    ofFractionalIdeal (⟨1, one_ne_zero⟩ : NonzeroFractionalIdeal (𝓞 K)⁰ K) b ![1, 0] = 1 := by
  simp [ofFractionalIdeal, mk_apply, hb]

/-- `Q_{a₁,a₂}(v) = N(𝔞)⁻¹ Nm(v₀a₁ + v₁a₂)` for every `v ∈ ℚ²`: the coefficient form is the
source's `N(𝔞)⁻¹ Nm(a₁X + a₂Y)`. A `ℤ`-basis of `𝔞` indexed by `Fin 2` forces `[K : ℚ] = 2`. -/
theorem ofFractionalIdeal_apply (𝔞 : NonzeroFractionalIdeal (𝓞 K)⁰ K)
    (b : Module.Basis (Fin 2) ℤ 𝔞.1) (v : Fin 2 → ℚ) :
    ofFractionalIdeal 𝔞 b v =
      Algebra.norm ℚ ((v 0 : K) * b 0 + (v 1 : K) * b 1) / FractionalIdeal.absNorm 𝔞.1 := by
  have h : Module.finrank ℚ K = 2 := by
    have := NumberField.fractionalIdeal_rank K (Units.mk0 𝔞.1 𝔞.2)
    rw [NumberField.RingOfIntegers.rank] at this
    rw [← this]; exact (Module.finrank_eq_card_basis b).trans (by simp)
  rw [norm_quadratic h]
  simp only [ofFractionalIdeal, mk_apply]
  ring

/-- For the unit ideal `𝒪_K` and a `ℤ`-basis `(1, ω)`, `Q_{1,ω}` is the norm form `Nm(X + ωY)`. -/
theorem ofFractionalIdeal_one_eq_norm
    (b : Module.Basis (Fin 2) ℤ (1 : FractionalIdeal (𝓞 K)⁰ K)) (hb : (b 0 : K) = 1)
    (v : Fin 2 → ℚ) :
    ofFractionalIdeal (⟨1, one_ne_zero⟩ : NonzeroFractionalIdeal (𝓞 K)⁰ K) b v =
      Algebra.norm ℚ ((v 0 : K) + (v 1 : K) * b 1) := by
  rw [ofFractionalIdeal_apply, hb, mul_one, FractionalIdeal.absNorm_one, div_one]

/-- `Q_{xa₁,xa₂}` for `x𝔞` equals `Q_{a₁,a₂}` for `𝔞` when `Nm(x) > 0`: the normalisation by
`N(𝔞)` makes the form depend on the ideal only up to such scaling. -/
theorem ofFractionalIdeal_eq_of_eq_spanSingleton_mul (𝔞 𝔟 : NonzeroFractionalIdeal (𝓞 K)⁰ K)
    (x : K) (hx : 0 < Algebra.norm ℚ x)
    (h𝔟 : 𝔟.1 = FractionalIdeal.spanSingleton (𝓞 K)⁰ x * 𝔞.1)
    (b : Module.Basis (Fin 2) ℤ 𝔞.1) (b' : Module.Basis (Fin 2) ℤ 𝔟.1)
    (hb : ∀ i, (b' i : K) = x * b i) :
    ofFractionalIdeal 𝔟 b' = ofFractionalIdeal 𝔞 b := by
  have hN : FractionalIdeal.absNorm 𝔟.1 =
      Algebra.norm ℚ x * FractionalIdeal.absNorm 𝔞.1 := by
    rw [h𝔟, map_mul, FractionalIdeal.absNorm_span_singleton, abs_of_pos hx]
  have hx0 : Algebra.norm ℚ x ≠ 0 := hx.ne'
  simp only [ofFractionalIdeal, hN, hb, ← mul_add, map_mul, ← mul_sub,
    mul_div_mul_left _ _ hx0]

end Ideal

end BinaryQuadraticForm
