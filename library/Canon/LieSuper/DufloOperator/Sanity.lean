/-
Tests for the Duflo–Kirillov map on the symmetric algebra.
-/
import Canon.LieSuper.DufloOperator
import Canon.Lemmas.LieSuper.Duflo
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Tests for the Duflo–Kirillov map on the symmetric algebra

* General values: `1 ↦ 1`, `x ↦ x`, `x y ↦ x y + (1/48) str (ad x ad y ± ad y ad x)` and
  `x⁴ ↦ x⁴ + (1/4) str ((ad x)²) x² - (1/240) str ((ad x)⁴) + (1/192) str ((ad x)²)²` for an
  even `x`; the map is the identity when the bracket is zero.
* The map followed by the symmetrization map is the map `S(g) → U(g)` of Bar-Natan, Le and
  Thurston.
* The rotation algebra: `x y ↦ x y - (x · y) / 12`, the Casimir element `e₀² + e₁² + e₂²` goes to
  itself minus `1/4`, and `x⁴ ↦ x⁴ - ((x · x) / 2) x² + (x · x)² / 80`, the Taylor coefficients
  of `sin (|x| / 2) / (|x| / 2)`; the map is not the identity.
* The twisted super line, where `[h, q] = q` for the even `h` and the odd `q`:
  `h² ↦ h² - 1/24`, the odd direction entering the supertrace with a minus sign.
-/

namespace LieSuper.DufloOperatorSanity

open LieSuper.UniversalEnveloping LieSuperalgebraB.Witness

section Field

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  [FiniteDimensional k L] (g : LieSuperalgebraB k L)

/-- Value. The Duflo–Kirillov map fixes the unit and the elements of `g`: the power series
`j^(1/2)` has constant term one and no linear term. -/
theorem dufloOperator_one_and_ι (x : L) :
    dufloOperator g 1 = 1 ∧
      dufloOperator g (SuperSymmetricAlgebra.ι g x) = SuperSymmetricAlgebra.ι g x := by
  constructor
  · rw [dufloOperator, diffOp_one, dufloSqrt_one, one_smul]
  · rw [dufloOperator, diffOp_ι, dufloSqrt_one, dufloSqrt_ι, zero_smul, zero_add, one_smul]

/-- Value. On a product of two homogeneous elements of `g` the Duflo–Kirillov map adds the
constant `(1/48) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`, the quadratic term of `j^(1/2)`
polarized at `x`, `y`. -/
theorem dufloOperator_ι_mul_ι_eq {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    dufloOperator g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y +
      ((1 / 48 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x))) •
          (1 : SuperSymmetricAlgebra g) := by
  rw [dufloOperator, diffOp_ι_mul_ι _ hx hy, dufloSqrt_one, dufloSqrt_ι, dufloSqrt_ι,
    dufloSqrt_ι_mul_ι hx hy]
  simp only [zero_smul, smul_zero, add_zero, one_smul]
  rw [add_comm]

/-- Value. On the fourth power of an even element `x` the Duflo–Kirillov map is
`x⁴ + (1/4) str ((ad x)²) x² + (-(1/240) str ((ad x)⁴) + (1/192) str ((ad x)²)²)`: the terms of
degree two and four of `exp ((1/48) str ((ad x)²) - (1/5760) str ((ad x)⁴) + ⋯)` act as
`6 j₂ ∂²` and `j₄ ∂⁴` on `x⁴`. -/
theorem dufloOperator_ι_pow_four {x : L} (hx : x ∈ g.part 0) :
    dufloOperator g (SuperSymmetricAlgebra.ι g x ^ 4) =
      SuperSymmetricAlgebra.ι g x ^ 4 +
        ((1 / 4 : k) * g.supertrace (g.bracket x ^ 2)) • SuperSymmetricAlgebra.ι g x ^ 2 +
        (-(1 / 240 : k) * g.supertrace (g.bracket x ^ 4) +
          (1 / 192 : k) * g.supertrace (g.bracket x ^ 2) ^ 2) •
            (1 : SuperSymmetricAlgebra g) := by
  have e1 : dufloSqrt g (1 : SuperSymmetricAlgebra g) = 1 := dufloSqrt_one g
  have c0 : Nat.choose 4 0 = 1 := rfl
  have c2 : Nat.choose 4 2 = 6 := rfl
  have c4 : Nat.choose 4 4 = 1 := rfl
  rw [dufloOperator, diffOp_ι_pow _ hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  rw [e1, dufloSqrt_ι, dufloSqrt_ι_pow_three hx, dufloSqrt_ι_pow_four_eq hx,
    dufloSqrt_ι_pow_two hx]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, zero_smul, smul_zero, add_zero, one_smul]
  rw [c0, c2, c4, one_smul, one_smul, ← Nat.cast_smul_eq_nsmul k 6, smul_smul]
  norm_num
  ring_nf

/-- Property. The Duflo–Kirillov map followed by the symmetrization map `S(g) → U(g)` is the
Duflo–Kirillov map with values in the universal enveloping algebra. -/
theorem symmetrization_comp_dufloOperator :
    symmetrization g ∘ₗ dufloOperator g = dufloKirillov g :=
  rfl

/-- Value. When the bracket of `g` is zero, the power series `j^(1/2)` is the constant one and
the Duflo–Kirillov map is the identity. -/
theorem dufloOperator_of_zero_bracket (hg : g.bracket = 0) :
    dufloOperator g = LinearMap.id := by
  rw [dufloOperator, dufloSqrt_of_bracket_eq_zero hg, diffOp_counit]

end Field

/-! ### The odd plane -/

/-- Example. On the odd plane, where the bracket is zero, the Duflo–Kirillov map is the
identity. -/
theorem oddPlane_dufloOperator : dufloOperator oddPlane = LinearMap.id :=
  dufloOperator_of_zero_bracket oddPlane oddPlane_bracket

/-! ### The rotation algebra -/

/-- Value. On the rotation algebra the Duflo–Kirillov map sends `x y` to `x y - (x · y) / 12`:
the quadratic term of `j^(1/2) (x) = sin (|x| / 2) / (|x| / 2)` is `-(x · x) / 24`. -/
theorem rotation_dufloOperator_ι_mul_ι (x y : Fin 3 → ℚ) :
    dufloOperator rotation
        (SuperSymmetricAlgebra.ι rotation x * SuperSymmetricAlgebra.ι rotation y) =
      SuperSymmetricAlgebra.ι rotation x * SuperSymmetricAlgebra.ι rotation y +
        (-(x ⬝ᵥ y) / 12) • (1 : SuperSymmetricAlgebra rotation) := by
  rw [dufloOperator_ι_mul_ι_eq rotation (mem_evenPart_zero x) (mem_evenPart_zero y),
    ZMod.val_zero, zero_mul, pow_zero, one_smul, map_add,
    rotation_supertrace_bracket_mul_bracket, rotation_supertrace_bracket_mul_bracket,
    dotProduct_comm y x]
  congr 2
  ring

/-- Value. On the rotation algebra the Duflo–Kirillov map sends the Casimir element
`e₀² + e₁² + e₂²` of the symmetric algebra to itself minus `1/4`. -/
theorem rotation_dufloOperator_casimir :
    dufloOperator rotation
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) =
      SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1] -
        (1 / 4 : ℚ) • (1 : SuperSymmetricAlgebra rotation) := by
  rw [map_add, map_add, rotation_dufloOperator_ι_mul_ι, rotation_dufloOperator_ι_mul_ι,
    rotation_dufloOperator_ι_mul_ι]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, mul_one, add_zero,
    zero_add]
  module

/-- Value. On the rotation algebra the Duflo–Kirillov map sends `x⁴` to
`x⁴ - ((x · x) / 2) x² + (x · x)² / 80`, the terms of degree two and four of
`sin (|x| / 2) / (|x| / 2) = 1 - |x|² / 24 + |x|⁴ / 1920 - ⋯` acting on `x⁴`. -/
theorem rotation_dufloOperator_pow_four (x : Fin 3 → ℚ) :
    dufloOperator rotation (SuperSymmetricAlgebra.ι rotation x ^ 4) =
      SuperSymmetricAlgebra.ι rotation x ^ 4 -
        ((x ⬝ᵥ x) / 2) • SuperSymmetricAlgebra.ι rotation x ^ 2 +
        ((x ⬝ᵥ x) ^ 2 / 80) • (1 : SuperSymmetricAlgebra rotation) := by
  rw [dufloOperator_ι_pow_four rotation (mem_evenPart_zero x),
    rotation_supertrace_bracket_pow_four, pow_two (rotation.bracket x),
    rotation_supertrace_bracket_mul_bracket, sub_eq_add_neg, ← neg_smul]
  congr 3 <;> ring

/-- Non-example. On the rotation algebra the Duflo–Kirillov map is not the identity: it moves
the square of a basis vector. -/
theorem rotation_dufloOperator_ne_id : dufloOperator rotation ≠ LinearMap.id := by
  intro h
  have h1 := rotation_dufloOperator_ι_mul_ι ![0, 1, 0] ![0, 1, 0]
  rw [h, LinearMap.id_apply, left_eq_add] at h1
  have h2 := congrArg (counit (LieSuperalgebraB.abelian rotation.part rotation.isCompl)) h1
  simp [dotProduct, Fin.sum_univ_three] at h2

/-! ### The twisted super line -/

/-- Value. On the twisted super line, with even basis vector `h`, odd basis vector `q` and
`[h, q] = q`, the Duflo–Kirillov map sends `h²` to `h² - 1/24`: the odd direction enters the
supertrace with a minus sign. -/
theorem twistedSuperLine_dufloOperator_sq :
    dufloOperator twistedSuperLine
        (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0)) =
      SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) -
        (1 / 24 : ℚ) • (1 : SuperSymmetricAlgebra twistedSuperLine) := by
  have hh : ((1, 0) : ℚ × ℚ) ∈ twistedSuperLine.part 0 := mem_twistedSuperLine_part_zero.2 rfl
  rw [dufloOperator_ι_mul_ι_eq twistedSuperLine hh hh, ZMod.val_zero, zero_mul, pow_zero,
    one_smul, map_add, twistedSuperLine_supertrace_bracket_mul_bracket, sub_eq_add_neg,
    ← neg_smul]
  norm_num

end LieSuper.DufloOperatorSanity
