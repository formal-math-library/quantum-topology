/-
Tests for the Duflo function.
-/
import Canon.LieSuper.DufloFunction
import Canon.Lemmas.LieSuper.Duflo
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Tests for the power series `j`

* General values: constant term `1`, no linear term, quadratic term `(1/24) str ((ad x)²)`,
  quartic term `-(1/2880) str ((ad x)⁴) + (1/2) ((1/24) str ((ad x)²))²` at an even `x`: the
  terms of `exp (2 ((1/48) str ((ad x)²) - (1/5760) str ((ad x)⁴) + ⋯))`.
* `j` is the constant one when the bracket is zero, and it is the square of its square root.
* The rotation algebra, where `j (x) = (sin (|x| / 2) / (|x| / 2))²`: the terms of degree two
  and four are `-(x · x) / 12` and `(x · x)² / 360`; `j` is neither the constant one nor its own
  square root.
* The twisted super line, where `[h, q] = q` for the even `h` and the odd `q`: the quadratic
  term at `h` is `-1/24`, the odd direction entering with a minus sign.
-/

namespace LieSuper.DufloFunctionSanity

open LieSuper.UniversalEnveloping LieSuperalgebraB.Witness

section Field

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  [FiniteDimensional k L] (g : LieSuperalgebraB k L)

/-- Value. The power series `j` has constant term one and no linear term. -/
theorem dufloFunction_one_and_ι (x : L) :
    dufloFunction g 1 = 1 ∧ dufloFunction g (SuperSymmetricAlgebra.ι g x) = 0 := by
  constructor
  · rw [dufloFunction, convolve_one, dufloSqrt_one, mul_one]
  · have h := convolve_ι (g := LieSuperalgebraB.abelian g.part g.isCompl) (dufloSqrt g)
      (dufloSqrt g) x
    have h0 : dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) x) = 0 :=
      dufloSqrt_ι (g := g) x
    have h1 : dufloSqrt g (1 : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl)) =
        1 := dufloSqrt_one g
    rw [h0, h1, zero_mul, mul_zero, add_zero] at h
    exact h

/-- Value. The quadratic term of `j` is `(1/24) str ((ad x)²)`: polarized at two homogeneous
elements it is `(1/24) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`. -/
theorem dufloFunction_ι_mul_ι_eq {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    dufloFunction g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (1 / 24 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x)) := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part i := hx
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  have h := convolve_ι_mul_ι (dufloSqrt g) (dufloSqrt g) hx' hy'
  have h0 : ∀ z : L, dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) z) = 0 :=
    fun z => dufloSqrt_ι (g := g) z
  have h1 : dufloSqrt g (1 : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl)) =
      1 := dufloSqrt_one g
  have h2 : dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) x *
      ι (LieSuperalgebraB.abelian g.part g.isCompl) y) = _ := dufloSqrt_ι_mul_ι (g := g) hx hy
  rw [h0, h0, h1, h2] at h
  rw [dufloFunction]
  refine h.trans ?_
  simp only [mul_zero, smul_zero, add_zero, mul_one, one_mul]
  ring

/-- Value. At an even `x` the quartic term of `j` is that of the exponential of
`(1/24) str ((ad x)²) - (1/2880) str ((ad x)⁴) + ⋯`: it pairs with `x⁴` to
`4! (-(1/2880) str ((ad x)⁴) + (1/2) ((1/24) str ((ad x)²))²)`. -/
theorem dufloFunction_ι_pow_four {x : L} (hx : x ∈ g.part 0) :
    dufloFunction g (SuperSymmetricAlgebra.ι g x ^ 4) =
      -(1 / 120 : k) * g.supertrace (g.bracket x ^ 4) +
        (1 / 48 : k) * g.supertrace (g.bracket x ^ 2) ^ 2 := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hx
  have h := convolve_ι_pow (dufloSqrt g) (dufloSqrt g) hx' 4
  have h0 : dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) x) = 0 :=
    dufloSqrt_ι (g := g) x
  have h1 : dufloSqrt g (1 : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl)) =
      1 := dufloSqrt_one g
  have h2 : dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) x ^ 2) = _ :=
    dufloSqrt_ι_pow_two (g := g) hx
  have h3 : dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) x ^ 3) = 0 :=
    dufloSqrt_ι_pow_three (g := g) hx
  have h4 : dufloSqrt g (ι (LieSuperalgebraB.abelian g.part g.isCompl) x ^ 4) = _ :=
    dufloSqrt_ι_pow_four_eq (g := g) hx
  have c0 : Nat.choose 4 0 = 1 := rfl
  have c2 : Nat.choose 4 2 = 6 := rfl
  have c4 : Nat.choose 4 4 = 1 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.sub_zero, Nat.sub_self] at h
  rw [show (4 - 1 : ℕ) = 3 from rfl, show (4 - 2 : ℕ) = 2 from rfl, show (4 - 3 : ℕ) = 1 from rfl,
    pow_one, h0, h1, h2, h3, h4, c0, c2, c4] at h
  rw [dufloFunction]
  refine h.trans ?_
  simp only [mul_zero, smul_zero, add_zero, mul_one, one_mul, one_smul, nsmul_eq_mul]
  push_cast
  ring

/-- Property. The power series `j` is the square of its square root `j^(1/2)`, for the product
of power series, the convolution of functionals. -/
theorem convolve_dufloSqrt_dufloSqrt :
    convolve (LieSuperalgebraB.abelian g.part g.isCompl) (dufloSqrt g) (dufloSqrt g) =
      dufloFunction g :=
  rfl

/-- Value. When the bracket of `g` is zero, `j` is the constant power series one, the counit of
`S(g)`. -/
theorem dufloFunction_of_zero_bracket (hg : g.bracket = 0) :
    dufloFunction g = (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap := by
  have e : Algebra.linearMap k k ∘ₗ
      (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap =
      (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap :=
    LinearMap.ext fun u => rfl
  rw [dufloFunction, dufloSqrt_of_bracket_eq_zero hg]
  refine LinearMap.ext fun u => ?_
  have h := counit_convolve (g := LieSuperalgebraB.abelian g.part g.isCompl)
    (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap u
  rw [e] at h
  exact h

end Field

/-! ### The odd plane -/

/-- Example. On the odd plane, where the bracket is zero, `j` is the constant one. -/
theorem oddPlane_dufloFunction :
    dufloFunction oddPlane =
      (counit (LieSuperalgebraB.abelian oddPlane.part oddPlane.isCompl)).toLinearMap :=
  dufloFunction_of_zero_bracket oddPlane oddPlane_bracket

/-! ### The rotation algebra -/

/-- Value. On the rotation algebra the quadratic term of `j` is `x ↦ -(x · x) / 12`, the
quadratic term of `(sin (|x| / 2) / (|x| / 2))²`: polarized at `x`, `y` it is `-(x · y) / 6`. -/
theorem rotation_dufloFunction_ι_mul_ι (x y : Fin 3 → ℚ) :
    dufloFunction rotation
        (SuperSymmetricAlgebra.ι rotation x * SuperSymmetricAlgebra.ι rotation y) =
      -(x ⬝ᵥ y) / 6 := by
  rw [dufloFunction_ι_mul_ι_eq rotation (mem_evenPart_zero x) (mem_evenPart_zero y),
    ZMod.val_zero, zero_mul, pow_zero, one_smul, map_add,
    rotation_supertrace_bracket_mul_bracket, rotation_supertrace_bracket_mul_bracket,
    dotProduct_comm y x]
  ring

/-- Value. On the rotation algebra `j` pairs with the square of the second basis vector to
`-1/6`. -/
theorem rotation_dufloFunction_sq :
    dufloFunction rotation
        (SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) = -1 / 6 := by
  rw [rotation_dufloFunction_ι_mul_ι]
  simp

/-- Value. On the rotation algebra `j` pairs with `x⁴` to `(x · x)² / 15`, the fourth
derivative at zero of `t ↦ (sin (t |x| / 2) / (t |x| / 2))²`, whose quartic term is
`t⁴ |x|⁴ / 360`. -/
theorem rotation_dufloFunction_pow_four (x : Fin 3 → ℚ) :
    dufloFunction rotation (SuperSymmetricAlgebra.ι rotation x ^ 4) = (x ⬝ᵥ x) ^ 2 / 15 := by
  rw [dufloFunction_ι_pow_four rotation (mem_evenPart_zero x),
    rotation_supertrace_bracket_pow_four, pow_two (rotation.bracket x),
    rotation_supertrace_bracket_mul_bracket]
  ring

/-- Non-example. On the rotation algebra `j` is not the constant power series one, and it is not
its own square root: the three pair differently with the square of a basis vector. -/
theorem rotation_dufloFunction_ne :
    dufloFunction rotation ≠
        (counit (LieSuperalgebraB.abelian rotation.part rotation.isCompl)).toLinearMap ∧
      dufloFunction rotation ≠ dufloSqrt rotation := by
  constructor
  · intro h
    have h1 := rotation_dufloFunction_sq
    have hc : counit (LieSuperalgebraB.abelian rotation.part rotation.isCompl)
        (SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) = 0 := counit_ι _ _
    rw [h, AlgHom.toLinearMap_apply, map_mul, hc] at h1
    norm_num at h1
  · intro h
    have h1 := rotation_dufloFunction_sq
    rw [h, dufloSqrt_ι_mul_ι (mem_evenPart_zero _) (mem_evenPart_zero _), ZMod.val_zero, zero_mul,
      pow_zero, one_smul, map_add, rotation_supertrace_bracket_mul_bracket] at h1
    simp [dotProduct, Fin.sum_univ_three] at h1
    norm_num at h1

/-! ### The twisted super line -/

/-- Value. On the twisted super line, with even basis vector `h`, odd basis vector `q` and
`[h, q] = q`, `j` pairs with `h²` to `-1/12`: the odd direction enters the supertrace with a
minus sign. -/
theorem twistedSuperLine_dufloFunction_sq :
    dufloFunction twistedSuperLine
        (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0)) = -1 / 12 := by
  have hh : ((1, 0) : ℚ × ℚ) ∈ twistedSuperLine.part 0 := mem_twistedSuperLine_part_zero.2 rfl
  rw [dufloFunction_ι_mul_ι_eq twistedSuperLine hh hh, ZMod.val_zero, zero_mul, pow_zero,
    one_smul, map_add, twistedSuperLine_supertrace_bracket_mul_bracket]
  norm_num

end LieSuper.DufloFunctionSanity
