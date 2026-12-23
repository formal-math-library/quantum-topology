/-
Tests for the differential operators on the symmetric algebra, the Duflo function and the
Duflo–Kirillov map.
-/
import Canon.LieSuper.Duflo
import Canon.LieSuper.DufloOperator
import Canon.Lemmas.LieSuper.Duflo
import Canon.Lemmas.LieSuper.PBW.Coalgebra
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Tests for the Duflo–Kirillov map

* Differential operators: the operator of the constant series `1` is the identity; the operator
  of a linear form `ξ` on `g` satisfies `∂_ξ x = ξ x`, the Leibniz rule on products of two
  elements and `∂_ξ (xⁿ⁺¹) = (n + 1) ξ(x) xⁿ`; `∂_F (xⁿ) = ∑ (n choose m) F(xᵐ) xⁿ⁻ᵐ`; for a
  purely even `g` the operator of a linear form is a derivation and `∂_F ∘ ∂_G = ∂_{G * F}`; on
  the odd plane `∂_{ξ₁} (e₁ e₂) = e₂`, on the line `∂ (x²) = 2 x`.
* The square root of the Duflo function: constant term `1`, no linear term, quadratic term
  `(1/48) str ((ad x)²)`, no cubic term at an even `x`, quartic term
  `-(1/5760) str ((ad x)⁴) + (1/2) ((1/48) str ((ad x)²))²`; it is the constant `1` when the
  bracket is zero; on the rotation algebra the terms of degree two and four are `-(x · x) / 24`
  and `(x · x)² / 1920`, those of `sin (|x| / 2) / (|x| / 2)`.
  On the twisted super line, where `[h, q] = q` for the even `h` and the odd `q`, the quadratic
  term at `h` is `-1/48`: the odd direction enters the supertrace with a minus sign; the pairing
  with `h⁶`, where the cube of the logarithm enters, is `-61/10752`.
* The Duflo–Kirillov map: `1 ↦ 1`, `x ↦ x`, `x y ↦ (x y ± y x) / 2 + (1/24) str (ad x ad y)`;
  it is the symmetrization map when the bracket is zero; on the rotation algebra
  `x⁴ ↦ x⁴ - ((x · x) / 2) x² + (x · x)² / 80` and the Casimir element `e₀² + e₁² + e₂²` goes
  to itself minus `1/4`, so the map differs from the symmetrization map; the map is
  multiplicative on the square of the Casimir element, `DK (C²) = DK (C)²`, an instance of the
  Duflo isomorphism in degree four; on the twisted super line `h² ↦ h² - 1/24`.
* The two maps that bear the name of Duflo and Kirillov: the map `S(g) → U(g)` is the operator
  `∂_{j^(1/2)} : S(g) → S(g)` followed by the symmetrization map, and it determines the operator.
-/

namespace LieSuper.DufloSanity

open LieSuper.UniversalEnveloping LieSuperalgebraB.Witness

section DiffOp

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- Value. The differential operator of the constant power series `1`, the counit of `S(g)`, is
the identity. -/
theorem diffOp_counit_eq_id :
    diffOp g (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap = LinearMap.id :=
  diffOp_counit

/-- Value. `∂_F 1 = F 1` and `∂_F x = F x + F 1 x` for `x ∈ g`. -/
theorem diffOp_one_and_ι (F : SuperSymmetricAlgebra g →ₗ[R] R) (x : L) :
    diffOp g F 1 = F 1 • (1 : SuperSymmetricAlgebra g) ∧
      diffOp g F (SuperSymmetricAlgebra.ι g x) =
        F (SuperSymmetricAlgebra.ι g x) • (1 : SuperSymmetricAlgebra g) +
          F 1 • SuperSymmetricAlgebra.ι g x :=
  ⟨diffOp_one F, diffOp_ι F x⟩

/-- Value. The operator of a linear form `ξ` on `g` pairs `ξ` with the elements of `g`:
`∂_ξ x = ξ x`. -/
theorem diffOp_linearForm_ι (ξ : L →ₗ[R] R) (x : L) :
    diffOp g (ξ ∘ₗ SuperSymmetricAlgebra.linearPart g) (SuperSymmetricAlgebra.ι g x) =
      ξ x • (1 : SuperSymmetricAlgebra g) := by
  rw [diffOp_ι, LinearMap.comp_apply, LinearMap.comp_apply, linearPart_ι, linearPart_one,
    map_zero, zero_smul, add_zero]

/-- Property. The operator of a linear form `ξ` on `g` satisfies the Leibniz rule on a product
of two homogeneous elements: `∂_ξ (x y) = ξ(x) y + (-1)^(|x| |y|) ξ(y) x`. -/
theorem diffOp_linearForm_ι_mul_ι (ξ : L →ₗ[R] R) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    diffOp g (ξ ∘ₗ SuperSymmetricAlgebra.linearPart g)
        (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      ξ x • SuperSymmetricAlgebra.ι g y +
        (-1 : R) ^ (i.val * j.val) • (ξ y • SuperSymmetricAlgebra.ι g x) := by
  rw [diffOp_ι_mul_ι _ hx hy, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, linearPart_ι, linearPart_ι, linearPart_one, linearPart_ι_mul_ι,
    map_zero, zero_smul, zero_smul, zero_add, add_zero]

/-- Property. The operator of a linear form `ξ` on `g` differentiates the powers of an even
element: `∂_ξ (xⁿ⁺¹) = (n + 1) ξ(x) xⁿ`. -/
theorem diffOp_linearForm_ι_pow (ξ : L →ₗ[R] R) {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    diffOp g (ξ ∘ₗ SuperSymmetricAlgebra.linearPart g) (SuperSymmetricAlgebra.ι g x ^ (n + 1)) =
      (n + 1) • (ξ x • SuperSymmetricAlgebra.ι g x ^ n) := by
  rw [diffOp_ι_pow _ hx, Finset.sum_eq_single 1]
  · rw [Nat.choose_one_right, pow_one, LinearMap.comp_apply, linearPart_ι,
      Nat.add_sub_cancel]
  · intro m _ hm
    rcases m with _ | _ | m
    · rw [pow_zero, LinearMap.comp_apply, linearPart_one, map_zero, zero_smul, smul_zero]
    · exact absurd rfl hm
    · rw [LinearMap.comp_apply, linearPart_ι_pow, map_zero, zero_smul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- Value. The operator of a functional `F` on the powers of an even element `x` of `g`:
`∂_F (xⁿ) = ∑ₘ (n choose m) F(xᵐ) xⁿ⁻ᵐ`, the Taylor formula for an operator with constant
coefficients. -/
theorem diffOp_ι_pow_eq (F : SuperSymmetricAlgebra g →ₗ[R] R) {x : L} (hx : x ∈ g.part 0)
    (n : ℕ) :
    diffOp g F (SuperSymmetricAlgebra.ι g x ^ n) =
      ∑ m ∈ Finset.range (n + 1), n.choose m •
        (F (SuperSymmetricAlgebra.ι g x ^ m) • SuperSymmetricAlgebra.ι g x ^ (n - m)) :=
  diffOp_ι_pow F hx n

/-- Property. The commutator of the operator of `F` with the multiplication by an even element
`y` of `g` is the operator of the derivative `v ↦ F (y v)` of `F` in the direction `y`:
`∂_F (y u) = ∂_{F (y ·)} u + y ∂_F u`. -/
theorem diffOp_ι_mul_of_even_eq (F : SuperSymmetricAlgebra g →ₗ[R] R) {y : L}
    (hy : y ∈ g.part 0) (u : SuperSymmetricAlgebra g) :
    diffOp g F (SuperSymmetricAlgebra.ι g y * u) =
      diffOp g (F ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) u +
        SuperSymmetricAlgebra.ι g y * diffOp g F u :=
  diffOp_ι_mul_of_even F hy u

/-- Property. For a purely even `g`, that is, for a Lie algebra, the operator of a linear form
`ξ` on `g` is a derivation of the symmetric algebra: `∂_ξ (a b) = ∂_ξ a b + a ∂_ξ b`. -/
theorem diffOp_linearForm_mul_of_purely_even (h : ∀ y : L, y ∈ g.part 0) (ξ : L →ₗ[R] R)
    (a b : SuperSymmetricAlgebra g) :
    diffOp g (ξ ∘ₗ SuperSymmetricAlgebra.linearPart g) (a * b) =
      diffOp g (ξ ∘ₗ SuperSymmetricAlgebra.linearPart g) a * b +
        a * diffOp g (ξ ∘ₗ SuperSymmetricAlgebra.linearPart g) b :=
  diffOp_linearForm_mul_of_even h ξ a b

/-- Property. For a purely even `g`, that is, for a Lie algebra, the composite of two operators
is the operator of the product of the two power series, the convolution of the functionals:
`∂_F ∘ ∂_G = ∂_{G * F}`. -/
theorem diffOp_comp_of_purely_even (h : ∀ y : L, y ∈ g.part 0)
    (F G : SuperSymmetricAlgebra g →ₗ[R] R) :
    diffOp g F ∘ₗ diffOp g G =
      diffOp g (convolve (LieSuperalgebraB.abelian g.part g.isCompl) G F) :=
  diffOp_comp_of_even h F G

end DiffOp

section Field

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  [FiniteDimensional k L] (g : LieSuperalgebraB k L)

/-- Value. The square root of the Duflo function has constant term one and no linear term. -/
theorem dufloSqrt_one_and_ι (x : L) :
    dufloSqrt g 1 = 1 ∧ dufloSqrt g (SuperSymmetricAlgebra.ι g x) = 0 :=
  ⟨dufloSqrt_one g, dufloSqrt_ι x⟩

/-- Value. The quadratic term of the square root of the Duflo function is
`(1/48) str ((ad x)²)`: polarized at two homogeneous elements it is
`(1/48) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`. -/
theorem dufloSqrt_ι_mul_ι_eq {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (1 / 48 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x)) :=
  dufloSqrt_ι_mul_ι hx hy

/-- Value. The Duflo–Kirillov map sends the unit to the unit and is the canonical map on `g`. -/
theorem dufloKirillov_one_and_ι (x : L) :
    dufloKirillov g 1 = 1 ∧
      dufloKirillov g (SuperSymmetricAlgebra.ι g x) = UniversalEnveloping.ι g x :=
  ⟨dufloKirillov_one g, dufloKirillov_ι x⟩

/-- Value. On a product of two homogeneous elements of `g` the Duflo–Kirillov map is the
symmetrized product plus the constant `(1/48) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`. -/
theorem dufloKirillov_ι_mul_ι_eq {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    dufloKirillov g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (2 : k)⁻¹ • (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y +
        (-1 : k) ^ (i.val * j.val) • (UniversalEnveloping.ι g y * UniversalEnveloping.ι g x)) +
      ((1 / 48 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x))) •
          (1 : UniversalEnveloping g) :=
  dufloKirillov_ι_mul_ι hx hy

/-- Value. At an even `x` the square root of the Duflo function has no cubic term, and its
quartic term is that of the exponential of `(1/48) str ((ad x)²) - (1/5760) str ((ad x)⁴) + ⋯`:
it pairs with `x⁴` to `4! (-(1/5760) str ((ad x)⁴) + (1/2) ((1/48) str ((ad x)²))²)`. -/
theorem dufloSqrt_ι_pow_three_and_four {x : L} (hx : x ∈ g.part 0) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 3) = 0 ∧
      dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 4) =
        -(1 / 240 : k) * g.supertrace (g.bracket x ^ 4) +
          (1 / 192 : k) * g.supertrace (g.bracket x ^ 2) ^ 2 :=
  ⟨dufloSqrt_ι_pow_three hx, dufloSqrt_ι_pow_four_eq hx⟩

/-- Value. When the bracket of `g` is zero, the square root of the Duflo function is the constant
power series one, the counit of `S(g)`, and the Duflo–Kirillov map is the symmetrization map. -/
theorem dufloSqrt_and_dufloKirillov_of_zero_bracket (hg : g.bracket = 0) :
    dufloSqrt g = (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap ∧
      dufloKirillov g = symmetrization g :=
  ⟨dufloSqrt_of_bracket_eq_zero hg, dufloKirillov_of_bracket_eq_zero hg⟩

/-- Property. The Duflo–Kirillov map `S(g) → U(g)` is the operator `∂_{j^(1/2)}` on the symmetric
algebra, to which other authors give the same name, followed by the symmetrization map. -/
theorem dufloKirillov_eq_symmetrization_comp_dufloOperator :
    dufloKirillov g = symmetrization g ∘ₗ dufloOperator g :=
  rfl

/-- Property. The two maps carry the same information: when `g` embeds in `U(g)`, the operator
`∂_{j^(1/2)}` is the only linear map `D` of the symmetric algebra to itself such that `D`
followed by the symmetrization map is the Duflo–Kirillov map `S(g) → U(g)`. -/
theorem symmetrization_comp_eq_dufloKirillov_iff
    (hι : Function.Injective (UniversalEnveloping.ι g))
    (D : SuperSymmetricAlgebra g →ₗ[k] SuperSymmetricAlgebra g) :
    symmetrization g ∘ₗ D = dufloKirillov g ↔ D = dufloOperator g := by
  refine ⟨fun h => LinearMap.ext fun u => ?_, fun h => by rw [h]; rfl⟩
  exact PBW.symmetrization_injective_of_ι g hι (LinearMap.congr_fun h u)

end Field

/-! ### The line -/

/-- Value. On the line, whose symmetric algebra is the polynomial algebra in one variable `x`,
the operator of the coordinate form is `d/dx`: it sends `x²` to `2 x`. -/
theorem evenLine_diffOp_sq :
    diffOp evenLine (SuperSymmetricAlgebra.linearPart evenLine)
        (SuperSymmetricAlgebra.ι evenLine 1 * SuperSymmetricAlgebra.ι evenLine 1) =
      (2 : ℚ) • SuperSymmetricAlgebra.ι evenLine 1 := by
  have h := diffOp_linearForm_ι_mul_ι evenLine LinearMap.id (mem_evenLine_part_zero 1)
    (mem_evenLine_part_zero 1)
  rw [LinearMap.id_comp, ZMod.val_zero, zero_mul, pow_zero, one_smul, LinearMap.id_apply,
    one_smul, ← two_smul ℚ] at h
  exact h

/-! ### The odd plane -/

/-- Value. On the odd plane the operator of the first coordinate form sends `e₁ e₂` to `e₂`:
the form is paired with the first factor. -/
theorem oddPlane_diffOp_ι_mul_ι :
    diffOp oddPlane (LinearMap.fst ℚ ℚ ℚ ∘ₗ SuperSymmetricAlgebra.linearPart oddPlane)
        (SuperSymmetricAlgebra.ι oddPlane (1, 0) * SuperSymmetricAlgebra.ι oddPlane (0, 1)) =
      SuperSymmetricAlgebra.ι oddPlane (0, 1) := by
  rw [diffOp_linearForm_ι_mul_ι oddPlane _ (mem_oddPlane_part_one _) (mem_oddPlane_part_one _)]
  simp

/-- Example. On the odd plane, where the bracket is zero, the Duflo–Kirillov map is the
symmetrization map. -/
theorem oddPlane_dufloKirillov_eq_symmetrization :
    dufloKirillov oddPlane = symmetrization oddPlane :=
  dufloKirillov_of_bracket_eq_zero oddPlane_bracket

/-! ### The twisted super line -/

/-- Value. On the twisted super line, with even basis vector `h`, odd basis vector `q` and
`[h, q] = q`, the quadratic term of the square root of the Duflo function at even elements is
`(1/48) str ((ad x)²) = -x₁² / 48`: the odd direction enters the supertrace with a minus sign.
Polarized at `x = a h`, `y = c h` it is `-a c / 24`. -/
theorem twistedSuperLine_dufloSqrt_ι_mul_ι (a c : ℚ) :
    dufloSqrt twistedSuperLine
        (SuperSymmetricAlgebra.ι twistedSuperLine (a, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (c, 0)) = -(a * c) / 24 := by
  rw [dufloSqrt_ι_mul_ι (mem_twistedSuperLine_part_zero.2 rfl)
    (mem_twistedSuperLine_part_zero.2 rfl), ZMod.val_zero, zero_mul, pow_zero, one_smul, map_add,
    twistedSuperLine_supertrace_bracket_mul_bracket,
    twistedSuperLine_supertrace_bracket_mul_bracket]
  ring

/-- Value. On the twisted super line the square root of the Duflo function pairs with `h²` to
`-1/24`. -/
theorem twistedSuperLine_dufloSqrt_sq :
    dufloSqrt twistedSuperLine
        (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0)) = -1 / 24 := by
  rw [twistedSuperLine_dufloSqrt_ι_mul_ι]
  norm_num

/-- Value. On the twisted super line, where `(ad h)ⁿ` has supertrace `-1` for `n ≥ 2`, the term of
degree six of the square root of the Duflo function at `h` involves the cube of the logarithm: the
series pairs with `h⁶` to `-1/504 - 1/384 - 5/4608 = -61/10752`. -/
theorem twistedSuperLine_dufloSqrt_pow_six :
    dufloSqrt twistedSuperLine (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) ^ 6) =
      -61 / 10752 := by
  have hx : ((1, 0) : ℚ × ℚ) ∈
      (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl).part 0 :=
    mem_twistedSuperLine_part_zero.2 rfl
  have had : ∀ n : ℕ, twistedSuperLine.supertrace (twistedSuperLine.bracket (1, 0) ^ (n + 2)) =
      -1 := by
    have hid : twistedSuperLine.bracket (1, 0) * twistedSuperLine.bracket (1, 0) =
        twistedSuperLine.bracket (1, 0) := by
      refine LinearMap.ext fun v => ?_
      simp [twistedSuperLine_bracket]
    have hpow : ∀ n : ℕ, twistedSuperLine.bracket (1, 0) ^ (n + 2) =
        twistedSuperLine.bracket (1, 0) * twistedSuperLine.bracket (1, 0) := by
      intro n
      induction n with
      | zero => exact pow_two _
      | succ n ih => rw [show n + 1 + 2 = n + 2 + 1 from rfl, pow_succ, ih, hid, hid]
    intro n
    rw [hpow, twistedSuperLine_supertrace_bracket_mul_bracket]
    norm_num
  have h1 : dufloLog twistedSuperLine
      (1 : UniversalEnveloping
        (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl)) = 0 :=
    dufloLog_one twistedSuperLine
  have hι : dufloLog twistedSuperLine (UniversalEnveloping.ι
      (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl) (1, 0)) = 0 :=
    dufloLog_ι _
  have hLog : ∀ n : ℕ, dufloLog twistedSuperLine
      (UniversalEnveloping.ι
        (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl) (1, 0) ^ n) =
      (modifiedBernoulli n : ℚ) *
        (n.factorial * twistedSuperLine.supertrace (twistedSuperLine.bracket (1, 0) ^ n)) :=
    fun n => dufloLog_ι_pow (mem_twistedSuperLine_part_zero.2 rfl) n
  have h3 : ∀ n : ℕ, convPow (LieSuperalgebraB.abelian twistedSuperLine.part
      twistedSuperLine.isCompl) (dufloLog twistedSuperLine) 3 (UniversalEnveloping.ι
        (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl) (1, 0) ^ n) =
      ∑ i ∈ Finset.range (n + 1), n.choose i • (dufloLog twistedSuperLine (UniversalEnveloping.ι
        (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl) (1, 0) ^ i) *
        convPow (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl)
          (dufloLog twistedSuperLine) 2 (UniversalEnveloping.ι
            (LieSuperalgebraB.abelian twistedSuperLine.part twistedSuperLine.isCompl)
              (1, 0) ^ (n - i))) := fun n => by
    rw [convPow_succ, convolve_ι_pow _ _ hx]
  rw [dufloSqrt_ι_pow, ← Nat.range_succ_eq_Iic]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [convPow_zero_ι_pow _ _ 5, convPow_one_ι_pow hx, convPow_two_ι_pow hx,
    convPow_ι_pow_of_lt h1 hx hι (show 6 < 2 * 4 by norm_num),
    convPow_ι_pow_of_lt h1 hx hι (show 6 < 2 * 5 by norm_num),
    convPow_ι_pow_of_lt h1 hx hι (show 6 < 2 * 6 by norm_num)]
  erw [h3]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, convPow_two_ι_pow hx, hLog,
    had 0, had 1, had 2, had 3, had 4, modifiedBernoulli_zero, modifiedBernoulli_one,
    modifiedBernoulli_two, modifiedBernoulli_four, modifiedBernoulli_six,
    modifiedBernoulli_of_odd, Nat.factorial, Nat.odd_iff]

/-- Value. On the twisted super line the Duflo–Kirillov map sends `h²` to `h² - 1/24`. -/
theorem twistedSuperLine_dufloKirillov_sq :
    dufloKirillov twistedSuperLine
        (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0)) =
      UniversalEnveloping.ι twistedSuperLine (1, 0) *
          UniversalEnveloping.ι twistedSuperLine (1, 0) -
        (1 / 24 : ℚ) • (1 : UniversalEnveloping twistedSuperLine) := by
  have hh : ((1, 0) : ℚ × ℚ) ∈ twistedSuperLine.part 0 := mem_twistedSuperLine_part_zero.2 rfl
  rw [dufloKirillov_ι_mul_ι hh hh, ZMod.val_zero, zero_mul, pow_zero, one_smul, one_smul, map_add,
    twistedSuperLine_supertrace_bracket_mul_bracket, ← two_smul ℚ, smul_smul, sub_eq_add_neg,
    ← neg_smul]
  norm_num

/-! ### The rotation algebra -/

/-- Value. On the rotation algebra the square root of the Duflo function has constant term
one. -/
theorem rotation_dufloSqrt_one : dufloSqrt rotation 1 = 1 :=
  dufloSqrt_one rotation

/-- Value. On the rotation algebra the quadratic term of the square root of the Duflo function
is `x ↦ -(x · x) / 24`, the quadratic term of `sin (|x| / 2) / (|x| / 2)`: polarized at `x`, `y`
it is `-(x · y) / 12`. -/
theorem rotation_dufloSqrt_ι_mul_ι (x y : Fin 3 → ℚ) :
    dufloSqrt rotation
        (SuperSymmetricAlgebra.ι rotation x * SuperSymmetricAlgebra.ι rotation y) =
      -(x ⬝ᵥ y) / 12 := by
  rw [dufloSqrt_ι_mul_ι (mem_evenPart_zero x) (mem_evenPart_zero y), ZMod.val_zero, zero_mul,
    pow_zero, one_smul, map_add, rotation_supertrace_bracket_mul_bracket,
    rotation_supertrace_bracket_mul_bracket, dotProduct_comm y x]
  ring

/-- Value. On the rotation algebra the square root of the Duflo function pairs with the square
of the second basis vector to `-1/12`. -/
theorem rotation_dufloSqrt_sq :
    dufloSqrt rotation
        (SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) = -1 / 12 := by
  rw [rotation_dufloSqrt_ι_mul_ι]
  simp

/-- Value. On the rotation algebra the square root of the Duflo function pairs with `x⁴` to
`(x · x)² / 80`, the fourth derivative at zero of `t ↦ sin (t |x| / 2) / (t |x| / 2)`, whose
quartic term is `t⁴ |x|⁴ / 1920`. -/
theorem rotation_dufloSqrt_pow_four (x : Fin 3 → ℚ) :
    dufloSqrt rotation (SuperSymmetricAlgebra.ι rotation x ^ 4) = (x ⬝ᵥ x) ^ 2 / 80 := by
  rw [dufloSqrt_ι_pow_four_eq (mem_evenPart_zero x), rotation_supertrace_bracket_pow_four,
    pow_two (rotation.bracket x), rotation_supertrace_bracket_mul_bracket]
  ring

/-- Value. On the rotation algebra the Duflo–Kirillov map sends `x y` to
`(x y + y x) / 2 - (x · y) / 12`. -/
theorem rotation_dufloKirillov_ι_mul_ι (x y : Fin 3 → ℚ) :
    dufloKirillov rotation
        (SuperSymmetricAlgebra.ι rotation x * SuperSymmetricAlgebra.ι rotation y) =
      (2 : ℚ)⁻¹ • (UniversalEnveloping.ι rotation x * UniversalEnveloping.ι rotation y +
        UniversalEnveloping.ι rotation y * UniversalEnveloping.ι rotation x) +
      (-(x ⬝ᵥ y) / 12) • (1 : UniversalEnveloping rotation) := by
  rw [dufloKirillov_ι_mul_ι (mem_evenPart_zero x) (mem_evenPart_zero y), ZMod.val_zero, zero_mul,
    pow_zero, one_smul, one_smul, map_add, rotation_supertrace_bracket_mul_bracket,
    rotation_supertrace_bracket_mul_bracket, dotProduct_comm y x]
  congr 2
  ring

/-- Value. On the rotation algebra the Duflo–Kirillov map sends the square of the second basis
vector to its square in the enveloping algebra minus `1/12`. -/
theorem rotation_dufloKirillov_sq :
    dufloKirillov rotation
        (SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) =
      UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] -
        (1 / 12 : ℚ) • (1 : UniversalEnveloping rotation) := by
  rw [rotation_dufloKirillov_ι_mul_ι, ← two_smul ℚ, smul_smul, sub_eq_add_neg, ← neg_smul]
  simp [dotProduct, Fin.sum_univ_three]
  norm_num

/-- Value. On the rotation algebra the Duflo–Kirillov map sends the Casimir element
`e₀² + e₁² + e₂²` of the symmetric algebra to the Casimir element of the enveloping algebra
minus `1/4`. -/
theorem rotation_dufloKirillov_casimir :
    dufloKirillov rotation
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] -
        (1 / 4 : ℚ) • (1 : UniversalEnveloping rotation) := by
  rw [map_add, map_add, rotation_dufloKirillov_ι_mul_ι, rotation_dufloKirillov_ι_mul_ι,
    rotation_dufloKirillov_ι_mul_ι]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, mul_one, add_zero,
    zero_add]
  module

/-- Value. On the rotation algebra the Duflo–Kirillov map sends `x⁴` to
`x⁴ - ((x · x) / 2) x² + (x · x)² / 80`. -/
theorem rotation_dufloKirillov_pow_four (x : Fin 3 → ℚ) :
    dufloKirillov rotation (SuperSymmetricAlgebra.ι rotation x ^ 4) =
      UniversalEnveloping.ι rotation x ^ 4 -
        ((x ⬝ᵥ x) / 2) • UniversalEnveloping.ι rotation x ^ 2 +
        ((x ⬝ᵥ x) ^ 2 / 80) • (1 : UniversalEnveloping rotation) := by
  rw [dufloKirillov_ι_pow_four (mem_evenPart_zero x), rotation_dufloSqrt_pow_four,
    dufloSqrt_ι_pow_two (mem_evenPart_zero x), pow_two (rotation.bracket x),
    rotation_supertrace_bracket_mul_bracket, sub_eq_add_neg, ← neg_smul]
  congr 3
  ring

/-- Example. On the rotation algebra the Duflo–Kirillov map is multiplicative on the square of
the Casimir element `C = e₀² + e₁² + e₂²`, an invariant of degree four:
`DK (C²) = DK (C)²`. -/
theorem rotation_dufloKirillov_casimir_mul_self :
    dufloKirillov rotation
        ((SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1])) =
      dufloKirillov rotation
          (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
              SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
              SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        dufloKirillov rotation
          (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
              SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
              SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) := by
  obtain ⟨hab, hbc, hca⟩ := rotation_ι_mul_ι_basis
  have h6 := congrArg (dufloKirillov rotation) rotation_casimir_sq_eq
  simp only [(dufloKirillov rotation).map_add, (dufloKirillov rotation).map_smul,
    rotation_dufloKirillov_pow_four] at h6
  have d0 : ![(1 : ℚ), 0, 0] ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have d1 : ![(0 : ℚ), 1, 0] ⬝ᵥ ![0, 1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have d2 : ![(0 : ℚ), 0, 1] ⬝ᵥ ![0, 0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have p01 : (![(1 : ℚ), 0, 0] + ![0, 1, 0]) ⬝ᵥ (![1, 0, 0] + ![0, 1, 0]) = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have m01 : (![(1 : ℚ), 0, 0] - ![0, 1, 0]) ⬝ᵥ (![1, 0, 0] - ![0, 1, 0]) = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have p12 : (![(0 : ℚ), 1, 0] + ![0, 0, 1]) ⬝ᵥ (![0, 1, 0] + ![0, 0, 1]) = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have m12 : (![(0 : ℚ), 1, 0] - ![0, 0, 1]) ⬝ᵥ (![0, 1, 0] - ![0, 0, 1]) = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have p20 : (![(0 : ℚ), 0, 1] + ![1, 0, 0]) ⬝ᵥ (![0, 0, 1] + ![1, 0, 0]) = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  have m20 : (![(0 : ℚ), 0, 1] - ![1, 0, 0]) ⬝ᵥ (![0, 0, 1] - ![1, 0, 0]) = 2 := by
    simp [dotProduct, Fin.sum_univ_three]; norm_num
  rw [d0, d1, d2, p01, m01, p12, m12, p20, m20] at h6
  simp only [map_add, map_sub] at h6
  rw [rotation_dufloKirillov_casimir]
  apply smul_right_injective _ (show (6 : ℚ) ≠ 0 by norm_num)
  change (6 : ℚ) • _ = (6 : ℚ) • _
  rw [h6]
  generalize UniversalEnveloping.ι rotation ![1, 0, 0] = a at hab hbc hca ⊢
  generalize UniversalEnveloping.ι rotation ![0, 1, 0] = b at hab hbc hca ⊢
  generalize UniversalEnveloping.ι rotation ![0, 0, 1] = c at hab hbc hca ⊢
  have h1 := sum_pow_four_of_rotation_relations a b c hab hbc hca
  have s1 := add_sq_add_sub_sq a b
  have s2 := add_sq_add_sub_sq b c
  have s3 := add_sq_add_sub_sq c a
  have e : (2 : ℚ) • (a ^ 4 - (1 / 2 : ℚ) • a ^ 2 +
        ((1 : ℚ) ^ 2 / 80) • (1 : UniversalEnveloping rotation) +
            (b ^ 4 - (1 / 2 : ℚ) • b ^ 2 + ((1 : ℚ) ^ 2 / 80) • 1) +
          (c ^ 4 - (1 / 2 : ℚ) • c ^ 2 + ((1 : ℚ) ^ 2 / 80) • 1)) +
      ((a + b) ^ 4 - (2 / 2 : ℚ) • (a + b) ^ 2 + ((2 : ℚ) ^ 2 / 80) • 1 +
            ((a - b) ^ 4 - (2 / 2 : ℚ) • (a - b) ^ 2 + ((2 : ℚ) ^ 2 / 80) • 1) +
          ((b + c) ^ 4 - (2 / 2 : ℚ) • (b + c) ^ 2 + ((2 : ℚ) ^ 2 / 80) • 1 +
            ((b - c) ^ 4 - (2 / 2 : ℚ) • (b - c) ^ 2 + ((2 : ℚ) ^ 2 / 80) • 1)) +
        ((c + a) ^ 4 - (2 / 2 : ℚ) • (c + a) ^ 2 + ((2 : ℚ) ^ 2 / 80) • 1 +
          ((c - a) ^ 4 - (2 / 2 : ℚ) • (c - a) ^ 2 + ((2 : ℚ) ^ 2 / 80) • 1))) =
      ((2 : ℚ) • (a ^ 4 + b ^ 4 + c ^ 4) +
        ((a + b) ^ 4 + (a - b) ^ 4 + ((b + c) ^ 4 + (b - c) ^ 4) +
          ((c + a) ^ 4 + (c - a) ^ 4))) -
        ((a ^ 2 + b ^ 2 + c ^ 2) + ((a + b) ^ 2 + (a - b) ^ 2) + ((b + c) ^ 2 + (b - c) ^ 2) +
          ((c + a) ^ 2 + (c - a) ^ 2)) + (3 / 8 : ℚ) • 1 := by
    module
  rw [e, h1, s1, s2, s3]
  simp only [pow_two, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_add,
    add_mul]
  module

/-- Non-example. On the rotation algebra the Duflo–Kirillov map is not the symmetrization map:
they differ on the square of a basis vector. -/
theorem rotation_dufloKirillov_ne_symmetrization :
    dufloKirillov rotation ≠ symmetrization rotation := by
  intro h
  have h1 := rotation_dufloKirillov_sq
  rw [h, symmetrization_ι_mul_ι (mem_evenPart_zero _) (mem_evenPart_zero _), ZMod.val_zero,
    zero_mul, pow_zero, one_smul] at h1
  have h2 := congrArg (counit rotation) h1
  simp [counit_ι] at h2

end LieSuper.DufloSanity
