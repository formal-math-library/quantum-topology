/-
Tests for the coproduct of the universal enveloping superalgebra.
-/
import Canon.LieSuper.Coproduct
import Canon.Lemmas.LieSuper.Coproduct
import Canon.Lemmas.LieSuper.EnvelopingInduction
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.Lemmas.LieSuper.SymmetricAlgebra

/-!
# Tests for the coproduct of the universal enveloping superalgebra

* Values of the coproduct: `Δ 1 = 1 ⊗ 1`, `Δ x = x ⊗ 1 + 1 ⊗ x`, the coproduct of a product of
  two homogeneous elements with its Koszul sign, and the binomial formula for the powers of an
  even element.
* The coproduct is multiplicative for the graded tensor square, coassociative and cocommutative
  in the graded sense; the counit is a unit on both sides.  For a Lie algebra the coproduct is
  multiplicative for the ordinary tensor square, as in the source.
* For an abelian Lie algebra the coproduct is the coproduct of the symmetric algebra of
  Mathlib.
* Two small cases are computed in coordinates: the polynomial algebra of the line, where the
  square of the generator is not primitive, and the exterior algebra of the odd plane, where the
  coproduct of `e₁ e₂` contains `e₁ ⊗ e₂ - e₂ ⊗ e₁`.
* Values of the counit, of the convolution and of the convolution powers.
-/

namespace LieSuper.CoproductSanity

open scoped TensorProduct

open LieSuper.UniversalEnveloping LieSuperalgebraB.Witness

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- Value. The coproduct of the unit is `1 ⊗ 1`. -/
theorem comul_one_eq :
    comul g 1 = (1 : UniversalEnveloping g) ⊗ₜ[R] (1 : UniversalEnveloping g) :=
  comul_one

/-- Value. The elements of `g` are primitive: `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem comul_ι_eq (x : L) : comul g (ι g x) = ι g x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι g x :=
  comul_ι x

/-- Property. The coproduct is multiplicative, for the product of the graded tensor square of
`U(g)`. -/
theorem of_comul_mul (u v : UniversalEnveloping g) :
    GradedTensorProduct.of R (part g) (part g) (comul g (u * v)) =
      GradedTensorProduct.of R (part g) (part g) (comul g u) *
        GradedTensorProduct.of R (part g) (part g) (comul g v) :=
  comul_mul u v

/-- Value. The coproduct of a product of two even elements `x`, `y` of `g` is
`xy ⊗ 1 + x ⊗ y + y ⊗ x + 1 ⊗ xy`. -/
theorem comul_ι_mul_ι_of_even {x y : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part 0) :
    comul g (ι g x * ι g y) =
      (ι g x * ι g y) ⊗ₜ[R] 1 + ι g x ⊗ₜ[R] ι g y + ι g y ⊗ₜ[R] ι g x +
        1 ⊗ₜ[R] (ι g x * ι g y) := by
  rw [comul_ι_mul_ι hx hy, ZMod.val_zero, mul_zero, pow_zero, one_smul]

/-- Value. The coproduct of a product of two odd elements `x`, `y` of `g` is
`xy ⊗ 1 + x ⊗ y - y ⊗ x + 1 ⊗ xy`: the Koszul sign of moving `y` past `x`. -/
theorem comul_ι_mul_ι_of_odd {x y : L} (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) :
    comul g (ι g x * ι g y) =
      (ι g x * ι g y) ⊗ₜ[R] 1 + ι g x ⊗ₜ[R] ι g y - ι g y ⊗ₜ[R] ι g x +
        1 ⊗ₜ[R] (ι g x * ι g y) := by
  rw [comul_ι_mul_ι hx hy, ZMod.val_one, mul_one, pow_one, neg_one_smul, sub_eq_add_neg]

/-- Property. The coproduct of a power of an even element `x` of `g` is given by the binomial
formula `Δ (xⁿ) = ∑ (n choose k) xᵏ ⊗ xⁿ⁻ᵏ`. -/
theorem comul_ι_pow_eq {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    comul g (ι g x ^ n) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((ι g x ^ k) ⊗ₜ[R] (ι g x ^ (n - k))) :=
  comul_ι_pow hx n

/-- Property. For a Lie algebra, that is, for a purely even Lie superalgebra, the coproduct is
multiplicative for the ordinary product of the tensor square `U(g) ⊗ U(g)`: it is the algebra
map with `Δ x = x ⊗ 1 + 1 ⊗ x`, the coproduct of the universal enveloping algebra of a Lie
algebra. -/
theorem comul_mul_of_purely_even (h0 : g.part 0 = ⊤) (u v : UniversalEnveloping g) :
    comul g (u * v) = comul g u * comul g v :=
  comul_mul_of_even h0 u v

/-- Property. The coproduct of the universal enveloping superalgebra of every Lie superalgebra
is coassociative: `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ` up to the associativity of the tensor
product. -/
theorem coassoc_of_comul (u : UniversalEnveloping g) :
    TensorProduct.assoc R (UniversalEnveloping g) (UniversalEnveloping g) (UniversalEnveloping g)
        (TensorProduct.map (comul g) LinearMap.id (comul g u)) =
      TensorProduct.map LinearMap.id (comul g) (comul g u) :=
  comul_coassoc u

/-- Link. For a purely even `g` over a ring in which `2` is invertible, the enveloping algebra of
the abelian Lie algebra on the module of `g`, which is the symmetric algebra `S(g)`, is the
symmetric algebra of Mathlib, and its coproduct is the coproduct of the bialgebra structure of
Mathlib on the symmetric algebra: the case of the symmetric algebra in the source. -/
theorem exists_algEquiv_symmetricAlgebra_map_comul [Invertible (2 : R)]
    (h : ∀ x : L, x ∈ g.part 0) :
    ∃ e : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl) ≃ₐ[R]
        SymmetricAlgebra R L,
      (∀ x : L, e (ι (LieSuperalgebraB.abelian g.part g.isCompl) x) = SymmetricAlgebra.ι R L x) ∧
        ∀ u : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl),
          TensorProduct.map e.toLinearMap e.toLinearMap
              (comul (LieSuperalgebraB.abelian g.part g.isCompl) u) =
            Coalgebra.comul (R := R) (e u) :=
  ⟨SuperSymmetricAlgebra.equivSymmetricAlgebra h,
    SuperSymmetricAlgebra.equivSymmetricAlgebra_ι h,
    SuperSymmetricAlgebra.map_equivSymmetricAlgebra_comul h⟩

/-- Property. The coproduct is cocommutative in the graded sense: it is fixed by the symmetric
braiding `a ⊗ b ↦ (-1)^(|a| |b|) b ⊗ a` of the graded tensor square. -/
theorem comm_of_comul (u : UniversalEnveloping g) :
    GradedTensorProduct.comm (part g) (part g)
        (GradedTensorProduct.of R (part g) (part g) (comul g u)) =
      GradedTensorProduct.of R (part g) (part g) (comul g u) :=
  comm_comulAlgHom u

/-- Property. The commutator of two even elements of `g` is primitive. -/
theorem comul_commutator_of_even {x y : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part 0) :
    comul g (ι g x * ι g y - ι g y * ι g x) =
      (ι g x * ι g y - ι g y * ι g x) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] (ι g x * ι g y - ι g y * ι g x) := by
  rw [map_sub, comul_ι_mul_ι_of_even g hx hy, comul_ι_mul_ι_of_even g hy hx,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- Property. The counit is a left unit for the coproduct: `∑ ε(u') u'' = u` when
`Δ u = ∑ u' ⊗ u''`. -/
theorem counit_convolve_id_eq (u : UniversalEnveloping g) :
    convolve g (Algebra.linearMap R (UniversalEnveloping g) ∘ₗ (counit g).toLinearMap)
      LinearMap.id u = u :=
  counit_convolve_id u

/-- Property. The counit is a right unit for the coproduct: `∑ u' ε(u'') = u` when
`Δ u = ∑ u' ⊗ u''`. -/
theorem id_convolve_counit_eq (u : UniversalEnveloping g) :
    convolve g LinearMap.id
      (Algebra.linearMap R (UniversalEnveloping g) ∘ₗ (counit g).toLinearMap) u = u :=
  id_convolve_counit u

/-- Value. The counit of the unit is `1`. -/
theorem counit_one_eq : counit g 1 = 1 :=
  map_one _

/-- Value. The counit vanishes on `g`. -/
theorem counit_ι_eq (x : L) : counit g (ι g x) = 0 :=
  counit_ι g x

/-- Value. The counit vanishes on every product with a factor in `g`. -/
theorem counit_ι_mul_eq (x : L) (u : UniversalEnveloping g) : counit g (ι g x * u) = 0 := by
  rw [map_mul, counit_ι, zero_mul]

/-- Value. The convolution of two linear maps at `x ∈ g` is `f x h 1 + f 1 h x`. -/
theorem convolve_ι_eq {A : Type*} [Ring A] [Algebra R A] (f h : UniversalEnveloping g →ₗ[R] A)
    (x : L) : convolve g f h (ι g x) = f (ι g x) * h 1 + f 1 * h (ι g x) :=
  convolve_ι f h x

/-- Value. The zeroth convolution power is the unit of the convolution: the counit followed by
the unit of the algebra. -/
theorem convPow_zero_eq {A : Type*} [Ring A] [Algebra R A] (f : UniversalEnveloping g →ₗ[R] A)
    (u : UniversalEnveloping g) : convPow g f 0 u = algebraMap R A (counit g u) :=
  rfl

/-- Value. The second convolution power of a map `f` that vanishes at the unit sends a product
`x y` of homogeneous elements of `g` to `f x f y + (-1)^(|x| |y|) f y f x`. -/
theorem convPow_two_ι_mul_ι_eq {A : Type*} [Ring A] [Algebra R A]
    {f : UniversalEnveloping g →ₗ[R] A} (h1 : f 1 = 0) {i j : ZMod 2} {x y : L}
    (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    convPow g f 2 (ι g x * ι g y) =
      f (ι g x) * f (ι g y) + (-1 : R) ^ (i.val * j.val) • (f (ι g y) * f (ι g x)) :=
  convPow_two_ι_mul_ι h1 hx hy

end General

/-! ### The line: the polynomial algebra in one variable -/

/-- Value. On the line with generator `x`, the coefficient of `x ⊗ x` in `Δ (x ^ 2)` is `2`. -/
theorem evenLine_comul_sq_coeff :
    TensorProduct.lid ℚ ℚ
      (TensorProduct.map (linearPart evenLine evenLine_bracket)
        (linearPart evenLine evenLine_bracket) (comul evenLine (ι evenLine 1 ^ 2))) = 2 := by
  rw [comul_ι_pow (mem_evenLine_part_zero 1)]
  simp [-nsmul_eq_mul, Finset.sum_range_succ, linearPart_one, linearPart_ι, linearPart_ι_mul_ι,
    pow_two]

/-- Non-example. The square of the generator of the line is not primitive. -/
theorem evenLine_comul_sq_ne :
    comul evenLine (ι evenLine 1 ^ 2) ≠
      (ι evenLine 1 ^ 2) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] (ι evenLine 1 ^ 2) := by
  intro h
  have h2 := evenLine_comul_sq_coeff
  rw [h] at h2
  simp [linearPart_one, linearPart_ι_mul_ι, pow_two] at h2

/-- Value. On the line, the convolution of the projection onto `g` with the counit sends the
generator to `1`. -/
theorem evenLine_convolve_linearPart_counit :
    convolve evenLine (linearPart evenLine evenLine_bracket) (counit evenLine).toLinearMap
      (ι evenLine 1) = 1 := by
  rw [convolve_ι]
  simp [linearPart_one, linearPart_ι]

/-- Value. On the line, the `n`-th convolution power of the projection onto `g` sends the `n`-th
power of the generator to `n!`. -/
theorem evenLine_convPow_linearPart_pow (n : ℕ) :
    convPow evenLine (linearPart evenLine evenLine_bracket) n (ι evenLine 1 ^ n) =
      n.factorial := by
  rw [convPow_ι_pow_self (linearPart_one evenLine_bracket) (mem_evenLine_part_zero 1)
    (linearPart_ι_pow evenLine_bracket 1), linearPart_ι]
  simp

/-! ### The rotation algebra -/

/-- Example. In the enveloping algebra of the rotation algebra, with basis `e₀`, `e₁`, `e₂` and
`[e₀, e₁] = e₂`, the commutator `e₀ e₁ - e₁ e₀` has the coproduct of `e₂`. -/
theorem rotation_comul_commutator :
    comul rotation (ι rotation ![1, 0, 0] * ι rotation ![0, 1, 0] -
        ι rotation ![0, 1, 0] * ι rotation ![1, 0, 0]) =
      ι rotation ![0, 0, 1] ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] ι rotation ![0, 0, 1] := by
  have h := ι_mul_ι (g := rotation) (mem_evenPart_zero ![1, 0, 0]) (mem_evenPart_zero ![0, 1, 0])
  have hb : rotation.bracket ![1, 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
    rw [rotation_bracket, cross_apply]
    simp
  rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, hb] at h
  rw [h, add_sub_cancel_left, comul_ι]

/-! ### The odd plane: the exterior algebra in two variables -/

/-- Value. On the odd plane with basis `e₁`, `e₂`, the coefficient of `e₁ ⊗ e₂` in `Δ (e₁ e₂)`
is `1`. -/
theorem oddPlane_comul_coeff_fst_snd :
    TensorProduct.lid ℚ ℚ
      (TensorProduct.map (LinearMap.fst ℚ ℚ ℚ ∘ₗ linearPart oddPlane oddPlane_bracket)
        (LinearMap.snd ℚ ℚ ℚ ∘ₗ linearPart oddPlane oddPlane_bracket)
        (comul oddPlane (ι oddPlane (1, 0) * ι oddPlane (0, 1)))) = 1 := by
  rw [comul_ι_mul_ι (mem_oddPlane_part_one _) (mem_oddPlane_part_one _)]
  simp [linearPart_one, linearPart_ι, linearPart_ι_mul_ι]

/-- Value. On the odd plane with basis `e₁`, `e₂`, the coefficient of `e₂ ⊗ e₁` in `Δ (e₁ e₂)`
is `-1`: the Koszul sign. -/
theorem oddPlane_comul_coeff_snd_fst :
    TensorProduct.lid ℚ ℚ
      (TensorProduct.map (LinearMap.snd ℚ ℚ ℚ ∘ₗ linearPart oddPlane oddPlane_bracket)
        (LinearMap.fst ℚ ℚ ℚ ∘ₗ linearPart oddPlane oddPlane_bracket)
        (comul oddPlane (ι oddPlane (1, 0) * ι oddPlane (0, 1)))) = -1 := by
  rw [comul_ι_mul_ι (mem_oddPlane_part_one _) (mem_oddPlane_part_one _)]
  simp [linearPart_one, linearPart_ι, linearPart_ι_mul_ι, ZMod.val_one]

end LieSuper.CoproductSanity
