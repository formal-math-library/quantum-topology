import Canon.NumberTheory.NumberField.RingOfIntegers.Basic
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

open Polynomial NumberField

namespace NumberField.Sanity

/-- `√2` is an algebraic number, a root of `X² − 2 ∈ ℚ[X]`.
Catalogue: nt-def-algebraic-number. -/
theorem isAlgebraic_sqrt_two : IsAlgebraic ℚ (Real.sqrt 2) :=
  ⟨X ^ 2 - C 2, X_pow_sub_C_ne_zero two_pos 2, by simp⟩

/-- Every integer is an algebraic integer, and `1/2 ∈ ℚ` is not.
Catalogue: nt-def-algebraic-integer. -/
theorem isIntegral_intCast_and_not_half :
    (∀ n : ℤ, IsIntegral ℤ (n : ℚ)) ∧ ¬ IsIntegral ℤ (1 / 2 : ℚ) := by
  refine ⟨fun n => by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℚ n)), ?_⟩
  intro h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  have hy' : (y : ℚ) = 1 / 2 := by simpa using hy
  have h2 : ((2 * y : ℤ) : ℚ) = 1 := by push_cast; rw [hy']; norm_num
  have : 2 * y = 1 := by exact_mod_cast h2
  omega

/-- The ring of integers of `ℚ` is `ℤ`: its image in `ℚ` is the image of `ℤ`.
Catalogue: nt-def-ring-of-integers. -/
theorem range_ringOfIntegers_rat :
    Set.range (algebraMap (𝓞 ℚ) ℚ) = Set.range (algebraMap ℤ ℚ) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨Rat.ringOfIntegersEquiv z, ?_⟩
    simp only [algebraMap_int_eq, eq_intCast]
    exact Rat.ringOfIntegersEquiv_apply_coe z
  · rintro ⟨n, rfl⟩
    exact ⟨algebraMap ℤ (𝓞 ℚ) n, (IsScalarTower.algebraMap_apply ℤ (𝓞 ℚ) ℚ n).symm⟩

/-- `μ(ℚ) = {±1}`, a group of order `2`.
Catalogue: nt-def-roots-of-unity-in-a-number-field. -/
theorem torsionOrder_rat : Units.torsionOrder ℚ = 2 :=
  Units.torsionOrder_eq_two_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one)

/-- Mathlib's field norm on a quadratic algebra `ℚ[ω]`, `ω² = a + bω`, is its explicit norm
`x² + bxy − ay²` (helper: a Mathlib fact, mentions nothing of the module). -/
theorem algebraNorm_eq_norm {a b : ℚ} (z : QuadraticAlgebra ℚ a b) :
    Algebra.norm ℚ z = z.norm := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl

/-- `Nm_{ℚ(√−5)/ℚ}(1 + √−5) = 1² + 5·1² = 6`.
Catalogue: nt-def-field-norm. -/
theorem norm_one_add_sqrt_neg_five :
    Algebra.norm ℚ (⟨1, 1⟩ : QuadraticAlgebra ℚ (-5) 0) = 6 := by
  rw [algebraNorm_eq_norm, QuadraticAlgebra.norm_def]
  norm_num

/-- `disc(X² + aX + b) = a² − 4b`.
Catalogue: nt-def-discriminant-of-a-polynomial. -/
theorem discr_X_sq_add {R : Type*} [CommRing R] [Nontrivial R] (a b : R) :
    (X ^ 2 + C a * X + C b).discr = a ^ 2 - 4 * b := by
  rw [discr_of_degree_eq_two (by compute_degree!)]
  simp [coeff_X, coeff_C, coeff_X_pow]

/-- The complex conjugates of a rational number `a` are `{a}` (in particular `1/2`, which is not
an algebraic integer, has one conjugate).
Catalogue: nt-def-algebraic-number. -/
theorem complexConjugates_rat (a : ℚ) : complexConjugates a = {(a : ℂ)} := by
  ext z
  simp [complexConjugates, minpoly.eq_X_sub_C', mem_rootSet, sub_eq_zero, X_ne_C]

/-- An algebraic complex number is among its own complex conjugates.
Catalogue: nt-def-algebraic-number. -/
theorem self_mem_complexConjugates (x : ℂ) (hx : IsIntegral ℚ x) :
    x ∈ complexConjugates x := by
  rw [complexConjugates, mem_rootSet]
  exact ⟨minpoly.ne_zero hx, minpoly.aeval ℚ x⟩

/-- For `d = −5 ≡ 3 mod 4`: `q_K(x, y) = Nm_{K/ℚ}(x + y√−5) = x² + 5y²`.
Catalogue: nt-con-norm-form-of-a-quadratic-field. -/
theorem quadraticNormForm_neg_five (x y : ℤ) :
    ((quadraticNormForm (-5) ![x, y] : ℤ) : ℚ) =
      Algebra.norm ℚ ((x : QuadraticAlgebra ℚ (-5) 0) + (y : ℚ) • ⟨0, 1⟩) := by
  rw [algebraNorm_eq_norm, QuadraticAlgebra.norm_def]
  simp [quadraticNormForm, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  ring

/-- For `d = −3 ≡ 1 mod 4`: `q_K(x, y) = Nm_{K/ℚ}(x + y(1 + √−3)/2) = x² + xy + y²`.
Catalogue: nt-con-norm-form-of-a-quadratic-field. -/
theorem quadraticNormForm_neg_three (x y : ℤ) :
    ((quadraticNormForm (-3) ![x, y] : ℤ) : ℚ) =
      Algebra.norm ℚ ((x : QuadraticAlgebra ℚ (-3) 0) + (y : ℚ) • ⟨1 / 2, 1 / 2⟩) := by
  rw [algebraNorm_eq_norm, QuadraticAlgebra.norm_def]
  simp [quadraticNormForm, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  ring

/-- The discriminant `B² − 4AC` of `q_K = AX² + BXY + CY²` is `d` if `d ≡ 1 mod 4` and `4d`
otherwise, i.e. `d_K` (for every `d`, read off from the values `q(1,0) = A`, `q(0,1) = C`,
`q(1,1) = A + B + C`).
Catalogue: nt-con-norm-form-of-a-quadratic-field. -/
theorem quadraticNormForm_discr (d : ℤ) :
    (quadraticNormForm d ![1, 1] - quadraticNormForm d ![1, 0] - quadraticNormForm d ![0, 1]) ^ 2
      - 4 * quadraticNormForm d ![1, 0] * quadraticNormForm d ![0, 1] =
      if d % 4 = 1 then d else 4 * d := by
  unfold quadraticNormForm
  split_ifs with h
  all_goals simp
  all_goals (try ring_nf)
  all_goals omega

/-- Degenerate case `K = ℚ`: `{1}` is an integral basis.
Catalogue: nt-def-integral-basis. -/
theorem isIntegralBasis_one_rat : IsIntegralBasis (fun _ : Fin 1 => (1 : ℚ)) :=
  ⟨(Module.Basis.singleton (Fin 1) ℤ).map Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv.symm,
    fun i => by simp⟩

/-- Non-instance: `{2}` is a `ℚ`-basis of `ℚ` by algebraic integers, but not an integral basis.
Catalogue: nt-def-integral-basis. -/
theorem not_isIntegralBasis_two_rat : ¬ IsIntegralBasis (fun _ : Fin 1 => (2 : ℚ)) := by
  rintro ⟨B, hB⟩
  have h := congrArg (algebraMap (𝓞 ℚ) ℚ) (B.sum_repr 1)
  have hB0 : algebraMap (𝓞 ℚ) ℚ (B 0) = 2 := hB 0
  rw [Fin.sum_univ_one, map_zsmul, map_one (algebraMap (𝓞 ℚ) ℚ), hB0, zsmul_eq_mul] at h
  have : B.repr 1 0 * 2 = 1 := by exact_mod_cast h
  omega

variable {K : Type*} [Field K] [NumberField K]

/-- Test (power bases): in a cyclotomic field, the powers `1, ζ, …, ζ^{φ(n)−1}` of a primitive
`n`-th root of unity form an integral basis.
Catalogue: nt-def-integral-basis. -/
theorem isIntegralBasis_pow_zeta {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    IsIntegralBasis (fun i : Fin hζ.integralPowerBasis.dim => ζ ^ (i : ℕ)) :=
  ⟨hζ.integralPowerBasis.basis, fun i => by
    simp [PowerBasis.coe_basis]
    rfl⟩

/-- Degenerate case: `ℚ` is monogenic, `𝓞 ℚ = ℤ[1]`.
Catalogue: nt-def-monogenic-number-field. -/
theorem isMonogenic_rat : IsMonogenic ℚ := by
  refine ⟨1, eq_top_iff.2 fun x _ => ?_⟩
  have hx : ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) = x := by
    rw [← map_intCast Rat.ringOfIntegersEquiv.symm, Int.cast_id, RingEquiv.symm_apply_apply]
  rw [← hx]
  exact intCast_mem _ _

/-- Cyclotomic fields are monogenic (`𝓞 K = ℤ[ζ]`); for `φ(n) ≥ 2` the ring of integers
is not the `ℤ`-span of one element.
Catalogue: nt-def-monogenic-number-field. -/
theorem isMonogenic_of_isCyclotomicExtension (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] : IsMonogenic K :=
  ⟨_, (IsCyclotomicExtension.zeta_spec (n := n) (A := ℚ) (B := K)).integralPowerBasis
    |>.adjoin_gen_eq_top⟩

/-- Characterisation: `K` is monogenic iff `𝓞 K` has a power basis over `ℤ`.
Catalogue: nt-def-monogenic-number-field. -/
theorem isMonogenic_iff_powerBasis : IsMonogenic K ↔ Nonempty (PowerBasis ℤ (𝓞 K)) := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨(Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral α)).map
      ((Subalgebra.equivOfEq _ _ hα).trans Subalgebra.topEquiv)⟩
  · rintro ⟨pb⟩
    exact ⟨pb.gen, pb.adjoin_gen_eq_top⟩

/-- `ℤ[2] = ℤ` inside `ℚ`: the equation order is not the field `ℚ(α)`.
Catalogue: nt-con-equation-order. -/
theorem equationOrder_two_rat :
    (equationOrder (2 : ℚ) : Set ℚ) = Set.range ((↑) : ℤ → ℚ) := by
  have h : Algebra.adjoin ℤ {(2 : ℚ)} = ⊥ :=
    le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.2 (Algebra.mem_bot.2 ⟨2, by simp⟩)))
      bot_le
  ext x
  simp [equationOrder, h]

/-- In a cyclotomic field, every algebraic integer is an integer polynomial in a primitive root
of unity `ζ`: `𝓞 K ⊆ ℤ[ζ]`, so the equation order of `ζ` is the maximal order.
Catalogue: nt-con-equation-order. -/
theorem coe_mem_equationOrder_zeta {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (x : 𝓞 K) : (x : K) ∈ equationOrder ζ := by
  have hx : x ∈ Algebra.adjoin ℤ {hζ.integralPowerBasis.gen} := by
    rw [hζ.integralPowerBasis.adjoin_gen_eq_top]; exact Algebra.mem_top
  have hg : algebraMap (𝓞 K) K hζ.integralPowerBasis.gen = ζ := by
    rw [IsPrimitiveRoot.integralPowerBasis_gen]; rfl
  have := (Subalgebra.mem_map (f := IsScalarTower.toAlgHom ℤ (𝓞 K) K)).2 ⟨x, hx, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, IsScalarTower.toAlgHom_apply,
    IsScalarTower.toAlgHom_apply, hg] at this
  exact this

omit [NumberField K] in
/-- `ℤ[α] ⊆ 𝓞 K` iff `α` is integral: every element of the equation order of `α` is an algebraic
integer exactly when `α` is.
Catalogue: nt-con-equation-order. -/
theorem forall_isIntegral_mem_equationOrder_iff (α : K) :
    (∀ β ∈ equationOrder α, IsIntegral ℤ β) ↔ IsIntegral ℤ α :=
  ⟨fun h => h α (Algebra.subset_adjoin rfl), fun hα _ hβ => adjoin_le_integralClosure hα hβ⟩

/-- In `ℚ` (degree `1`, lattice `M = ℤ`) the generalised equation order of every `α` is `ℤ`; in
particular for `α = 1/2` it is `ℤ`, not `ℤ[1/2]`.
Catalogue: nt-con-generalized-equation-order. -/
theorem generalizedEquationOrder_rat (α : ℚ) :
    (generalizedEquationOrder α : Set ℚ) = Set.range ((↑) : ℤ → ℚ) := by
  have hS : (Set.range fun i : Fin (Module.finrank ℚ ℚ) => α ^ (i : ℕ)) = {1} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : (i : ℕ) = 0 := by
        have h1 : Module.finrank ℚ ℚ = 1 := by rw [Module.finrank_self]
        have := i.2; omega
      rw [hi, pow_zero]
    · rintro rfl
      exact ⟨⟨0, by rw [Module.finrank_self]; omega⟩, pow_zero α⟩
  ext β
  simp only [SetLike.mem_coe, mem_generalizedEquationOrder, hS, Set.mem_range]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (h 1 (Submodule.mem_span_singleton_self 1))
    exact ⟨y, by simpa using hy⟩
  · rintro ⟨y, rfl⟩ m hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
    exact Submodule.mem_span_singleton.2
      ⟨y * c, by rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring⟩

/-- For an integral `α` the two constructions agree: in `ℚ`, the generalised equation order of
`2` is the equation order `ℤ[2]`.
Catalogue: nt-con-generalized-equation-order. -/
theorem generalizedEquationOrder_two_eq_equationOrder :
    generalizedEquationOrder (2 : ℚ) = equationOrder 2 :=
  SetLike.coe_injective (by rw [generalizedEquationOrder_rat, equationOrder_two_rat])

/-- Degree `2`: in `ℚ(i)`, with `ζ` a primitive `4`th root of unity and `α = ζ/2`, the lattice is
`M = ℤ + ℤ·ζ/2`. Then `2ζ` multiplies `M` into itself (`2ζ·1 = 4·ζ/2`, `2ζ·ζ/2 = −1`), but `ζ`
does not (`ζ·ζ/2 = −1/2 ∉ M`); so the order differs from `ℤ[α] ∋ ζ` and from `𝓞 K ∋ ζ`.
Catalogue: nt-con-generalized-equation-order. -/
theorem generalizedEquationOrder_zeta_div_two [IsCyclotomicExtension {4} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 4) :
    2 * ζ ∈ generalizedEquationOrder (ζ / 2) ∧ ζ ∉ generalizedEquationOrder (ζ / 2) := by
  have hn : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by norm_num : 0 < 4))]
    decide
  have hS : (Set.range fun i : Fin (Module.finrank ℚ K) => (ζ / 2) ^ (i : ℕ)) = {1, ζ / 2} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : (i : ℕ) < 2 := by have := i.2; omega
      interval_cases (i : ℕ) <;> simp
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, pow_zero _⟩
      · exact ⟨⟨1, by omega⟩, pow_one _⟩
  have hζ2 : ζ ^ 2 = -1 := (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  simp only [mem_generalizedEquationOrder, hS]
  constructor
  · intro m hm
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hm
    refine Submodule.mem_span_pair.2 ⟨-b, 4 * a, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (-b : K) * hζ2
  · intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1
      (h (ζ / 2) (Submodule.subset_span (by simp)))
    simp only [zsmul_eq_mul, mul_one] at hab
    have hab' : (2 * a + 1 : K) + b * ζ = 0 := by linear_combination 2 * hab + hζ2
    by_cases hb : b = 0
    · subst hb
      have : ((2 * a + 1 : ℤ) : K) = 0 := by push_cast; simpa using hab'
      have : 2 * a + 1 = 0 := by exact_mod_cast this
      omega
    · have hbK : (b : K) ≠ 0 := by exact_mod_cast hb
      have hz : ζ = algebraMap ℚ K (-(2 * a + 1) / b) := by
        simp only [map_div₀, map_neg, map_add, map_mul, map_intCast, map_ofNat, map_one]
        field_simp
        linear_combination hab'
      have hq : algebraMap ℚ K ((-(2 * a + 1) / b) ^ 2) = algebraMap ℚ K (-1) := by
        rw [map_pow, ← hz, hζ2, map_neg, map_one]
      have := (algebraMap ℚ K).injective hq
      nlinarith [sq_nonneg ((-(2 * a + 1) : ℚ) / b)]

end NumberField.Sanity

namespace Matrix.Sanity

/-- `[[1, 1], [0, 2]]` is in Hermite normal form (upper triangular, `0 ≤ 1 < 2`).
Catalogue: nt-def-hermite-normal-form. -/
theorem isHermiteNormalForm_example :
    (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp +decide

/-- Non-instance: `[[2, 2], [0, 2]]` is not, the entry `2` above the pivot `2` is not reduced.
Catalogue: nt-def-hermite-normal-form. -/
theorem not_isHermiteNormalForm_example :
    ¬ (!![2, 2; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).IsHermiteNormalForm := by
  intro h
  have := (h 0 1).2.2
  simp +decide at this

/-- The Hermite normal form of `M = [[2, 0], [1, 1]]` is `[[1, 1], [0, 2]]`, reached by
`U = [[0, 1], [−1, 2]]` (`det U = 1`, inverse `[[2, −1], [1, 0]]`); `M` itself is lower
triangular and not in Hermite normal form.
Catalogue: nt-def-hermite-normal-form. -/
theorem isHermiteNormalFormOf_example :
    Matrix.IsHermiteNormalFormOf !![1, 1; 0, 2] !![(2 : ℤ), 0; 1, 1] := by
  refine ⟨isHermiteNormalForm_example,
    ⟨!![0, 1; -1, 2], !![2, -1; 1, 0], ?_, ?_⟩, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-instance: `[[2, 0], [0, 1]]` is in Hermite normal form but is not that of the identity;
`U = [[2, 0], [0, 1]]` is not invertible over `ℤ`.
Catalogue: nt-def-hermite-normal-form. -/
theorem not_isHermiteNormalFormOf_two_one :
    ¬ Matrix.IsHermiteNormalFormOf !![(2 : ℤ), 0; 0, 1] 1 := by
  rintro ⟨-, U, hU⟩
  rw [mul_one] at hU
  have h2 := Matrix.isUnits_det_units U
  rw [← hU, Matrix.det_fin_two_of, Int.isUnit_iff] at h2
  omega

end Matrix.Sanity
