import Canon.LinearAlgebra.SymmetricAlgebra.DiffOperator
import Canon.Algebra.Lie.Duflo
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for differential operators on a symmetric algebra

Tests for `SymmetricAlgebra.diffOperator`. A differential operator of order `k` is the family
`Pi.single k D` whose only term is the element `D` of `S^k(g*)`.

* The rules that define the action: a linear form acts on `g` by the pairing, it obeys the
  Leibniz rule, and a product acts as the composite. Any action with these properties is the
  one defined here.
* Orders: the scalars act by multiplication, an operator of order `k` sends `S^(k+m)(g)` to
  `S^m(g)` and kills `S^m(g)` for `m < k`, and a family acts on `S^m(g)` as the sum of its
  terms of order at most `m`.
* Values for `g = K`, where `S(g)` is the algebra of the polynomials in `x = ι 1` and
  `g*` is spanned by the coordinate `∂`: the operator `∂^k` sends `x^n` to
  `n (n - 1) ⋯ (n - k + 1) x^(n - k)`; the operator `∑ ∂^k / k!` of infinite order sends
  `x^n` to `(x + 1)^n`.
* The multiplication by `x` is not a differential operator: an operator sends `1` to a scalar.
* The action agrees with `SymmetricAlgebra.diffOp`, which defines it through square-zero
  extensions.
-/

namespace SymmetricAlgebra.DiffOperatorSanity

open Module

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-! ### The rules of the action -/

/-- A linear form, as a differential operator of order one, acts on an element of `g` by the
pairing of `g*` and `g`. -/
theorem diffOperator_ι_apply_ι (ξ : Dual K g) (v : g) :
    diffOperator K g (Pi.single 1 ⟨ι K (Dual K g) ξ, ι_mem_symPower_one ξ⟩) (ι K g v) =
      algebraMap K (SymmetricAlgebra K g) (ξ v) := by
  rw [diffOperator_single, dualAction_ι, pairingDerivation_ι]

/-- A linear form acts by the Leibniz rule `x (a b) = x(a) b + a x(b)`. -/
theorem diffOperator_ι_apply_mul (ξ : Dual K g) (a b : SymmetricAlgebra K g) :
    diffOperator K g (Pi.single 1 ⟨ι K (Dual K g) ξ, ι_mem_symPower_one ξ⟩) (a * b) =
      diffOperator K g (Pi.single 1 ⟨ι K (Dual K g) ξ, ι_mem_symPower_one ξ⟩) a * b +
        a * diffOperator K g (Pi.single 1 ⟨ι K (Dual K g) ξ, ι_mem_symPower_one ξ⟩) b := by
  simp only [diffOperator_single, dualAction_ι, Derivation.leibniz, smul_eq_mul]
  ring

/-- A product of differential operators acts as the composite: `(D E) a = D (E a)`. -/
theorem diffOperator_mul_apply {k l : ℕ} {D E : SymmetricAlgebra K (Dual K g)}
    (hD : D ∈ symPower K (Dual K g) k) (hE : E ∈ symPower K (Dual K g) l)
    (a : SymmetricAlgebra K g) :
    diffOperator K g (Pi.single (k + l) ⟨D * E, mul_mem_symPower hD hE⟩) a =
      diffOperator K g (Pi.single k ⟨D, hD⟩) (diffOperator K g (Pi.single l ⟨E, hE⟩) a) := by
  simp only [diffOperator_single, map_mul, Module.End.mul_apply]

/-- Over the rational numbers, with `x = ι 1` and the coordinate `∂` of `g = ℚ`: `∂ x = 1`. -/
theorem diffOperator_id_apply_ι :
    diffOperator ℚ ℚ (Pi.single 1 ⟨ι ℚ (Dual ℚ ℚ) LinearMap.id, ι_mem_symPower_one _⟩)
        (ι ℚ ℚ 1) = 1 := by
  rw [diffOperator_ι_apply_ι, LinearMap.id_apply, map_one]

/-- The rules determine the action: a homomorphism of algebras from `S(g*)` to the
endomorphisms of `S(g)` under which the linear forms act on `g` by the pairing and obey the
Leibniz rule is the action of the differential operators. -/
theorem diffOperator_single_eq_of_algHom
    (F : SymmetricAlgebra K (Dual K g) →ₐ[K] Module.End K (SymmetricAlgebra K g))
    (hpair : ∀ (ξ : Dual K g) (v : g),
      F (ι K (Dual K g) ξ) (ι K g v) = algebraMap K (SymmetricAlgebra K g) (ξ v))
    (hleib : ∀ (ξ : Dual K g) (a b : SymmetricAlgebra K g),
      F (ι K (Dual K g) ξ) (a * b) = F (ι K (Dual K g) ξ) a * b + a * F (ι K (Dual K g) ξ) b)
    (k : ℕ) (D : symPower K (Dual K g) k) :
    diffOperator K g (Pi.single k D) = F (D : SymmetricAlgebra K (Dual K g)) := by
  have hι : ∀ ξ : Dual K g, dualAction K g (ι K (Dual K g) ξ) = F (ι K (Dual K g) ξ) := by
    intro ξ
    refine LinearMap.ext fun a => ?_
    rw [dualAction_ι]
    have h1 : F (ι K (Dual K g) ξ) 1 = 0 := by
      have h := hleib ξ 1 1
      rw [mul_one, mul_one, one_mul] at h
      exact left_eq_add.1 h
    induction a using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [Derivation.map_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    | ι v => rw [pairingDerivation_ι, hpair]
    | mul a b ha hb =>
      rw [Derivation.leibniz, hleib, ← ha, ← hb, smul_eq_mul, smul_eq_mul]
      ring
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hF : ∀ x : SymmetricAlgebra K (Dual K g), dualAction K g x = F x := by
    intro x
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
    | ι ξ => exact hι ξ
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [diffOperator_single, hF]

/-! ### Orders -/

/-- A scalar, an operator of order zero, acts by multiplication. -/
theorem diffOperator_algebraMap_apply (c : K) (a : SymmetricAlgebra K g) :
    diffOperator K g (Pi.single 0
      ⟨algebraMap K (SymmetricAlgebra K (Dual K g)) c, algebraMap_mem_symPower_zero c⟩) a =
      c • a := by
  rw [diffOperator_single, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The identity is a differential operator, of order zero. -/
theorem id_mem_range_diffOperator :
    (LinearMap.id : Module.End K (SymmetricAlgebra K g)) ∈ LinearMap.range (diffOperator K g) :=
  ⟨Pi.single 0 ⟨algebraMap K (SymmetricAlgebra K (Dual K g)) 1, algebraMap_mem_symPower_zero 1⟩,
    LinearMap.ext fun a => by rw [diffOperator_algebraMap_apply, one_smul, LinearMap.id_apply]⟩

/-- A differential operator of order `k` maps `S^(k+m)(g)` into `S^m(g)`. -/
theorem diffOperator_single_mem_symPower {k m : ℕ} (D : symPower K (Dual K g) k)
    {a : SymmetricAlgebra K g} (ha : a ∈ symPower K g (k + m)) :
    diffOperator K g (Pi.single k D) a ∈ symPower K g m := by
  rw [diffOperator_single]
  exact dualAction_mem_symPower D.2 ha

/-- A differential operator of order `k` kills `S^m(g)` for `m < k`. -/
theorem diffOperator_single_eq_zero_of_lt {k m : ℕ} (D : symPower K (Dual K g) k)
    {a : SymmetricAlgebra K g} (ha : a ∈ symPower K g m) (h : m < k) :
    diffOperator K g (Pi.single k D) a = 0 := by
  rw [diffOperator_single]
  exact dualAction_eq_zero_of_lt D.2 ha h

/-- An operator of finite or infinite order acts on `S^m(g)` as the sum of its terms of order
at most `m`. -/
theorem diffOperator_apply_eq_sum_single (D : ∀ k : ℕ, symPower K (Dual K g) k) {m : ℕ}
    {a : SymmetricAlgebra K g} (ha : a ∈ symPower K g m) :
    diffOperator K g D a =
      ∑ k ∈ Finset.range (m + 1), diffOperator K g (Pi.single k (D k)) a := by
  rw [diffOperator_apply_of_mem D ha]
  exact Finset.sum_congr rfl fun k _ => by rw [diffOperator_single]

/-- A differential operator sends `1` to a scalar. -/
theorem diffOperator_apply_one_mem (D : ∀ k : ℕ, symPower K (Dual K g) k) :
    diffOperator K g D 1 ∈ symPower K g 0 := by
  have h1 : (1 : SymmetricAlgebra K g) ∈ symPower K g 0 := by
    simpa using algebraMap_mem_symPower_zero (g := g) (1 : K)
  rw [diffOperator_apply_of_mem D h1, zero_add, Finset.sum_range_one]
  exact dualAction_mem_symPower (D 0).2 (by simpa using h1)

/-! ### One variable -/

/-- In one variable the derivation of the coordinate sends `x^n` to `n x^(n-1)`. -/
private theorem pairingDerivation_id_pow (n : ℕ) :
    pairingDerivation (LinearMap.id : Dual K K) (ι K K 1 ^ n) = (n : K) • ι K K 1 ^ (n - 1) := by
  rw [Derivation.leibniz_pow, pairingDerivation_ι, LinearMap.id_apply,
    (algebraMap K (SymmetricAlgebra K K)).map_one, smul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul]

private theorem dualAction_id_pow_apply_pow (k n : ℕ) :
    dualAction K K (ι K (Dual K K) LinearMap.id ^ k) (ι K K 1 ^ n) =
      (n.descFactorial k : K) • ι K K 1 ^ (n - k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, map_one, Module.End.one_apply, Nat.descFactorial_zero, Nat.cast_one,
      one_smul, Nat.sub_zero]
  | succ k ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, dualAction_ι, pairingDerivation_id_pow, map_smul,
      ih]
    rcases n with _ | n
    · rw [Nat.cast_zero, zero_smul, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_smul]
    · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.add_sub_add_right, smul_smul,
        Nat.cast_mul]

/-- In one variable, with `x = ι 1` and the coordinate `∂` of `g = K`, the operator `∂^k` sends
`x^n` to `n (n - 1) ⋯ (n - k + 1) x^(n - k)`, which is zero for `k > n`. -/
theorem diffOperator_pow_apply_pow (k n : ℕ) :
    diffOperator K K (Pi.single k ⟨ι K (Dual K K) LinearMap.id ^ k, ι_pow_mem_symPower _ k⟩)
        (ι K K 1 ^ n) = (n.descFactorial k : K) • ι K K 1 ^ (n - k) := by
  rw [diffOperator_single]
  exact dualAction_id_pow_apply_pow k n

/-- Over the rational numbers `∂² x³ = 6 x`. -/
theorem diffOperator_sq_apply_cube :
    diffOperator ℚ ℚ (Pi.single 2 ⟨ι ℚ (Dual ℚ ℚ) LinearMap.id ^ 2, ι_pow_mem_symPower _ 2⟩)
        (ι ℚ ℚ 1 ^ 3) = (6 : ℚ) • ι ℚ ℚ 1 := by
  rw [diffOperator_pow_apply_pow]
  norm_num [Nat.descFactorial]

/-- Over the rational numbers `∂³ x² = 0`. -/
theorem diffOperator_cube_apply_sq :
    diffOperator ℚ ℚ (Pi.single 3 ⟨ι ℚ (Dual ℚ ℚ) LinearMap.id ^ 3, ι_pow_mem_symPower _ 3⟩)
        (ι ℚ ℚ 1 ^ 2) = 0 := by
  rw [diffOperator_pow_apply_pow]
  norm_num [Nat.descFactorial]

/-- An operator of infinite order: in one variable over a field of characteristic zero, the
family of the `∂^k / k!` sends `x^n` to `(x + 1)^n`. It is the translation by `1`, the sum of
the Taylor series. -/
theorem diffOperator_exp_apply_pow [CharZero K] (n : ℕ) :
    diffOperator K K (fun k => ⟨(k.factorial : K)⁻¹ • ι K (Dual K K) LinearMap.id ^ k,
        Submodule.smul_mem _ _ (ι_pow_mem_symPower _ k)⟩) (ι K K 1 ^ n) =
      (ι K K 1 + 1) ^ n := by
  rw [diffOperator_apply_eq_sum_single _ (ι_pow_mem_symPower (1 : K) n), add_pow,
    ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hj : n + 1 - 1 - k = n - k := by omega
  have hf : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  rw [diffOperator_single, map_smul, LinearMap.smul_apply, dualAction_id_pow_apply_pow, smul_smul,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, hj, inv_mul_cancel_left₀ hf,
    Nat.sub_sub_self hk', Nat.choose_symm hk', one_pow, mul_one, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul, mul_comm]

/-- The operator of infinite order `∑ ∂^k / k!` over the rational numbers sends `x²` to
`x² + 2 x + 1`. -/
theorem diffOperator_exp_apply_sq :
    diffOperator ℚ ℚ (fun k => ⟨(k.factorial : ℚ)⁻¹ • ι ℚ (Dual ℚ ℚ) LinearMap.id ^ k,
        Submodule.smul_mem _ _ (ι_pow_mem_symPower _ k)⟩) (ι ℚ ℚ 1 ^ 2) =
      ι ℚ ℚ 1 ^ 2 + 2 * ι ℚ ℚ 1 + 1 := by
  rw [diffOperator_exp_apply_pow]
  ring

/-! ### An endomorphism that is not a differential operator -/

/-- The multiplication by `x` is not a differential operator, of any order: it sends `1` to
`x`, which is not a scalar. -/
theorem mulLeft_ι_notMem_range_diffOperator :
    LinearMap.mulLeft K (ι K K 1) ∉ LinearMap.range (diffOperator K K) := by
  rintro ⟨D, hD⟩
  have h := diffOperator_apply_one_mem D
  rw [hD, LinearMap.mulLeft_apply, mul_one, symPower, pow_zero] at h
  obtain ⟨r, hr⟩ := Submodule.mem_one.1 h
  have h0 := congrArg (lift (0 : K →ₗ[K] K)) hr
  have h1 := congrArg (lift (LinearMap.id : K →ₗ[K] K)) hr
  rw [AlgHom.commutes, lift_ι_apply] at h0 h1
  rw [LinearMap.zero_apply, Algebra.algebraMap_self_apply] at h0
  rw [LinearMap.id_apply, Algebra.algebraMap_self_apply] at h1
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Agreement with the action defined through square-zero extensions -/

/-- A differential operator of order `k` acts as the element of `S^k(g*)` does under
`SymmetricAlgebra.diffOp`, which extends the linear forms to derivations through square-zero
extensions. -/
theorem diffOperator_single_eq_diffOp (k : ℕ) (D : symPower K (Dual K g) k) :
    diffOperator K g (Pi.single k D) =
      SymmetricAlgebra.diffOp (D : SymmetricAlgebra K (Dual K g)) := by
  have h : ∀ (ξ : Dual K g) (a : SymmetricAlgebra K g),
      SymmetricAlgebra.diffOp (ι K (Dual K g) ξ) a =
        mkDerivationEquiv (Algebra.linearMap K (SymmetricAlgebra K g) ∘ₗ ξ) a := by
    intro ξ a
    have hι : ι K (Dual K g) ξ = ((TensorAlgebra.ι K ξ : TensorAlgebra K (Dual K g)) :
        (TensorAlgebra.symRingCon K (Dual K g)).Quotient) := rfl
    rw [hι, SymmetricAlgebra.diffOp, RingCon.liftₐ_mk, TensorAlgebra.lift_ι_apply]
    rfl
  refine diffOperator_single_eq_of_algHom SymmetricAlgebra.diffOp (fun ξ v => ?_)
    (fun ξ a b => ?_) k D
  · rw [h]
    exact LinearMap.congr_fun (mkDerivationEquiv.symm_apply_apply
      (Algebra.linearMap K (SymmetricAlgebra K g) ∘ₗ ξ)) v
  · rw [h, h, h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

end SymmetricAlgebra.DiffOperatorSanity
