/-
Vertex operator algebras with constant fields: the Jacobi identity of constant fields and the
vertex operator algebra of a finite-dimensional commutative algebra.
-/
import Canon.Algebra.Vertex.OperatorAlgebra.Basic

/-!
# Vertex operator algebras with constant fields

A field `Y(a, z)` is constant when its only nonzero mode is `a_(-1)`.

* `VertexOperatorAlgebra.jacobi_of_const`, `VertexOperatorAlgebra.jacobi_of_scalar`: constant
  fields and an operator whose only mode is a balanced bilinear map at `-1` satisfy the Jacobi
  identity.
* `VertexOperatorAlgebra.constantField`: the constant fields `Y(a, z) = ρ(a)` of a linear map
  `ρ : R → End X`.
* `VertexOperatorAlgebra.ofCommAlgebra`: a finite-dimensional commutative `ℂ`-algebra `R` as a
  vertex operator algebra, with `Y(a, z) = a ·`, `ω = 0` and `c = 0`;
  `VertexOperatorAlgebra.ofCommAlgebra.module`: a finite-dimensional representation of `R` as a
  module over it; `VertexOperatorAlgebra.ofCommAlgebra.intertwiner`: a balanced bilinear map as an
  intertwining operator, and every intertwining operator among such modules is of this form
  (`ofCommAlgebra.mode_eq_zero_of_ne`, `ofCommAlgebra.mode_neg_one_left`,
  `ofCommAlgebra.mode_neg_one_right`).
-/

open VertexOperator

noncomputable section

namespace VertexOperatorAlgebra

/-- The generalized binomial coefficient of `-(p + 1)` over `j` is `(-1) ^ j * (p + j).choose j`. -/
private theorem choose_neg_succ (p j : ℕ) :
    Ring.choose (((-(p + 1 : ℤ)) : ℤ) : ℂ) j = (-1) ^ j * (Nat.choose (p + j) j : ℂ) := by
  rw [show (((-(p + 1 : ℤ)) : ℤ) : ℂ) = -((p : ℂ) + 1) by push_cast; ring, Ring.choose_neg,
    show (p : ℂ) + 1 + j - 1 = ((p + j : ℕ) : ℂ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  push_cast
  ring

/-- The generalized binomial coefficient of a natural number `k` over `j` is `k.choose j`. -/
private theorem choose_nat (k j : ℕ) :
    Ring.choose (((k : ℤ) : ℤ) : ℂ) j = (Nat.choose k j : ℂ) := by
  rw [Int.cast_natCast, Ring.choose_natCast]

/-- An integer is a natural number or of the form `-(p + 1)` for a natural number `p`. -/
private theorem int_cases (z : ℤ) : (∃ k : ℕ, z = k) ∨ ∃ p : ℕ, z = -(p + 1 : ℤ) := by
  rcases z with k | p
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨p, Int.negSucc_eq p⟩

/-- The power of `-1` with the exponent `-(p + 1)` is its power with the exponent `p + 1`. -/
private theorem neg_one_zpow_neg_succ (p : ℕ) : (-1 : ℂ) ^ (-(p + 1 : ℤ)) = (-1) ^ (p + 1) := by
  rw [zpow_neg, show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    ← inv_pow, inv_neg_one]

/-- The binomial identity behind the Jacobi identity of the constant fields `Y(a) = a · id`. -/
private theorem key (m n r : ℤ) :
    (if r ≤ -1 ∧ m + n + r = -2 then Ring.choose (m : ℂ) (-1 - r).toNat else 0) =
      (if n ≤ -1 ∧ m + n + r = -2 then
          (-1) ^ (-1 - n).toNat * Ring.choose (r : ℂ) (-1 - n).toNat else 0) -
        (-1 : ℂ) ^ r * (if m ≤ -1 ∧ m + n + r = -2 then
          (-1) ^ (-1 - m).toNat * Ring.choose (r : ℂ) (-1 - m).toNat else 0) := by
  by_cases hs : m + n + r = -2
  swap
  · simp [hs]
  rcases int_cases r with ⟨k, rfl⟩ | ⟨p, rfl⟩ <;> rcases int_cases m with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases int_cases n with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · omega
  · rw [if_neg (by omega), if_pos ⟨by omega, hs⟩, if_neg (by omega),
      show (-1 - -((b : ℤ) + 1)).toNat = b by omega, choose_nat,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hs⟩,
      show (-1 - -((a : ℤ) + 1)).toNat = a by omega, choose_nat,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [if_neg (by omega), if_pos ⟨by omega, hs⟩, if_pos ⟨by omega, hs⟩,
      show (-1 - -((a : ℤ) + 1)).toNat = a by omega,
      show (-1 - -((b : ℤ) + 1)).toNat = b by omega, choose_nat, choose_nat, zpow_natCast,
      Nat.choose_symm_of_eq_add (show k = a + b by omega)]
    obtain rfl : k = a + b := by omega
    rw [← mul_assoc, ← pow_add, show a + b + a = b + 2 * a by ring, pow_add, pow_mul]
    simp
  · rw [if_pos ⟨by omega, hs⟩, if_neg (by omega), if_neg (by omega),
      show (-1 - -((p : ℤ) + 1)).toNat = p by omega, Int.cast_natCast, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rw [if_pos ⟨by omega, hs⟩, if_pos ⟨by omega, hs⟩, if_neg (by omega),
      show (-1 - -((p : ℤ) + 1)).toNat = p by omega,
      show (-1 - -((b : ℤ) + 1)).toNat = b by omega, Int.cast_natCast, Ring.choose_natCast,
      choose_neg_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    obtain rfl : a = p + b := by omega
    rw [Nat.choose_symm_add]
    simp
  · rw [if_pos ⟨by omega, hs⟩, if_neg (by omega), if_pos ⟨by omega, hs⟩,
      show (-1 - -((p : ℤ) + 1)).toNat = p by omega,
      show (-1 - -((a : ℤ) + 1)).toNat = a by omega, choose_neg_succ, choose_neg_succ,
      neg_one_zpow_neg_succ, ← mul_assoc ((-1 : ℂ) ^ a), ← pow_add, ← two_mul, pow_mul]
    rw [add_comm a p, Nat.choose_symm_add]
    simp [pow_succ]
  · omega

/-- The sum on the left of the Jacobi identity of the constant fields has at most one nonzero term,
at `j = -1 - r`, present when `r ≤ -1` and `m + n + r = -2`. -/
private theorem finsum_lhs (m n r : ℤ) :
    (∑ᶠ j : ℕ, if r + j = -1 ∧ m + n - j = -1 then Ring.choose (m : ℂ) j else 0) =
      if r ≤ -1 ∧ m + n + r = -2 then Ring.choose (m : ℂ) (-1 - r).toNat else 0 := by
  rw [finsum_eq_single _ (-1 - r).toNat fun j hj => if_neg fun h => hj (by omega)]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The first sum on the right of the Jacobi identity of the constant fields has at most one nonzero
term, at `j = -1 - n`, present when `n ≤ -1` and `m + n + r = -2`. -/
private theorem finsum_rhs₁ (m n r : ℤ) :
    (∑ᶠ j : ℕ, (-1) ^ j * Ring.choose (r : ℂ) j *
        if m + r - j = -1 ∧ n + j = -1 then (1 : ℂ) else 0) =
      if n ≤ -1 ∧ m + n + r = -2 then
        (-1) ^ (-1 - n).toNat * Ring.choose (r : ℂ) (-1 - n).toNat else 0 := by
  rw [finsum_eq_single _ (-1 - n).toNat (fun j hj => by
    rw [if_neg fun h => hj (by omega), mul_zero])]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The second sum on the right of the Jacobi identity of the constant fields has at most one
nonzero term, at `j = -1 - m`, present when `m ≤ -1` and `m + n + r = -2`. -/
private theorem finsum_rhs₂ (m n r : ℤ) :
    (∑ᶠ j : ℕ, (-1) ^ j * Ring.choose (r : ℂ) j *
        ((-1 : ℂ) ^ r * if n + r - j = -1 ∧ m + j = -1 then (1 : ℂ) else 0)) =
      (-1 : ℂ) ^ r * if m ≤ -1 ∧ m + n + r = -2 then
        (-1) ^ (-1 - m).toNat * Ring.choose (r : ℂ) (-1 - m).toNat else 0 := by
  rw [finsum_eq_single _ (-1 - m).toNat (fun j hj => by
    rw [if_neg fun h => hj (by omega), mul_zero, mul_zero])]
  split_ifs <;> first | (exfalso; omega) | (simp; ring) | simp

/-- The identity of coefficients behind the Jacobi identity of the constant fields, for integers
`m`, `n` and `r`. -/
private theorem finsum_int (m n r : ℤ) :
    (∑ᶠ j : ℕ, if r + j = -1 ∧ m + n - j = -1 then Ring.choose (m : ℂ) j else 0) =
      ∑ᶠ j : ℕ, (-1) ^ j * Ring.choose (r : ℂ) j *
        ((if m + r - j = -1 ∧ n + j = -1 then (1 : ℂ) else 0) -
          (-1 : ℂ) ^ r * if n + r - j = -1 ∧ m + j = -1 then (1 : ℂ) else 0) := by
  simp_rw [mul_sub]
  rw [finsum_sub_distrib, finsum_lhs, finsum_rhs₁, finsum_rhs₂, key]
  · refine (Set.finite_singleton (-1 - n).toNat).subset fun j hj => ?_
    by_contra h
    exact hj (by dsimp only; rw [if_neg fun h' => h (by simp; omega), mul_zero])
  · refine (Set.finite_singleton (-1 - m).toNat).subset fun j hj => ?_
    by_contra h
    exact hj (by dsimp only; rw [if_neg fun h' => h (by simp; omega), mul_zero, mul_zero])

/-- The identity of coefficients behind the Jacobi identity of the constant fields, for integers `m`
and `r` and an index `n` in an additive group with one of characteristic zero. -/
private theorem finsum_gen {ι : Type*} [AddCommGroupWithOne ι] [CharZero ι] [DecidableEq ι]
    (m r : ℤ) (n : ι) :
    (∑ᶠ j : ℕ, if r + j = -1 ∧ (m : ι) + n - j = -1 then Ring.choose (m : ℂ) j else 0) =
      ∑ᶠ j : ℕ, (-1) ^ j * Ring.choose (r : ℂ) j *
        ((if m + r - j = -1 ∧ n + j = -1 then (1 : ℂ) else 0) -
          (-1 : ℂ) ^ r * if n + r - j = -1 ∧ m + j = -1 then (1 : ℂ) else 0) := by
  have hc : ∀ z : ℤ, (z : ι) = -1 ↔ z = -1 := fun z => by
    rw [← Int.cast_one, ← Int.cast_neg, Int.cast_inj]
  by_cases hn : ∃ n₀ : ℤ, n = n₀
  · obtain ⟨n₀, rfl⟩ := hn
    have e₁ : ∀ j : ℕ, ((m : ι) + n₀ - j = -1 ↔ m + n₀ - j = -1) := fun j => by
      rw [← hc]; push_cast; rfl
    have e₂ : ∀ j : ℕ, ((n₀ : ι) + j = -1 ↔ n₀ + j = -1) := fun j => by
      rw [← hc]; push_cast; rfl
    have e₃ : ∀ j : ℕ, ((n₀ : ι) + r - j = -1 ↔ n₀ + r - j = -1) := fun j => by
      rw [← hc]; push_cast; rfl
    simp_rw [e₁, e₂, e₃]
    exact finsum_int m n₀ r
  · push Not at hn
    have e₁ : ∀ j : ℕ, ¬ ((m : ι) + n - j = -1) := fun j h =>
      hn (-1 - m + j) (by push_cast; rw [← h]; abel)
    have e₂ : ∀ j : ℕ, ¬ (n + j = -1) := fun j h =>
      hn (-1 - j) (by push_cast; rw [← h]; abel)
    have e₃ : ∀ j : ℕ, ¬ (n + r - j = -1) := fun j h =>
      hn (-1 - r + j) (by push_cast; rw [← h]; abel)
    simp [e₁, e₂, e₃]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {M₁ M₂ M₃ : Type*} [AddCommGroup M₁]
  [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]

/-- Fields `Y(a) = a · id` (only the mode `a_(-1)` nonzero) and an operator whose only mode is a
bilinear map `B` at `-1` satisfy the Jacobi identity. -/
theorem jacobi_of_scalar {ι : Type*} [AddCommGroupWithOne ι] [CharZero ι] [DecidableEq ι]
    (Y₁ : ℂ →ₗ[ℂ] VertexOperator ℂ M₁) (Y₂ : ℂ →ₗ[ℂ] VertexOperator ℂ M₂)
    (Y₃ : ℂ →ₗ[ℂ] VertexOperator ℂ M₃)
    (h₁ : ∀ a n, ncoeff (Y₁ a) n = if n = -1 then a • 1 else 0)
    (h₂ : ∀ a n, ncoeff (Y₂ a) n = if n = -1 then a • 1 else 0)
    (h₃ : ∀ a n, ncoeff (Y₃ a) n = if n = -1 then a • 1 else 0)
    (B : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (I : ι → M₁ → M₂ → M₃)
    (hI : ∀ k x y, I k x y = if k = -1 then B x y else 0) :
    JacobiIdentity Y₁ Y₂ Y₃ I := by
  intro a x₁ x₂ m r n
  have hl : ∀ j : ℕ, Ring.choose (m : ℂ) j • I ((m : ι) + n - j) (ncoeff (Y₁ a) (r + j) x₁) x₂ =
      (if r + j = -1 ∧ (m : ι) + n - j = -1 then Ring.choose (m : ℂ) j else 0) •
        (a • B x₁ x₂) := fun j => by
    rw [h₁, hI]
    split_ifs <;> simp only [LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply,
      map_smul, map_zero, zero_smul, smul_zero] <;> tauto
  have hr : ∀ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (ncoeff (Y₃ a) (m + r - j) (I (n + j) x₁ x₂) -
        (-1 : ℂ) ^ r • I (n + (r : ι) - j) x₁ (ncoeff (Y₂ a) (m + j) x₂)) =
      ((-1) ^ j * Ring.choose (r : ℂ) j *
        ((if m + r - j = -1 ∧ n + j = -1 then (1 : ℂ) else 0) -
          (-1 : ℂ) ^ r * if n + r - j = -1 ∧ m + j = -1 then (1 : ℂ) else 0)) •
        (a • B x₁ x₂) := fun j => by
    rw [h₂, h₃, hI, hI]
    split_ifs <;> simp only [LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply,
      map_smul, map_zero, LinearMap.zero_apply, mul_smul, sub_smul, smul_sub, one_smul,
      zero_smul, smul_zero, sub_zero, zero_sub, mul_one, mul_zero, sub_self, smul_neg, neg_smul,
      LinearMap.smul_apply]
    all_goals first | done | (exfalso; tauto)
  simp_rw [hl, hr]
  rw [← finsum_smul, ← finsum_smul, finsum_gen]

/-- Constant fields `Y_i(a, z) = ρ_i(a)` (only the mode `a_(-1) = ρ_i(a)` nonzero) and an operator
whose only mode is a bilinear map `B` at `-1`, with `ρ₃(a) B(x, y) = B(ρ₁(a) x, y) = B(x, ρ₂(a) y)`,
satisfy the Jacobi identity. -/
theorem jacobi_of_const {ι : Type*} [AddCommGroupWithOne ι] [CharZero ι] [DecidableEq ι]
    (Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁) (Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂)
    (Y₃ : V →ₗ[ℂ] VertexOperator ℂ M₃) (ρ₁ : V → Module.End ℂ M₁) (ρ₂ : V → Module.End ℂ M₂)
    (ρ₃ : V → Module.End ℂ M₃)
    (h₁ : ∀ a n, ncoeff (Y₁ a) n = if n = -1 then ρ₁ a else 0)
    (h₂ : ∀ a n, ncoeff (Y₂ a) n = if n = -1 then ρ₂ a else 0)
    (h₃ : ∀ a n, ncoeff (Y₃ a) n = if n = -1 then ρ₃ a else 0)
    (B : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃) (I : ι → M₁ → M₂ → M₃)
    (hI : ∀ k x y, I k x y = if k = -1 then B x y else 0)
    (hB₃ : ∀ a x y, ρ₃ a (B x y) = B (ρ₁ a x) y) (hB₂ : ∀ a x y, B x (ρ₂ a y) = B (ρ₁ a x) y) :
    JacobiIdentity Y₁ Y₂ Y₃ I := by
  intro a x₁ x₂ m r n
  have hl : ∀ j : ℕ, Ring.choose (m : ℂ) j • I ((m : ι) + n - j) (ncoeff (Y₁ a) (r + j) x₁) x₂ =
      (if r + j = -1 ∧ (m : ι) + n - j = -1 then Ring.choose (m : ℂ) j else 0) •
        B (ρ₁ a x₁) x₂ := fun j => by
    rw [h₁, hI]
    split_ifs <;> first | rfl | (simp; done) | (exfalso; tauto)
  have hr : ∀ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (ncoeff (Y₃ a) (m + r - j) (I (n + j) x₁ x₂) -
        (-1 : ℂ) ^ r • I (n + (r : ι) - j) x₁ (ncoeff (Y₂ a) (m + j) x₂)) =
      ((-1) ^ j * Ring.choose (r : ℂ) j *
        ((if m + r - j = -1 ∧ n + j = -1 then (1 : ℂ) else 0) -
          (-1 : ℂ) ^ r * if n + r - j = -1 ∧ m + j = -1 then (1 : ℂ) else 0)) •
        B (ρ₁ a x₁) x₂ := fun j => by
    rw [h₂, h₃, hI, hI]
    split_ifs <;> simp only [hB₂, hB₃, LinearMap.zero_apply, map_zero, mul_smul, sub_smul,
      smul_sub, one_smul, zero_smul, smul_zero, sub_zero, zero_sub, mul_one, mul_zero, sub_self,
      smul_neg, neg_smul]
    all_goals first | done | (exfalso; tauto)
  simp_rw [hl, hr]
  rw [← finsum_smul, ← finsum_smul, finsum_gen]

section ConstantField

variable {R X : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup X] [Module ℂ X]

/-- The family of endomorphisms that is the identity at `0` and zero elsewhere, applied to a vector,
has a support that is bounded below. -/
private theorem bddBelow_support_one (x : X) :
    BddBelow (Function.support fun y : ℤ => (if y = 0 then (1 : Module.End ℂ X) else 0) x) :=
  ⟨0, fun y hy => by
    by_contra h
    exact hy (by simp [show y ≠ 0 by omega])⟩

/-- The constant fields `Y(a, z) = ρ(a)` of a linear map `ρ : R → End X`: the only nonzero mode
of `Y(a, z)` is `a_(-1) = ρ(a)`. -/
def constantField (ρ : R →ₗ[ℂ] Module.End ℂ X) : R →ₗ[ℂ] VertexOperator ℂ X :=
  LinearMap.llcomp ℂ X X (HahnModule ℤ ℂ X)
    (VertexOperator.of_coeff (fun n => if n = 0 then 1 else 0) bddBelow_support_one) ∘ₗ ρ

/-- The mode `n` of the constant field of `a` is `ρ a` for `n = -1` and `0` otherwise. -/
theorem ncoeff_constantField (ρ : R →ₗ[ℂ] Module.End ℂ X) (a : R) (n : ℤ) :
    ncoeff (constantField ρ a) n = if n = -1 then ρ a else 0 := by
  have h : ncoeff (constantField ρ a) n = ncoeff (VertexOperator.of_coeff
      (fun n => if n = 0 then (1 : Module.End ℂ X) else 0) bddBelow_support_one) n ∘ₗ ρ a := rfl
  rw [h, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h]; rfl
  · rw [if_neg (by omega), if_neg h, LinearMap.zero_comp]

end ConstantField

section OfCommAlgebra

/-- The Virasoro modes of the zero field are zero. -/
private theorem stressCoeff_zero_eq (X : Type*) [AddCommGroup X] [Module ℂ X] (n : ℤ) :
    (0 : VertexOperator ℂ X).stressCoeff n = 0 := by
  simp [VertexOperator.stressCoeff]

/-- The only eigenvalue of the zero endomorphism is `0`. -/
private theorem eq_zero_of_eigenspace_ne_bot {X : Type*} [AddCommGroup X] [Module ℂ X]
    {h : ℂ} (hh : (0 : Module.End ℂ X).eigenspace h ≠ ⊥) : h = 0 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hh
  rw [Module.End.mem_eigenspace_iff, LinearMap.zero_apply] at hx
  exact (smul_eq_zero.1 hx.symm).resolve_right hx0

/-- Every family of fields on a finite-dimensional vector space has finite length, since the chains
of subspaces have bounded length. -/
private theorem hasFiniteLength_of_finite {V X : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] (Y : V →ₗ[ℂ] VertexOperator ℂ X) :
    HasFiniteLength Y := by
  refine ⟨Module.finrank ℂ X + 1, fun c _ hc => ?_⟩
  have hm : StrictMono fun i => Module.finrank ℂ (c i) :=
    fun i j hij => Submodule.finrank_lt_finrank_of_lt (hc hij)
  have := Fintype.card_le_of_injective
    (fun i => (⟨Module.finrank ℂ (c i), Nat.lt_succ_of_le (Submodule.finrank_le _)⟩ :
      Fin (Module.finrank ℂ X + 1))) fun i j h => hm.injective (congrArg Fin.val h)
  simp at this

/-- Left multiplication by `a`, as a linear map, sends `x` to `a * x`. -/
private theorem lmul_apply_eq (R : Type*) [CommRing R] [Algebra ℂ R] (a x : R) :
    Algebra.lmul ℂ R a x = a * x := rfl

variable (R : Type*) [CommRing R] [Algebra ℂ R] [Nontrivial R] [FiniteDimensional ℂ R]

/-- A finite-dimensional commutative `ℂ`-algebra `R` as a vertex operator algebra: the constant
fields `Y(a, z) = a ·` (multiplication by `a`), the vacuum `1`, the conformal vector `0` and the
central charge `0`. -/
def ofCommAlgebra : VertexOperatorAlgebra R where
  vacuum := 1
  Y := constantField (Algebra.lmul ℂ R).toLinearMap
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := one_ne_zero
  ncoeff_Y_vacuum n := by
    rw [ncoeff_constantField, AlgHom.toLinearMap_apply, map_one]
  ncoeff_neg_one_vacuum a := by
    rw [ncoeff_constantField, if_pos rfl, AlgHom.toLinearMap_apply, lmul_apply_eq, mul_one]
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_constantField, if_neg (by omega)]; rfl
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_range_one, ncoeff_constantField, ncoeff_constantField]
    split_ifs
    · rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_mul, mul_comm a b,
        sub_self, smul_zero]
    all_goals simp⟩
  translation a n := by
    rw [map_zero, stressCoeff_zero_eq, zero_mul, mul_zero, sub_self, ncoeff_constantField]
    split_ifs with h
    · simp [show n = 0 by omega]
    · simp
  virasoro m n := by simp [stressCoeff_zero_eq]
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0
    (by simp [stressCoeff_zero_eq])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    rw [map_zero, stressCoeff_zero_eq] at hh
    simp [eq_zero_of_eigenspace_ne_bot hh]⟩

namespace ofCommAlgebra

variable {R} {X X₁ X₂ X₃ : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup X₁] [Module ℂ X₁] [FiniteDimensional ℂ X₁] [AddCommGroup X₂] [Module ℂ X₂]
  [FiniteDimensional ℂ X₂] [AddCommGroup X₃] [Module ℂ X₃] [FiniteDimensional ℂ X₃]

/-- The conformal vector of the vertex operator algebra of a commutative algebra is `0`. -/
theorem conformalVector_eq : (ofCommAlgebra R).conformalVector = 0 := rfl

/-- A finite-dimensional representation `ρ : R → End X` of `R` as a module over the vertex
operator algebra `R`: the constant fields `Y(a, z) = ρ(a)`. It is reducible, so that its carrier
is seen to be `X`. -/
abbrev module (ρ : R →ₐ[ℂ] Module.End ℂ X) : (ofCommAlgebra R).ModuleCat where
  carrier := X
  Y := constantField ρ.toLinearMap
  ncoeff_Y_vacuum n := by
    rw [ncoeff_constantField, AlgHom.toLinearMap_apply]
    exact congrArg (fun f : Module.End ℂ X => if n = -1 then f else 0) (map_one ρ)
  jacobi := jacobi_of_const (constantField (Algebra.lmul ℂ R).toLinearMap)
    (constantField ρ.toLinearMap) (constantField ρ.toLinearMap) (fun a => Algebra.lmul ℂ R a)
    (fun a => ρ a) (fun a => ρ a) (ncoeff_constantField _) (ncoeff_constantField _)
    (ncoeff_constantField _) ρ.toLinearMap _
    (fun k a x => by rw [ncoeff_constantField]; split_ifs <;> rfl)
    (fun a x y => by
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, lmul_apply_eq, map_mul]; rfl)
    (fun a x y => by
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, lmul_apply_eq, mul_comm,
        map_mul]; rfl)
  iSup_eigenspace := eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0
    (by rw [conformalVector_eq, map_zero]; simp [stressCoeff_zero_eq])
  finiteDimensional_eigenspace _ := inferInstance
  exists_le_re := ⟨0, fun h hh => by
    rw [conformalVector_eq, map_zero, stressCoeff_zero_eq] at hh
    simp [eq_zero_of_eigenspace_ne_bot hh]⟩
  hasFiniteLength := hasFiniteLength_of_finite _

variable {ρ₁ : R →ₐ[ℂ] Module.End ℂ X₁} {ρ₂ : R →ₐ[ℂ] Module.End ℂ X₂}
  {ρ₃ : R →ₐ[ℂ] Module.End ℂ X₃}

/-- A bilinear map `B` that is balanced over `R` (`B (a x) y = a B(x, y) = B x (a y)`) as an
intertwining operator among modules of the vertex operator algebra `R`: its only mode is `B`, at
`-1`. -/
def intertwiner (B : X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃) (h₁ : ∀ a x y, B (ρ₁ a x) y = ρ₃ a (B x y))
    (h₂ : ∀ a x y, B x (ρ₂ a y) = ρ₃ a (B x y)) :
    IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃) where
  mode h := if h = -1 then B else 0
  mode_eq_zero h x₁ x₂ := ⟨⌈-h.re⌉₊ + 1, fun k hk => by
    have hh : h + k ≠ -1 := fun hh => by
      have hre := congrArg Complex.re hh
      simp only [Complex.add_re, Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
      have := Nat.le_ceil (-h.re)
      have hk' : ((⌈-h.re⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at hk'
      linarith
    rw [if_neg hh]
    rfl⟩
  jacobi := jacobi_of_const (constantField ρ₁.toLinearMap) (constantField ρ₂.toLinearMap)
    (constantField ρ₃.toLinearMap) (fun a => ρ₁ a) (fun a => ρ₂ a) (fun a => ρ₃ a)
    (ncoeff_constantField _) (ncoeff_constantField _) (ncoeff_constantField _) B _
    (fun k x y => by by_cases hk : k = -1 <;> simp [hk]) (fun a x y => (h₁ a x y).symm)
    (fun a x y => (h₂ a x y).trans (h₁ a x y).symm)
  mode_translation h x₁ := by
    rw [conformalVector_eq, map_zero, stressCoeff_zero_eq, LinearMap.zero_apply, map_zero]
    by_cases h0 : h = 0
    · rw [h0, neg_zero, zero_smul]
    · rw [if_neg (show ¬ h - 1 = -1 from fun h1 => h0 (by linear_combination h1)),
        LinearMap.zero_apply, smul_zero]

/-- The mode at `-1` of the intertwining operator of a balanced bilinear map `B` is `B`. -/
theorem intertwiner_mode_neg_one (B : X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃)
    (h₁ : ∀ a x y, B (ρ₁ a x) y = ρ₃ a (B x y)) (h₂ : ∀ a x y, B x (ρ₂ a y) = ρ₃ a (B x y)) :
    (intertwiner B h₁ h₂).mode (-1) = B :=
  if_pos rfl

/-- An intertwining operator among modules of the vertex operator algebra `R` has no mode other
than the one at `-1`, since `L_{-1} = 0`. -/
theorem mode_eq_zero_of_ne (𝒴 : IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃))
    {h : ℂ} (hh : h ≠ -1) : 𝒴.mode h = 0 := by
  ext x₁ : 1
  have := 𝒴.mode_translation (h + 1) x₁
  rw [conformalVector_eq, map_zero, stressCoeff_zero_eq] at this
  simp only [LinearMap.zero_apply, map_zero, add_sub_cancel_right] at this
  rcases smul_eq_zero.1 this.symm with h0 | h0
  · exact absurd (by linear_combination -h0) hh
  · exact h0

/-- The mode `n` of the field of `a` on the module of a representation `ρ` is `ρ a` for `n = -1` and
`0` otherwise. -/
theorem ncoeff_module_Y (ρ : R →ₐ[ℂ] Module.End ℂ X) (a : R) (n : ℤ) :
    ncoeff ((module ρ).Y a) n = if n = -1 then ρ a else 0 :=
  ncoeff_constantField _ a n

/-- The mode at `-1` of an intertwining operator among modules of the vertex operator algebra `R`
is `R`-linear in its first argument: the Jacobi identity at `m = 0`, `r = -1`, `n = -1`. -/
theorem mode_neg_one_left (𝒴 : IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃)) (a : R)
    (x : X₁) (y : X₂) : 𝒴.mode (-1) (ρ₁ a x) y = ρ₃ a (𝒴.mode (-1) x y) := by
  have h := 𝒴.jacobi a x y 0 (-1) (-1)
  rw [finsum_eq_single _ 0 (fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul]),
    finsum_eq_single _ 0 (fun j hj => by
      rw [ncoeff_module_Y, ncoeff_module_Y, if_neg (by omega), if_neg (by omega)]
      simp)] at h
  simpa [ncoeff_module_Y, ncoeff_constantField] using h

/-- The mode at `-1` of an intertwining operator among modules of the vertex operator algebra `R`
is `R`-linear in its second argument: the Jacobi identity at `m = -1`, `r = 0`, `n = -1`. -/
theorem mode_neg_one_right (𝒴 : IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃))
    (a : R) (x : X₁) (y : X₂) : 𝒴.mode (-1) x (ρ₂ a y) = ρ₃ a (𝒴.mode (-1) x y) := by
  have h := 𝒴.jacobi a x y (-1) 0 (-1)
  rw [finsum_eq_zero_of_forall_eq_zero (fun j => by
      rw [ncoeff_module_Y, if_neg (by omega)]
      simp),
    finsum_eq_single _ 0 (fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul])]
    at h
  have h' : (0 : X₃) = ρ₃ a (𝒴.mode (-1) x y) - 𝒴.mode (-1) x (ρ₂ a y) := by
    simpa [ncoeff_module_Y, ncoeff_constantField] using h
  exact (sub_eq_zero.1 h'.symm).symm

/-- Every intertwining operator among modules of the vertex operator algebra `R` is the
intertwining operator of a balanced bilinear map. -/
theorem mode_eq_intertwiner_mode
    (𝒴 : IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃)) :
    𝒴.mode = (intertwiner (𝒴.mode (-1)) (mode_neg_one_left 𝒴) (mode_neg_one_right 𝒴)).mode := by
  funext h
  by_cases hh : h = -1
  · subst hh
    exact (intertwiner_mode_neg_one _ _ _).symm
  · rw [mode_eq_zero_of_ne 𝒴 hh]
    exact (if_neg hh).symm

variable (ρ₁ ρ₂ ρ₃)

/-- The bilinear maps `X₁ × X₂ → X₃` that are balanced over `R`:
`B (a x) y = a B(x, y) = B x (a y)`. -/
def balanced : Submodule ℂ (X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃) where
  carrier := {B | (∀ a x y, B (ρ₁ a x) y = ρ₃ a (B x y)) ∧ ∀ a x y, B x (ρ₂ a y) = ρ₃ a (B x y)}
  add_mem' {B B'} hB hB' :=
    ⟨fun a x y => by simp only [LinearMap.add_apply, hB.1, hB'.1, map_add],
      fun a x y => by simp only [LinearMap.add_apply, hB.2, hB'.2, map_add]⟩
  zero_mem' := ⟨fun a x y => by simp, fun a x y => by simp⟩
  smul_mem' c B hB :=
    ⟨fun a x y => by simp only [LinearMap.smul_apply, hB.1, map_smul],
      fun a x y => by simp only [LinearMap.smul_apply, hB.2, map_smul]⟩

variable {ρ₁ ρ₂ ρ₃}

omit [Nontrivial R] [FiniteDimensional ℂ R] [FiniteDimensional ℂ X₁] [FiniteDimensional ℂ X₂]
  [FiniteDimensional ℂ X₃] in
/-- A bilinear map `B` is balanced if and only if `B (a x) y = a B(x, y) = B x (a y)` for all `a`,
`x` and `y`. -/
theorem mem_balanced {B : X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃} : B ∈ balanced ρ₁ ρ₂ ρ₃ ↔
    (∀ a x y, B (ρ₁ a x) y = ρ₃ a (B x y)) ∧ ∀ a x y, B x (ρ₂ a y) = ρ₃ a (B x y) :=
  Iff.rfl

variable (ρ₁ ρ₂ ρ₃)

/-- The mode families of the intertwining operators among modules of the vertex operator algebra
`R` span the balanced bilinear maps, placed at the mode `-1`. -/
theorem span_range_mode :
    Submodule.span ℂ (Set.range
      fun 𝒴 : IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃) => 𝒴.mode) =
    (balanced ρ₁ ρ₂ ρ₃).map (LinearMap.single ℂ (fun _ : ℂ => X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃) (-1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨𝒴, rfl⟩
    refine ⟨𝒴.mode (-1), ⟨mode_neg_one_left 𝒴, mode_neg_one_right 𝒴⟩, funext fun h => ?_⟩
    change (Pi.single (-1) (𝒴.mode (-1)) : ℂ → X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃) h = 𝒴.mode h
    by_cases hh : h = -1
    · subst hh
      exact Pi.single_eq_same _ _
    · rw [mode_eq_zero_of_ne 𝒴 hh]
      exact Pi.single_eq_of_ne hh _
  · rintro _ ⟨B, hB, rfl⟩
    refine Submodule.subset_span ⟨intertwiner B hB.1 hB.2, funext fun h => ?_⟩
    change (if h = -1 then B else 0) = (Pi.single (-1) B : ℂ → X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] X₃) h
    exact (Pi.single_apply _ _ _).symm

/-- The number of linearly independent intertwining operators among modules of the vertex operator
algebra `R` is the dimension of the space of balanced bilinear maps. -/
theorem finrank_span_range_mode :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun 𝒴 : IntertwiningOperator (module ρ₁) (module ρ₂) (module ρ₃) => 𝒴.mode)) =
    Module.finrank ℂ (balanced ρ₁ ρ₂ ρ₃) := by
  rw [span_range_mode]
  exact (Submodule.equivMapOfInjective _
    (fun B B' h => by simpa using congrFun h (-1)) (balanced ρ₁ ρ₂ ρ₃)).finrank_eq.symm

end ofCommAlgebra

end OfCommAlgebra

section Scalar

variable (X X₁ X₂ X₃ : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup X₁] [Module ℂ X₁] [FiniteDimensional ℂ X₁] [AddCommGroup X₂] [Module ℂ X₂]
  [FiniteDimensional ℂ X₂] [AddCommGroup X₃] [Module ℂ X₃] [FiniteDimensional ℂ X₃]

/-- The action of `ℂ` on a vector space by scalars, as a representation of the algebra `ℂ`. -/
def scalarRep : ℂ →ₐ[ℂ] Module.End ℂ X :=
  Algebra.ofId ℂ (Module.End ℂ X)

omit [FiniteDimensional ℂ X] in
/-- The scalar representation of `ℂ` on `X` sends `a` to the multiplication by `a`. -/
theorem scalarRep_apply (a : ℂ) (x : X) : scalarRep X a x = a • x :=
  rfl

/-- A finite-dimensional vector space as a module over the one-dimensional vertex operator
algebra `ℂ`, with the fields `Y(a, z) = a · id`. -/
abbrev scalarModule : (ofCommAlgebra ℂ).ModuleCat :=
  ofCommAlgebra.module (scalarRep X)

omit [FiniteDimensional ℂ X₁] [FiniteDimensional ℂ X₂] [FiniteDimensional ℂ X₃] in
/-- Over the algebra `ℂ` every bilinear map is balanced. -/
theorem balanced_scalarRep :
    ofCommAlgebra.balanced (scalarRep X₁) (scalarRep X₂) (scalarRep X₃) = ⊤ :=
  eq_top_iff.2 fun B _ => ⟨fun a x y => by
    rw [scalarRep_apply, scalarRep_apply, map_smul, LinearMap.smul_apply], fun a x y => by
    rw [scalarRep_apply, scalarRep_apply, map_smul]⟩

/-- Over the one-dimensional vertex operator algebra `ℂ` every bilinear map is an intertwining
operator, so the number of linearly independent intertwining operators from `X₁ ⊗ X₂` to `X₃` is
the product of the three dimensions. -/
theorem finrank_span_range_mode_scalarModule :
    Module.finrank ℂ (Submodule.span ℂ (Set.range
      fun 𝒴 : IntertwiningOperator (scalarModule X₁) (scalarModule X₂) (scalarModule X₃) =>
        𝒴.mode)) =
    Module.finrank ℂ X₁ * (Module.finrank ℂ X₂ * Module.finrank ℂ X₃) := by
  rw [ofCommAlgebra.finrank_span_range_mode, balanced_scalarRep, finrank_top,
    Module.finrank_linearMap, Module.finrank_linearMap]

end Scalar

end VertexOperatorAlgebra
