/-
Existence, uniqueness and values of the q-Shapovalov form.
-/
import Canon.QuantumGroup.Shapovalov
import Canon.Lemmas.QuantumGroup.BarOperator
import Canon.Lemmas.QuantumGroup.IntegrableOperator

/-!
# Lemmas on the q-Shapovalov form of `V(λ)`

The q-Shapovalov form `⟨ , ⟩ = QuantumGroup.IntegrableModule.Carrier.shapovalov C n` is the form
`⟨x, y⟩ = (bar x, y)` for the polarization `( , )` of `V(λ)` and the bar involution
(`isShapovalov_shapovalov`, `shapovalov_apply`).  Hence the adjunction rules for `F_i`, `E_i`,
`K_i`, the orthogonality of the weight spaces, and the values `⟨v_λ, y⟩`, `⟨x, v_λ⟩` and
`⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (n i - 1))`.

## Strings through the highest weight vector

For a simple root `α_i` the vectors `F_i ^ k v_λ` span the weight spaces of `V(λ)` of weight
`λ - k α_i`.  On them the q-Shapovalov form takes the values
`⟨F_i ^ k v_λ, F_i ^ k v_λ⟩ = ∏_{s < k} q_i ^ (n_i - 2 s - 1) [s + 1]_i [n_i - s]_i`
(`shapovalov_opF_pow_vector`), which do not vanish for `k ≤ n_i = ⟨h_i, λ⟩`
(`shapovalov_opF_pow_vector_ne_zero`).  For two simple roots,
`⟨F_i F_j v_λ, F_j F_i v_λ⟩ = q_i⁻¹ q ^ (d_i n_i - i·j) [n_i]_i ⟨F_j v_λ, F_j v_λ⟩`
(`shapovalov_opF_opF_vector_of_ne`).

## The generators of the quantum group

For the module structure of `V(λ)` over the quantum group, `⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the
generators `u = F_i`, `E_i`, `K_μ`, with `τ(F_i) = q_i⁻¹ K_(α_i) E_i`,
`τ(E_i) = q_i⁻¹ K_(-α_i) F_i` and `τ(K_μ) = K_(-μ)` (`shapovalov_F_smul`, `shapovalov_E_smul`,
`shapovalov_K_smul`).
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

variable {C n} in
/-- A form with the defining properties of the q-Shapovalov form is the form
`(x, y) ↦ (bar x, y)` built from the polarization. -/
theorem _root_.QuantumGroup.IntegrableModule.Carrier.IsShapovalov.eq_barPolarization
    {B : IntegrableModule.RootForm C n →ₛₗ[ratFuncBar] IntegrableModule.RootForm C n →ₗ[RatFunc ℚ]
        RatFunc ℚ}
    (h : Carrier.IsShapovalov C n B) : B = barPolarization C n :=
  IntegrableModule.RootForm.eq_barPolarization C n B h.1 h.2.1 h.2.2.1

/-- The q-Shapovalov form has its defining properties. -/
theorem isShapovalov_shapovalov : Carrier.IsShapovalov C n (Carrier.shapovalov C n) :=
  (Carrier.existsUnique_isShapovalov C n).choose_spec.1

/-- The q-Shapovalov form is the only form with its defining properties. -/
theorem eq_shapovalov
    {B : IntegrableModule.RootForm C n →ₛₗ[ratFuncBar] IntegrableModule.RootForm C n →ₗ[RatFunc ℚ]
        RatFunc ℚ}
    (h : Carrier.IsShapovalov C n B) : B = Carrier.shapovalov C n := by
  rw [h.eq_barPolarization, (isShapovalov_shapovalov C n).eq_barPolarization]

/-- The q-Shapovalov form is `⟨x, y⟩ = (bar x, y)`, with `( , )` the polarization of `V(λ)`. -/
theorem shapovalov_apply (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n x y = polarization C n (bar C n x) y := by
  rw [(isShapovalov_shapovalov C n).eq_barPolarization, barPolarization_apply]

/-- `⟨v_λ, v_λ⟩ = 1`. -/
theorem shapovalov_vector : Carrier.shapovalov C n (vector C n) (vector C n) = 1 :=
  (isShapovalov_shapovalov C n).1

/-- `⟨F_i x, y⟩ = ⟨x, q_i⁻¹ K_i E_i y⟩`. -/
theorem shapovalov_opF (i : I) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (opF C n i x) y =
      Carrier.shapovalov C n x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i y)) :=
  (isShapovalov_shapovalov C n).2.1 i x y

/-- `⟨E_i x, y⟩ = ⟨x, q_i⁻¹ K_i⁻¹ F_i y⟩`. -/
theorem shapovalov_opE (i : I) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (opE C n i x) y =
      Carrier.shapovalov C n x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y)) :=
  (isShapovalov_shapovalov C n).2.2.1 i x y

/-- `⟨K_i x, y⟩ = ⟨x, K_i⁻¹ y⟩`. -/
theorem shapovalov_opK (i : I) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (opK C n i x) y = Carrier.shapovalov C n x (opKInv C n i y) :=
  (isShapovalov_shapovalov C n).2.2.2 i x y

/-- `⟨K_i⁻¹ x, y⟩ = ⟨x, K_i y⟩`. -/
theorem shapovalov_opKInv (i : I) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (opKInv C n i x) y = Carrier.shapovalov C n x (opK C n i y) := by
  have h := shapovalov_opK C n i (opKInv C n i x) (opK C n i y)
  rw [opK_opKInv, opKInv_opK] at h
  exact h.symm

/-- The q-Shapovalov form is antilinear in the first variable. -/
theorem shapovalov_smul_left (a : RatFunc ℚ) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (a • x) y = ratFuncBar a * Carrier.shapovalov C n x y := by
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]

/-- The q-Shapovalov form is linear in the second variable. -/
theorem shapovalov_smul_right (a : RatFunc ℚ) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n x (a • y) = a * Carrier.shapovalov C n x y := by
  rw [map_smul, smul_eq_mul]

/-- `⟨v_λ, y⟩` is the coefficient of `v_λ` in `y`. -/
theorem shapovalov_vector_left (y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (vector C n) y = counit C n y := by
  rw [shapovalov_apply, bar_vector, polarization_vector_left]

/-- `⟨x, v_λ⟩` is the bar of the coefficient of `v_λ` in `x`. -/
theorem shapovalov_vector_right (x : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n x (vector C n) = ratFuncBar (counit C n x) := by
  rw [shapovalov_apply, polarization_symm, polarization_vector_left, counit_bar]

/-- Vectors of different weights are orthogonal for the q-Shapovalov form. -/
theorem shapovalov_eq_zero_of_mem_weightSpace {ν ν' : I →₀ ℕ} {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (hy : y ∈ weightSpace C n ν') (h : ν ≠ ν') :
    Carrier.shapovalov C n x y = 0 := by
  rw [shapovalov_apply]
  have hbar : bar C n x ∈ weightSpace C n ν := by
    obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C n hx
    rw [bar_smul_vector]
    exact smul_vector_mem_weightSpace C n (LusztigAlgebraB.bar_mem_weightSpace C hP)
  exact polarization_eq_zero_of_mem_weightSpace C n hbar hy h

/-- The value `⟨F_i v_λ, F_i v_λ⟩ = 1 + q_i² + ⋯ + q_i^(2 (n i - 1))`, with `q_i = q ^ d i`. -/
theorem shapovalov_opF_vector (i : I) :
    Carrier.shapovalov C n (opF C n i (vector C n)) (opF C n i (vector C n)) =
      ∑ k ∈ Finset.range (n i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) := by
  have hQ : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hQ2 : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2 - 1 ≠ 0 := by
    rw [sub_ne_zero, ← pow_mul]
    exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero (C.d_pos i).ne' two_ne_zero)
  have hsum : (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2 - 1) *
      ∑ k ∈ Finset.range (n i), ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ (2 * k) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) ^ n i - 1 := by
    simp_rw [pow_mul]
    exact mul_geom_sum _ _
  rw [shapovalov_opF, opE_opF_vector, map_smul (opK C n i), opK_vector, smul_smul, smul_smul,
    map_smul, shapovalov_vector, smul_eq_mul, mul_one, ← mul_right_inj' hQ2, hsum, pow_mul]
  field_simp
  ring

/-- For `λ = 0` the q-Shapovalov form is `⟨x, y⟩ = bar (c x) * c y`, with `c` the coefficient of
`v_λ`. -/
theorem shapovalov_of_eq_zero (hn : ∀ i, n i = 0) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n x y = ratFuncBar (counit C n x) * counit C n y := by
  conv_lhs => rw [eq_counit_smul_vector_of_eq_zero C n hn x,
    eq_counit_smul_vector_of_eq_zero C n hn y]
  rw [shapovalov_smul_left, shapovalov_smul_right, shapovalov_vector, mul_one]

/-! ### Strings through the highest weight vector -/

/-- `K_i` acts on the highest weight vector as `q_i ^ n_i`, written with a power of the unit
`q_i`. -/
theorem opK_vector_zpow (i : I) :
    opK C n i (vector C n) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (n i : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • vector C n := by
  rw [opK_vector, LusztigAlgebraB.val_mk0_X_pow_zpow, ← zpow_natCast, Nat.cast_mul]

/-- `K_i` acts on `F_i ^ k v_λ` as `q_i ^ (n_i - 2 k)`. -/
theorem opK_opF_pow_vector (i : I) (k : ℕ) :
    opK C n i ((opF C n i ^ k) (vector C n)) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ ((n i : ℤ) - 2 * k) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • (opF C n i ^ k) (vector C n) :=
  Crystal.weight_pow_lower (opK_opF_of_eigen C n i) (opK_vector_zpow C n i) k

/-- `E_i F_i ^ (k + 1) v_λ = [k + 1]_i [n_i - k]_i F_i ^ k v_λ`. -/
theorem opE_opF_pow_succ_vector (i : I) (k : ℕ) :
    opE C n i ((opF C n i ^ (k + 1)) (vector C n)) =
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((k : ℤ) + 1) *
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((n i : ℤ) - k)) •
        (opF C n i ^ k) (vector C n) := by
  rw [Crystal.raise_pow_lower_succ (opK_opF_of_eigen C n i)
    (fun _ _ hx => opE_opF_sub C n i hx) (opK_vector_zpow C n i) k, opE_vector, map_zero,
    zero_add]

/-- The q-Shapovalov form on the string of `α_i` through the highest weight vector:
`⟨F_i ^ k v_λ, F_i ^ k v_λ⟩ = ∏_{s < k} q_i ^ (n_i - 2 s - 1) [s + 1]_i [n_i - s]_i`. -/
theorem shapovalov_opF_pow_vector (i : I) (k : ℕ) :
    Carrier.shapovalov C n ((opF C n i ^ k) (vector C n)) ((opF C n i ^ k) (vector C n)) =
      ∏ s ∈ Finset.range k,
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
            ((n i : ℤ) - 2 * s - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((s : ℤ) + 1) *
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              ((n i : ℤ) - s)) := by
  induction k with
  | zero =>
    rw [pow_zero, Module.End.one_apply, shapovalov_vector, Finset.range_zero, Finset.prod_empty]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h1 : (opF C n i ^ (k + 1)) (vector C n) = opF C n i ((opF C n i ^ k) (vector C n)) := by
      rw [pow_succ', Module.End.mul_apply]
    have h2 := shapovalov_opF C n i ((opF C n i ^ k) (vector C n))
      ((opF C n i ^ (k + 1)) (vector C n))
    rw [← h1] at h2
    have hs : ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ ((n i : ℤ) - 2 * k) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
          ((n i : ℤ) - 2 * k - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [LusztigAlgebraB.val_mk0_X_pow_zpow, LusztigAlgebraB.val_mk0_X_pow_zpow, ← zpow_natCast,
        ← zpow_neg, ← zpow_add₀ RatFunc.X_ne_zero]
      congr 1
      ring
    rw [h2, opE_opF_pow_succ_vector, (opK C n i).map_smul, opK_opF_pow_vector, smul_smul,
      smul_smul, map_smul, smul_eq_mul, ← hs]
    ring

/-- The q-Shapovalov form does not vanish on `F_i ^ k v_λ` for `k ≤ n_i = ⟨h_i, λ⟩`. -/
theorem shapovalov_opF_pow_vector_ne_zero (i : I) {k : ℕ} (hk : k ≤ n i) :
    Carrier.shapovalov C n ((opF C n i ^ k) (vector C n)) ((opF C n i ^ k) (vector C n)) ≠ 0 := by
  rw [shapovalov_opF_pow_vector]
  refine Finset.prod_ne_zero_iff.mpr fun s hs => mul_ne_zero (Units.ne_zero _) (mul_ne_zero
    (Crystal.qInt_ne_zero_of_not_root (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (by omega))
    (Crystal.qInt_ne_zero_of_not_root (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) ?_))
  have := Finset.mem_range.mp hs
  omega

/-! ### Two simple roots -/

/-- `K_i F_j v_λ = q ^ (d_i n_i - i·j) • F_j v_λ`. -/
theorem opK_opF_vector (i j : I) :
    opK C n i (opF C n j (vector C n)) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j)) •
        opF C n j (vector C n) := by
  rw [opK_of_mem_weightSpace C n i (opF_mem_weightSpace C n j (vector_mem_weightSpace C n)),
    zero_add, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]

/-- For `j ≠ i`: `E_i F_j F_i v_λ = [n_i]_i • F_j v_λ`. -/
theorem opE_opF_opF_vector_of_ne {i j : I} (h : j ≠ i) :
    opE C n i (opF C n j (opF C n i (vector C n))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹)) • opF C n j (vector C n) := by
  rw [opE_opF_of_ne C n h, opE_opF_vector, map_smul]

/-- For `j ≠ i`:
`⟨F_i F_j v_λ, F_j F_i v_λ⟩ = q_i⁻¹ q ^ (d_i n_i - i·j) [n_i]_i ⟨F_j v_λ, F_j v_λ⟩`. -/
theorem shapovalov_opF_opF_vector_of_ne {i j : I} (h : j ≠ i) :
    Carrier.shapovalov C n (opF C n i (opF C n j (vector C n)))
        (opF C n j (opF C n i (vector C n))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i) -
            ((RatFunc.X : RatFunc ℚ) ^ (C.d i * n i))⁻¹))) *
        ∑ k ∈ Finset.range (n j), ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ (2 * k) := by
  rw [shapovalov_opF, opE_opF_opF_vector_of_ne C n h, (opK C n i).map_smul, opK_opF_vector,
    smul_smul, smul_smul, map_smul, smul_eq_mul, shapovalov_opF_vector]
  ring

/-- `K_i⁻¹ F_j v_λ = q ^ (-(d_i n_i - i·j)) • F_j v_λ`. -/
theorem opKInv_opF_vector (i j : I) :
    opKInv C n i (opF C n j (vector C n)) =
      ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j))⁻¹ •
        opF C n j (vector C n) := by
  rw [opKInv_of_mem_weightSpace C n i (opF_mem_weightSpace C n j (vector_mem_weightSpace C n)),
    zero_add, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]

/-- For `j ≠ i`: `E_i F_i F_j v_λ = [n_i - a_ij]_i • F_j v_λ`, where `q_i ^ (n_i - a_ij)` is
`c = q ^ (d_i n_i - i·j)` and the quantum integer is `(c - c⁻¹) / (q_i - q_i⁻¹)`. -/
theorem opE_opF_opF_vector_self_of_ne {i j : I} (h : j ≠ i) :
    opE C n i (opF C n i (opF C n j (vector C n))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j) -
          ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j))⁻¹)) •
        opF C n j (vector C n) := by
  have h1 := opE_opF_sub_eq C n i (opF C n j (vector C n))
  rw [opE_opF_of_ne C n h, opE_vector, map_zero, map_zero, sub_zero, opK_opF_vector,
    opKInv_opF_vector, ← sub_smul, smul_smul] at h1
  exact h1

/-- For `j ≠ i`, with `c = q ^ (d_i n_i - i·j)`:
`⟨F_i F_j v_λ, F_i F_j v_λ⟩ = q_i⁻¹ c (c - c⁻¹) / (q_i - q_i⁻¹) ⟨F_j v_λ, F_j v_λ⟩`. -/
theorem shapovalov_opF_opF_vector_self_of_ne {i j : I} (h : j ≠ i) :
    Carrier.shapovalov C n (opF C n i (opF C n j (vector C n)))
        (opF C n i (opF C n j (vector C n))) =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
        (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j) *
        (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j) -
            ((RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * n i - C.pairing i j))⁻¹))) *
        ∑ k ∈ Finset.range (n j), ((RatFunc.X : RatFunc ℚ) ^ C.d j) ^ (2 * k) := by
  rw [shapovalov_opF, opE_opF_opF_vector_self_of_ne C n h, (opK C n i).map_smul,
    opK_opF_vector, smul_smul, smul_smul, map_smul, smul_eq_mul, shapovalov_opF_vector]
  ring

/-! ### The generators of the quantum group -/

/-- For the action of the quantum group on `V(λ)`, the q-Shapovalov form satisfies
`⟨F_i x, y⟩ = ⟨x, τ(F_i) y⟩` with `τ(F_i) = q_i⁻¹ K_(α_i) E_i`. -/
theorem shapovalov_F_smul (i : I) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x) y =
      Carrier.shapovalov C n x
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) *
            Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i)) • y) := by
  rw [smul_assoc, mul_smul]
  change Carrier.shapovalov C n (rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x) y =
    Carrier.shapovalov C n x (_ • rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _
      (rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ y))
  rw [rep_F, rep_E, rep_K_root, shapovalov_opF]

/-- For the action of the quantum group on `V(λ)`, the q-Shapovalov form satisfies
`⟨E_i x, y⟩ = ⟨x, τ(E_i) y⟩` with `τ(E_i) = q_i⁻¹ K_(-α_i) F_i`. -/
theorem shapovalov_E_smul (i : I) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i • x) y =
      Carrier.shapovalov C n x
        ((((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i) *
            Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (RootDatum.rootLattice C) i)) • y) := by
  rw [smul_assoc, mul_smul]
  change Carrier.shapovalov C n (rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x) y =
    Carrier.shapovalov C n x (_ • rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _
      (rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ y))
  rw [rep_F, rep_E, rep_K, opTorus_neg_root C n (RootDatum.rootLattice C) (rootWeight_root C n),
    shapovalov_opE]

/-- The operator `K_μ` of any lattice datum `R` and weight `wt` has the adjoint `K_(-μ)` for the
q-Shapovalov form: `⟨K_μ x, y⟩ = ⟨x, K_(-μ) y⟩`, since vectors of different weights are
orthogonal. -/
theorem shapovalov_opTorus {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)
    (μ : Λ) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (opTorus C n R wt μ x) y = Carrier.shapovalov C n x (opTorus C n R wt
        (-μ) y) := by
  have hx : x ∈ ⨆ ν, weightSpace C n ν := by
    rw [iSup_weightSpace]
    trivial
  have hy : y ∈ ⨆ ν, weightSpace C n ν := by
    rw [iSup_weightSpace]
    trivial
  refine Submodule.iSup_induction _ (motive := fun x =>
    Carrier.shapovalov C n (opTorus C n R wt μ x) y = Carrier.shapovalov C n x (opTorus C n R wt
        (-μ) y))
    hx (fun ν x hx => ?_) ?_ ?_
  · refine Submodule.iSup_induction _ (motive := fun y =>
      Carrier.shapovalov C n (opTorus C n R wt μ x) y = Carrier.shapovalov C n x (opTorus C n R wt
          (-μ) y))
      hy (fun ν' y hy => ?_) ?_ ?_
    · rw [opTorus_of_mem C n _ _ μ hx, opTorus_of_mem C n _ _ (-μ) hy, shapovalov_smul_left,
        shapovalov_smul_right]
      by_cases hνν' : ν = ν'
      · subst hνν'
        have h0 : torusExp C R wt (-μ) ν = -torusExp C R wt μ ν := by
          have h1 := torusExp_add C R wt μ (-μ) ν
          rw [add_neg_cancel, torusExp_zero] at h1
          omega
        rw [h0, map_zpow₀, ratFuncBar_X, inv_zpow, zpow_neg]
      · rw [shapovalov_eq_zero_of_mem_weightSpace C n hx hy hνν', mul_zero, mul_zero]
    · rw [map_zero, map_zero, map_zero]
    · intro y z hy hz
      rw [map_add, map_add, map_add, hy, hz]
  · rw [map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · intro x z hx hz
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hz]

/-- For the action of the quantum group on `V(λ)`, the q-Shapovalov form satisfies
`⟨K_μ x, y⟩ = ⟨x, τ(K_μ) y⟩` with `τ(K_μ) = K_(-μ)`, for every `μ` in the root lattice. -/
theorem shapovalov_K_smul (μ : I →₀ ℤ) (x y : IntegrableModule.RootForm C n) :
    Carrier.shapovalov C n (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) μ • x) y =
      Carrier.shapovalov C n x
        (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (-μ) • y) := by
  change Carrier.shapovalov C n (rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x) y =
    Carrier.shapovalov C n x (rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ y)
  rw [rep_K, rep_K]
  exact shapovalov_opTorus C n _ _ μ x y

end IntegrableModule.RootForm

end QuantumGroup
