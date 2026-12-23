/-
The divided powers on the tensor square of the fundamental module of quantum `sl₂`.
-/
import Canon.QuantumSl2.Lusztig
import Canon.Lemmas.QuantumSl2.BraidImage

/-!
# The tensor square of the fundamental module with its divided powers

On `V ⊗ V`, for the fundamental module `V` of quantum `sl₂`, the divided powers of Lusztig's
form of order two are given explicitly and those of higher order vanish.  The invariant vector
and the invariant form of `V ⊗ V` therefore commute with all the divided powers
(`QuantumSl2.LusztigModule.coev_mem_homSubmodule`, `QuantumSl2.LusztigModule.ev_mem_homSubmodule`).
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

namespace LusztigModule

section StdSquare

variable (q : kˣ)

/-- On the fundamental module `E^(0) = 1`. -/
private theorem std_divE_zero : (std q).divE 0 = 1 := rfl

/-- On the fundamental module `E^(1) = E`. -/
private theorem std_divE_one : (std q).divE 1 = (std q).obj.E := rfl

/-- On the fundamental module `E^(r) = 0` for `r ≥ 2`. -/
private theorem std_divE_of_two_le {r : ℕ} (hr : 2 ≤ r) : (std q).divE r = 0 := by
  change (if r = 0 then 1 else if r = 1 then (stdModule q).E else 0) = 0
  rw [if_neg (by omega), if_neg (by omega)]

/-- On the fundamental module `F^(0) = 1`. -/
private theorem std_divF_zero : (std q).divF 0 = 1 := rfl

/-- On the fundamental module `F^(1) = F`. -/
private theorem std_divF_one : (std q).divF 1 = (std q).obj.F := rfl

/-- On the fundamental module `F^(r) = 0` for `r ≥ 2`. -/
private theorem std_divF_of_two_le {r : ℕ} (hr : 2 ≤ r) : (std q).divF r = 0 := by
  change (if r = 0 then 1 else if r = 1 then (stdModule q).F else 0) = 0
  rw [if_neg (by omega), if_neg (by omega)]

/-- On `V ⊗ V` the divided power `E^(0)` is the identity. -/
theorem tensorDivE_std_zero : tensorDivE (std q) (std q) 0 = 1 := by
  rw [tensorDivE, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, std_divE_zero, mul_zero,
    pow_zero, one_smul, pow_zero, Matrix.mul_one, Matrix.one_kronecker_one]

/-- On `V ⊗ V` the divided power `E^(1)` is the action `E ⊗ K + 1 ⊗ E` of `E`. -/
theorem tensorDivE_std_one :
    tensorDivE (std q) (std q) 1 = ((std q).obj ⊗ (std q).obj).E := by
  rw [tensorDivE]
  have h : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  rw [h, Finset.sum_pair (by decide), std_divE_zero, std_divE_one, mul_zero, zero_mul, pow_zero,
    one_smul, one_smul, pow_zero, Matrix.mul_one, pow_one, Matrix.one_mul, add_comm]
  rfl

/-- On `V ⊗ V` the divided power `E^(2)` is `q E ⊗ E K`. -/
theorem tensorDivE_std_two :
    tensorDivE (std q) (std q) 2 =
      (q : k) • ((std q).obj.E ⊗ₖ ((std q).obj.E * (std q).obj.K)) := by
  rw [tensorDivE]
  have h : Finset.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    std_divE_of_two_le q (le_refl 2), std_divE_one, Matrix.zero_mul, Matrix.kronecker_zero,
    smul_zero, zero_add, Matrix.zero_kronecker, smul_zero, add_zero, mul_one, pow_one, pow_one]

/-- On `V ⊗ V` the divided powers `E^(r)` vanish for `r ≥ 3`. -/
theorem tensorDivE_std_of_three_le {r : ℕ} (hr : 3 ≤ r) : tensorDivE (std q) (std q) r = 0 := by
  rw [tensorDivE]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.1 2 with h1 | h1
  · rw [std_divE_of_two_le q (r := p.2) (by omega), Matrix.zero_mul, Matrix.kronecker_zero,
      smul_zero]
  · rw [std_divE_of_two_le q h1, Matrix.zero_kronecker, smul_zero]

/-- On `V ⊗ V` the divided power `F^(0)` is the identity. -/
theorem tensorDivF_std_zero : tensorDivF (std q) (std q) 0 = 1 := by
  rw [tensorDivF, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, std_divF_zero, mul_zero,
    pow_zero, one_smul, pow_zero, Matrix.mul_one, Matrix.one_kronecker_one]

/-- On `V ⊗ V` the divided power `F^(1)` is the action `F ⊗ 1 + K⁻¹ ⊗ F` of `F`. -/
theorem tensorDivF_std_one :
    tensorDivF (std q) (std q) 1 = ((std q).obj ⊗ (std q).obj).F := by
  rw [tensorDivF]
  have h : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  rw [h, Finset.sum_pair (by decide), std_divF_zero, std_divF_one, mul_zero, zero_mul, pow_zero,
    one_smul, one_smul, pow_zero, Matrix.mul_one, pow_one, Matrix.one_mul, add_comm]
  rfl

/-- On `V ⊗ V` the divided power `F^(2)` is `q F K⁻¹ ⊗ F`. -/
theorem tensorDivF_std_two :
    tensorDivF (std q) (std q) 2 =
      (q : k) • (((std q).obj.F * (std q).obj.Kinv) ⊗ₖ (std q).obj.F) := by
  rw [tensorDivF]
  have h : Finset.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    std_divF_of_two_le q (le_refl 2), std_divF_one, Matrix.zero_mul, Matrix.kronecker_zero,
    smul_zero, zero_add, Matrix.zero_kronecker, smul_zero, add_zero, mul_one, pow_one, pow_one]

/-- On `V ⊗ V` the divided powers `F^(r)` vanish for `r ≥ 3`. -/
theorem tensorDivF_std_of_three_le {r : ℕ} (hr : 3 ≤ r) : tensorDivF (std q) (std q) r = 0 := by
  rw [tensorDivF]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases Nat.lt_or_ge p.1 2 with h1 | h1
  · rw [std_divF_of_two_le q (r := p.2) (by omega), Matrix.kronecker_zero, smul_zero]
  · rw [std_divF_of_two_le q h1, Matrix.zero_mul, Matrix.zero_kronecker, smul_zero]

/-- The entries of `E ⊗ E K` on `V ⊗ V`: it sends `v₁ ⊗ v₁` to `q⁻¹ v₀ ⊗ v₀` and the other basis
vectors to `0`. -/
theorem stdModule_E_kronecker_E_mul_K_apply (i j a b : Fin 2) :
    ((stdModule q).E ⊗ₖ ((stdModule q).E * (stdModule q).K)) (i, j) (a, b) =
      if i = 0 ∧ j = 0 ∧ a = 1 ∧ b = 1 then ((q⁻¹ : kˣ) : k) else 0 := by
  have h : ((stdModule q).E ⊗ₖ ((stdModule q).E * (stdModule q).K)) (i, j) (a, b) =
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) i a *
        ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) *
          !![(q : k), 0; 0, ((q⁻¹ : kˣ) : k)]) j b := by
    rw [← stdModule_K]
    rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- The entries of `F K⁻¹ ⊗ F` on `V ⊗ V`: it sends `v₀ ⊗ v₀` to `q⁻¹ v₁ ⊗ v₁` and the other basis
vectors to `0`. -/
theorem stdModule_F_mul_Kinv_kronecker_F_apply (i j a b : Fin 2) :
    (((stdModule q).F * (stdModule q).Kinv) ⊗ₖ (stdModule q).F) (i, j) (a, b) =
      if i = 1 ∧ j = 1 ∧ a = 0 ∧ b = 0 then ((q⁻¹ : kˣ) : k) else 0 := by
  have hK : (stdModule q).Kinv = !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)] := by
    have h : (stdModule q).Kinv =
        Matrix.diagonal fun i : Fin 2 => ((q ^ (-(![1, -1] : Fin 2 → ℤ) i) : kˣ) : k) := rfl
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h : (((stdModule q).F * (stdModule q).Kinv) ⊗ₖ (stdModule q).F) (i, j) (a, b) =
      ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) *
          !![((q⁻¹ : kˣ) : k), 0; 0, (q : k)]) i a *
        (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) j b := by
    rw [← hK]
    rfl
  rw [h]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

end StdSquare

/-- The divided power `E^(r)` on `V ⊗ V`, as a matrix on the basis `v_i ⊗ v_j`. -/
abbrev sqDivE (q : kˣ) (r : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  tensorDivE (std q) (std q) r

/-- The divided power `F^(r)` on `V ⊗ V`, as a matrix on the basis `v_i ⊗ v_j`. -/
abbrev sqDivF (q : kˣ) (r : ℕ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  tensorDivF (std q) (std q) r

/-- The matrix of `E` on `V ⊗ V`. -/
abbrev sqE (q : kˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (stdModule q ⊗ stdModule q).E

/-- The matrix of `F` on `V ⊗ V`. -/
abbrev sqF (q : kˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (stdModule q ⊗ stdModule q).F

/-- The matrix `E ⊗ E K` on `V ⊗ V`. -/
abbrev sqEEK (q : kˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  (stdModule q).E ⊗ₖ ((stdModule q).E * (stdModule q).K)

/-- The matrix `F K⁻¹ ⊗ F` on `V ⊗ V`. -/
abbrev sqFKF (q : kˣ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  ((stdModule q).F * (stdModule q).Kinv) ⊗ₖ (stdModule q).F

/-- The second divided power of `E` on `V ⊗ V` kills the invariant vector. -/
theorem sqDivE_two_mul_coevMatrix (q : kˣ) : sqDivE q 2 * coevMatrix q = 0 := by
  have h2 : sqDivE q 2 = (q : k) • sqEEK q := tensorDivE_std_two q
  have hD : ∀ x y : Fin 2 × Fin 2, sqEEK q x y =
      if x.1 = 0 ∧ x.2 = 0 ∧ y.1 = 1 ∧ y.2 = 1 then ((q⁻¹ : kˣ) : k) else 0 :=
    fun x y => stdModule_E_kronecker_E_mul_K_apply q x.1 x.2 y.1 y.2
  have h : sqEEK q * coevMatrix q = 0 := by
    ext ⟨i, j⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hD, coevMatrix,
      Matrix.of_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [h2, Matrix.smul_mul, h, smul_zero]

/-- The second divided power of `F` on `V ⊗ V` kills the invariant vector. -/
theorem sqDivF_two_mul_coevMatrix (q : kˣ) : sqDivF q 2 * coevMatrix q = 0 := by
  have h2 : sqDivF q 2 = (q : k) • sqFKF q := tensorDivF_std_two q
  have hD : ∀ x y : Fin 2 × Fin 2, sqFKF q x y =
      if x.1 = 1 ∧ x.2 = 1 ∧ y.1 = 0 ∧ y.2 = 0 then ((q⁻¹ : kˣ) : k) else 0 :=
    fun x y => stdModule_F_mul_Kinv_kronecker_F_apply q x.1 x.2 y.1 y.2
  have h : sqFKF q * coevMatrix q = 0 := by
    ext ⟨i, j⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hD, coevMatrix,
      Matrix.of_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [h2, Matrix.smul_mul, h, smul_zero]

/-- The invariant form on `V ⊗ V` kills the second divided power of `E`. -/
theorem evMatrix_mul_sqDivE_two (q : kˣ) : evMatrix q * sqDivE q 2 = 0 := by
  have h2 : sqDivE q 2 = (q : k) • sqEEK q := tensorDivE_std_two q
  have hD : ∀ x y : Fin 2 × Fin 2, sqEEK q x y =
      if x.1 = 0 ∧ x.2 = 0 ∧ y.1 = 1 ∧ y.2 = 1 then ((q⁻¹ : kˣ) : k) else 0 :=
    fun x y => stdModule_E_kronecker_E_mul_K_apply q x.1 x.2 y.1 y.2
  have h : evMatrix q * sqEEK q = 0 := by
    ext ⟨⟩ ⟨a, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hD, evMatrix,
      Matrix.of_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> simp
  rw [h2, Matrix.mul_smul, h, smul_zero]

/-- The invariant form on `V ⊗ V` kills the second divided power of `F`. -/
theorem evMatrix_mul_sqDivF_two (q : kˣ) : evMatrix q * sqDivF q 2 = 0 := by
  have h2 : sqDivF q 2 = (q : k) • sqFKF q := tensorDivF_std_two q
  have hD : ∀ x y : Fin 2 × Fin 2, sqFKF q x y =
      if x.1 = 1 ∧ x.2 = 1 ∧ y.1 = 0 ∧ y.2 = 0 then ((q⁻¹ : kˣ) : k) else 0 :=
    fun x y => stdModule_F_mul_Kinv_kronecker_F_apply q x.1 x.2 y.1 y.2
  have h : evMatrix q * sqFKF q = 0 := by
    ext ⟨⟩ ⟨a, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hD, evMatrix,
      Matrix.of_apply, Matrix.zero_apply]
    fin_cases a <;> fin_cases b <;> simp
  rw [h2, Matrix.mul_smul, h, smul_zero]

/-- The invariant vector of `V ⊗ V` commutes with the divided powers: it is a morphism of weight
modules with divided powers from the unit. -/
theorem coev_mem_homSubmodule (q : kˣ) :
    coev q ∈ homSubmodule (𝟙_ (LusztigModule q)) (std q ⊗ std q) := by
  intro r
  have hE : coevMatrix q * (0 : Matrix Unit Unit k) = sqE q * coevMatrix q := (coev q).2.1
  have hF : coevMatrix q * (0 : Matrix Unit Unit k) = sqF q * coevMatrix q := (coev q).2.2.1
  change coevMatrix q * (if r = 0 then (1 : Matrix Unit Unit k) else 0) =
      sqDivE q r * coevMatrix q ∧
    coevMatrix q * (if r = 0 then (1 : Matrix Unit Unit k) else 0) = sqDivF q r * coevMatrix q
  rcases Nat.lt_or_ge r 3 with hr | hr
  · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · have h1 : sqDivE q 0 = 1 := tensorDivE_std_zero q
      have h2 : sqDivF q 0 = 1 := tensorDivF_std_zero q
      rw [if_pos rfl, h1, h2, Matrix.mul_one, Matrix.one_mul]
      exact ⟨rfl, rfl⟩
    · have h1 : sqDivE q 1 = sqE q := tensorDivE_std_one q
      have h2 : sqDivF q 1 = sqF q := tensorDivF_std_one q
      rw [if_neg (by omega), h1, h2]
      exact ⟨hE, hF⟩
    · rw [if_neg (by omega), sqDivE_two_mul_coevMatrix, sqDivF_two_mul_coevMatrix,
        Matrix.mul_zero]
      exact ⟨rfl, rfl⟩
  · have h1 : sqDivE q r = 0 := tensorDivE_std_of_three_le q hr
    have h2 : sqDivF q r = 0 := tensorDivF_std_of_three_le q hr
    rw [if_neg (by omega), h1, h2, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨rfl, rfl⟩

/-- The invariant form of `V ⊗ V` commutes with the divided powers: it is a morphism of weight
modules with divided powers to the unit. -/
theorem ev_mem_homSubmodule (q : kˣ) :
    ev q ∈ homSubmodule (std q ⊗ std q) (𝟙_ (LusztigModule q)) := by
  intro r
  have hE : evMatrix q * sqE q = (0 : Matrix Unit Unit k) * evMatrix q := (ev q).2.1
  have hF : evMatrix q * sqF q = (0 : Matrix Unit Unit k) * evMatrix q := (ev q).2.2.1
  change evMatrix q * sqDivE q r = (if r = 0 then (1 : Matrix Unit Unit k) else 0) * evMatrix q ∧
    evMatrix q * sqDivF q r = (if r = 0 then (1 : Matrix Unit Unit k) else 0) * evMatrix q
  rcases Nat.lt_or_ge r 3 with hr | hr
  · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    · have h1 : sqDivE q 0 = 1 := tensorDivE_std_zero q
      have h2 : sqDivF q 0 = 1 := tensorDivF_std_zero q
      rw [if_pos rfl, h1, h2, Matrix.mul_one, Matrix.one_mul]
      exact ⟨rfl, rfl⟩
    · have h1 : sqDivE q 1 = sqE q := tensorDivE_std_one q
      have h2 : sqDivF q 1 = sqF q := tensorDivF_std_one q
      rw [if_neg (by omega), h1, h2]
      exact ⟨hE, hF⟩
    · rw [if_neg (by omega), evMatrix_mul_sqDivE_two, evMatrix_mul_sqDivF_two,
        Matrix.zero_mul]
      exact ⟨rfl, rfl⟩
  · have h1 : sqDivE q r = 0 := tensorDivE_std_of_three_le q hr
    have h2 : sqDivF q r = 0 := tensorDivF_std_of_three_le q hr
    rw [if_neg (by omega), h1, h2, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨rfl, rfl⟩

end LusztigModule

end QuantumSl2
