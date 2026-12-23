import Canon.Lemmas.ModularData.Twist
import Canon.Lemmas.ModularGroup.ProjectiveLift

/-!
# The projective representation of `SL(2, ℤ)` given by modular data

By `ModularGroup.exists_projLift_of_matrix`, two invertible matrices `A`, `B` with `A ^ 4`
scalar and `(A * B) ^ 3` a scalar multiple of `A ^ 2` give exactly one homomorphism from
`SL(2, ℤ)` to the projective general linear group that sends `S = !![0, -1; 1, 0]` to the class
of `A` and `T = !![1, 1; 0, 1]` to the class of `B`.

For modular data `(S, θ)` in the hypothesis shapes of `Canon.Lemmas.ModularData.Twist` this is
applied to the pair `(S', diagonal θ)` with `S' x y = S (dual x) y`, the convention of
Bakalov–Kirillov, Rowell–Wang and Ng–Schauenburg (`dualS_mul_twist_pow_three`,
`dualS_pow_four`, `exists_projLift_twist`), for which `(S' * T) ^ 3 = τ⁺ • S' ^ 2`.
-/

namespace ModularData

open Finset Matrix
open scoped MatrixGroups

section General

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k]

/-- An invertible matrix that is a scalar multiple of the identity has trivial class in the
projective general linear group. -/
theorem mk_eq_one_of_coe_eq_smul_one {g : GL n k} {c : k} (h : (g : Matrix n n k) = c • 1) :
    ProjGenLinGroup.mk g = 1 := by
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  exact ⟨c, by rw [h, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- An invertible matrix with trivial class in the projective general linear group is a scalar
multiple of the identity. -/
theorem exists_coe_eq_smul_one_of_mk_eq_one {g : GL n k} (h : ProjGenLinGroup.mk g = 1) :
    ∃ c : k, (g : Matrix n n k) = c • 1 := by
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- Two invertible matrices with the same class in the projective general linear group differ
by a scalar. -/
theorem exists_coe_eq_smul_of_mk_eq_mk {g₁ g₂ : GL n k}
    (h : ProjGenLinGroup.mk g₁ = ProjGenLinGroup.mk g₂) :
    ∃ c : k, (g₁ : Matrix n n k) = c • (g₂ : Matrix n n k) := by
  have h1 : ProjGenLinGroup.mk (g₁ * g₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨c, hc⟩ := exists_coe_eq_smul_one_of_mk_eq_one h1
  refine ⟨c, ?_⟩
  have h2 : (g₁ : Matrix n n k) = ((g₁ * g₂⁻¹ : GL n k) : Matrix n n k) * (g₂ : Matrix n n k) := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  rw [h2, hc, Matrix.smul_mul, Matrix.one_mul]

/-- The relations of the modular group, read on matrices: if a homomorphism from `SL(2, ℤ)` to
the projective general linear group sends `S` and `T` to the classes of `A` and `B`, then
`(A B)³` is a scalar multiple of `A²` and `A⁴` is a scalar matrix. -/
theorem exists_smul_of_map_S_of_map_T (ρ : SL(2, ℤ) →* ProjGenLinGroup n k) {A B : GL n k}
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B) :
    (∃ c : k, ((A : Matrix n n k) * (B : Matrix n n k)) ^ 3 = c • (A : Matrix n n k) ^ 2) ∧
      ∃ c : k, (A : Matrix n n k) ^ 4 = c • (1 : Matrix n n k) := by
  obtain ⟨h₁, h₂⟩ := ModularGroup.map_relations ρ
  rw [hS, hT, ← map_mul, ← map_pow, ← map_pow] at h₁
  rw [hS, ← map_pow] at h₂
  obtain ⟨c, hc⟩ := exists_coe_eq_smul_of_mk_eq_mk h₁
  obtain ⟨c', hc'⟩ := exists_coe_eq_smul_one_of_mk_eq_one h₂
  refine ⟨⟨c, ?_⟩, ⟨c', ?_⟩⟩
  · simpa only [Units.val_pow_eq_pow_val, Units.val_mul] using hc
  · simpa only [Units.val_pow_eq_pow_val] using hc'

/-- Powers commute with relabelling the rows and columns of a square matrix along a
bijection. -/
theorem submatrix_equiv_pow {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m k)
    (e : n ≃ m) (r : ℕ) : M.submatrix e e ^ r = (M ^ r).submatrix e e := by
  induction r with
  | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
  | succ r ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]

omit [Fintype n] in
/-- A square matrix relabelled along a bijection is scalar exactly when the matrix is. -/
theorem submatrix_equiv_eq_smul_one_iff {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m k) (e : n ≃ m) (c : k) :
    M.submatrix e e = c • (1 : Matrix n n k) ↔ M = c • (1 : Matrix m m k) := by
  constructor
  · intro h
    ext x y
    have := congrFun (congrFun h (e.symm x)) (e.symm y)
    simpa [Matrix.one_apply] using this
  · intro h
    ext i j
    simp [h, Matrix.one_apply]

end General

section DualMatrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k] {dual : I → I}

/-- The matrix of the duality involution on labels: the entry at `(x, y)` is `1` when
`x = dual y` and `0` otherwise. -/
def dualMatrix (k : Type*) [Field k] (dual : I → I) : Matrix I I k :=
  Matrix.of fun x y => if x = dual y then 1 else 0

omit [Fintype I] in
/-- The entries of the matrix of the duality involution. -/
theorem dualMatrix_apply (x y : I) :
    dualMatrix k dual x y = if x = dual y then 1 else 0 := rfl

/-- Multiplying on the left by the matrix of the duality involution applies `dual` to the row
index. -/
theorem dualMatrix_mul_apply (hdual : Function.Involutive dual) (M : Matrix I I k) (x y : I) :
    (dualMatrix k dual * M) x y = M (dual x) y := by
  rw [Matrix.mul_apply, sum_eq_single (dual x)]
  · rw [dualMatrix_apply, if_pos (hdual x).symm, one_mul]
  · intro u _ hu
    rw [dualMatrix_apply, if_neg, zero_mul]
    intro h
    exact hu (by rw [h, hdual u])
  · intro h
    exact absurd (mem_univ _) h

/-- Multiplying on the right by the matrix of the duality involution applies `dual` to the
column index. -/
theorem mul_dualMatrix_apply (M : Matrix I I k) (x y : I) :
    (M * dualMatrix k dual) x y = M x (dual y) := by
  rw [Matrix.mul_apply, sum_eq_single (dual y)]
  · rw [dualMatrix_apply, if_pos rfl, mul_one]
  · intro u _ hu
    rw [dualMatrix_apply, if_neg hu, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- The matrix of an involution squares to the identity. -/
theorem dualMatrix_mul_self (hdual : Function.Involutive dual) :
    dualMatrix k dual * dualMatrix k dual = 1 := by
  ext x y
  rw [dualMatrix_mul_apply hdual, dualMatrix_apply, Matrix.one_apply]
  by_cases h : x = y
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg]
    intro h'
    exact h (hdual.injective h')

/-- The matrix of the duality involution commutes with a matrix that is invariant under
applying `dual` to both indices. -/
theorem dualMatrix_comm (hdual : Function.Involutive dual) {M : Matrix I I k}
    (hM : ∀ x y, M (dual x) (dual y) = M x y) :
    dualMatrix k dual * M = M * dualMatrix k dual := by
  ext x y
  rw [dualMatrix_mul_apply hdual, mul_dualMatrix_apply, ← hM x (dual y), hdual y]

/-- Matrix algebra behind the second modular pair: if `E` is an involution commuting with `S`
and `P`, `S * S = D • E`, `Q` is inverse to `P`, and `S * Q * S = τ⁻ • (P * S * P)` with
`τ⁺ * τ⁻ = D ≠ 0`, then `S * P * S = τ⁺ • (Q * (S * E) * Q)`. -/
theorem mul_mul_eq_smul_of_inv {S P Q E : Matrix I I k} {D τp τm : k}
    (hE2 : E * E = 1) (hES : E * S = S * E) (hEP : E * P = P * E)
    (hSS : S * S = D • E) (hSQS : S * Q * S = τm • (P * S * P))
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hτ : τp * τm = D) (hD : D ≠ 0) :
    S * P * S = τp • (Q * (S * E) * Q) := by
  have hPE : P * E = E * P := hEP.symm
  have hSE : S * E = E * S := hES.symm
  have hYW : S * P * S * (S * Q * S) = (D ^ 2) • (1 : Matrix I I k) := by
    calc S * P * S * (S * Q * S) = S * P * (S * S) * Q * S := by simp only [Matrix.mul_assoc]
      _ = D • (S * (P * E) * Q * S) := by
          rw [hSS]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = D • (S * E * (P * Q) * S) := by rw [hPE]; simp only [Matrix.mul_assoc]
      _ = D • (S * (E * S)) := by rw [hPQ, Matrix.mul_one, Matrix.mul_assoc]
      _ = D • (S * S * E) := by rw [← hSE, Matrix.mul_assoc]
      _ = D • (D • (E * E)) := by rw [hSS, Matrix.smul_mul]
      _ = (D ^ 2) • (1 : Matrix I I k) := by rw [hE2, smul_smul, sq]
  have hZW : τp • (Q * (S * E) * Q) * (S * Q * S) = (D ^ 2) • (1 : Matrix I I k) := by
    calc τp • (Q * (S * E) * Q) * (S * Q * S)
        = τp • (Q * (S * E) * Q * (τm • (P * S * P))) := by rw [hSQS, Matrix.smul_mul]
      _ = (τp * τm) • (Q * S * E * (Q * P) * S * P) := by
          rw [Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
      _ = D • (Q * S * (E * S) * P) := by
          rw [hτ, hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D • (Q * (S * S) * E * P) := by rw [← hSE]; simp only [Matrix.mul_assoc]
      _ = D • (D • (Q * (E * E) * P)) := by
          rw [hSS]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (D ^ 2) • (1 : Matrix I I k) := by
          rw [hE2, Matrix.mul_one, hQP, smul_smul, sq]
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hinv : (S * Q * S) * ((D ^ 2)⁻¹ • (S * P * S)) = 1 := by
    rw [mul_eq_one_comm, Matrix.smul_mul, hYW, smul_smul, inv_mul_cancel₀ hD2, one_smul]
  calc S * P * S = (D ^ 2) • (1 : Matrix I I k) * ((D ^ 2)⁻¹ • (S * P * S)) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hD2, one_smul,
          Matrix.one_mul]
    _ = τp • (Q * (S * E) * Q) * ((S * Q * S) * ((D ^ 2)⁻¹ • (S * P * S))) := by
        rw [← hZW, Matrix.mul_assoc]
    _ = τp • (Q * (S * E) * Q) := by rw [hinv, Matrix.mul_one]

/-- Matrix algebra behind the second modular pair, continued: under the hypotheses of
`mul_mul_eq_smul_of_inv`, `(S * E * P) ^ 3 = τ⁺ • (S * E) ^ 2`. -/
theorem mul_mul_pow_three_of_inv {S P Q E : Matrix I I k} {D τp τm : k}
    (hE2 : E * E = 1) (hES : E * S = S * E) (hEP : E * P = P * E)
    (hSS : S * S = D • E) (hSQS : S * Q * S = τm • (P * S * P))
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hτ : τp * τm = D) (hD : D ≠ 0) :
    (S * E * P) ^ 3 = τp • (S * E) ^ 2 := by
  have hPE : P * E = E * P := hEP.symm
  have hSE : S * E = E * S := hES.symm
  have hSPS := mul_mul_eq_smul_of_inv hE2 hES hEP hSS hSQS hPQ hQP hτ hD
  have h2 : (S * E) ^ 2 = D • E := by
    calc (S * E) ^ 2 = S * (E * S) * E := by rw [sq]; simp only [Matrix.mul_assoc]
      _ = S * S * (E * E) := by rw [← hSE]; simp only [Matrix.mul_assoc]
      _ = D • E := by rw [hE2, Matrix.mul_one, hSS]
  calc (S * E * P) ^ 3 = S * (E * P) * S * (E * P) * S * (E * P) := by
        rw [pow_succ, sq]; simp only [Matrix.mul_assoc]
    _ = S * P * (E * S) * P * (E * S) * P * E := by rw [← hPE]; simp only [Matrix.mul_assoc]
    _ = S * P * S * (E * P) * S * (E * P) * E := by rw [← hSE]; simp only [Matrix.mul_assoc]
    _ = S * P * S * P * (E * S) * P * (E * E) := by rw [← hPE]; simp only [Matrix.mul_assoc]
    _ = S * P * S * P * S * (E * P) := by
        rw [hE2, Matrix.mul_one, ← hSE]; simp only [Matrix.mul_assoc]
    _ = S * P * S * (P * S * P) * E := by rw [← hPE]; simp only [Matrix.mul_assoc]
    _ = τp • (Q * (S * E) * Q * (P * S * P)) * E := by rw [hSPS, Matrix.smul_mul]
    _ = τp • (Q * S * E * (Q * P) * S * P) * E := by simp only [Matrix.mul_assoc]
    _ = τp • (Q * (S * (E * S)) * P) * E := by
        rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = τp • (Q * (S * S * E) * P) * E := by rw [← hSE]; simp only [Matrix.mul_assoc]
    _ = τp • (D • (Q * (E * E) * P)) * E := by
        rw [hSS]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = τp • (S * E) ^ 2 := by
        rw [hE2, Matrix.mul_one, hQP, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

end DualMatrix

section ModularPair

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d θ : I → k}

/-- The diagonal matrix of the twists is invariant under the duality involution. -/
theorem dualMatrix_comm_diagonal (hdual : Function.Involutive dual)
    (hθdual : ∀ x, θ (dual x) = θ x) :
    dualMatrix k dual * Matrix.diagonal θ = Matrix.diagonal θ * dualMatrix k dual := by
  refine dualMatrix_comm hdual fun x y => ?_
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · rw [if_pos h, if_pos (by rw [h]), hθdual]
  · rw [if_neg h, if_neg fun h' => h (hdual.injective h')]

/-- Proposition 8.14.2 in matrix form: `S * S = dim • E`, with `E` the matrix of the duality
involution. -/
theorem S_mul_S_eq_smul_dualMatrix (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    S * S = (∑ x, d x ^ 2) • dualMatrix k dual := by
  ext y z
  rw [S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1,
    Matrix.smul_apply, dualMatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The matrix `S' = (S (dual x) y)` is inverse to `S` up to the scalar `dim`:
`S * S' = dim • 1`. -/
theorem S_mul_dualS (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    S * (Matrix.of fun x y => S (dual x) y) = (∑ x, d x ^ 2) • (1 : Matrix I I k) := by
  have hE : (Matrix.of fun x y => S (dual x) y) = dualMatrix k dual * S := by
    ext x y
    rw [dualMatrix_mul_apply hdual, Matrix.of_apply]
  rw [hE, dualMatrix_comm hdual hSdual, ← Matrix.mul_assoc,
    S_mul_S_eq_smul_dualMatrix hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1,
    Matrix.smul_mul, dualMatrix_mul_self hdual]

/-- The matrix identity behind Theorem 8.16.1: `S * T⁻¹ * S = τ⁻ • (T * S * T)` with `T` the
diagonal matrix of the twists. -/
theorem S_mul_inv_twist_mul_S (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) :
    S * Matrix.diagonal (fun v => (θ v)⁻¹) * S
      = (∑ v, (θ v)⁻¹ * d v ^ 2) • (Matrix.diagonal θ * S * Matrix.diagonal θ) := by
  ext x y
  rw [S_mul_T_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 hθ hθdual
    hθ1 hθ0, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
  ring

/-- The diagonal matrices of the twists and of their inverses are inverse to each other. -/
theorem diagonal_mul_diagonal_inv (hθ0 : ∀ x, θ x ≠ 0) :
    Matrix.diagonal θ * Matrix.diagonal (fun v => (θ v)⁻¹) = (1 : Matrix I I k) := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact mul_inv_cancel₀ (hθ0 v)

/-- The diagonal matrices of the inverse twists and of the twists are inverse to each other. -/
theorem diagonal_inv_mul_diagonal (hθ0 : ∀ x, θ x ≠ 0) :
    Matrix.diagonal (fun v => (θ v)⁻¹) * Matrix.diagonal θ = (1 : Matrix I I k) := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact inv_mul_cancel₀ (hθ0 v)

/-- The second modular pair: with `S' = S * E` (so `S' x y = S x (dual y)`) and `T` the diagonal
matrix of the twists, `(S' * T) ^ 3 = τ⁺ • S' ^ 2`, where `τ⁺ = ∑ x, θ x * d x ^ 2`. -/
theorem dualS_mul_twist_pow_three (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) :
    (S * dualMatrix k dual * Matrix.diagonal θ) ^ 3
      = (∑ v, θ v * d v ^ 2) • (S * dualMatrix k dual) ^ 2 :=
  mul_mul_pow_three_of_inv (dualMatrix_mul_self hdual) (dualMatrix_comm hdual hSdual)
    (dualMatrix_comm_diagonal hdual hθdual)
    (S_mul_S_eq_smul_dualMatrix hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1)
    (S_mul_inv_twist_mul_S hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 hθ hθdual
      hθ1 hθ0)
    (diagonal_mul_diagonal_inv hθ0) (diagonal_inv_mul_diagonal hθ0)
    (gaussSum_mul_gaussSum hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 hθ hθ1 hθ0)
    (sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1)

/-- The fourth power of `S' = S * E` is the square of the global dimension times the identity
matrix. -/
theorem dualS_pow_four (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    (S * dualMatrix k dual) ^ 4 = (∑ x, d x ^ 2) ^ 2 • (1 : Matrix I I k) := by
  have hE2 := dualMatrix_mul_self (k := k) hdual
  have hES := dualMatrix_comm hdual hSdual
  have hSS := S_mul_S_eq_smul_dualMatrix hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd
    hddual hd1
  have h2 : (S * dualMatrix k dual) ^ 2 = (∑ x, d x ^ 2) • dualMatrix k dual := by
    calc (S * dualMatrix k dual) ^ 2
        = S * (dualMatrix k dual * S) * dualMatrix k dual := by
          rw [sq]; simp only [Matrix.mul_assoc]
      _ = S * S * (dualMatrix k dual * dualMatrix k dual) := by
          rw [hES]; simp only [Matrix.mul_assoc]
      _ = (∑ x, d x ^ 2) • dualMatrix k dual := by rw [hE2, Matrix.mul_one, hSS]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, sq, Matrix.smul_mul, Matrix.mul_smul, hE2,
    smul_smul, sq]

/-- **The projective representation in the convention `t ↦ diagonal θ`.** For modular data
there are invertible matrices `A`, `B` with `A x y = S (dual x) y` and `B = diagonal θ`, and
exactly one homomorphism from `SL(2, ℤ)` to the projective general linear group sends
`S = !![0, -1; 1, 0]` to the class of `A` and `T = !![1, 1; 0, 1]` to the class of `B`. -/
theorem exists_projLift_twist (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) :
    ∃ A B : GL I k, (∀ x y, (A : Matrix I I k) x y = S (dual x) y) ∧
      (B : Matrix I I k) = Matrix.diagonal θ ∧
      ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup I k,
        ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  have hdim := sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  have hτ := gaussSum_mul_gaussSum hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 hθ hθ1 hθ0
  have hτ0 : ∑ x, θ x * d x ^ 2 ≠ 0 := fun h => hdim (by rw [← hτ, h, zero_mul])
  have hB : IsUnit (Matrix.diagonal θ : Matrix I I k) :=
    IsUnit.of_mul_eq_one _ (diagonal_mul_diagonal_inv hθ0)
  obtain ⟨A, B, hA, hB', hρ⟩ := ModularGroup.exists_projLift_of_matrix
    (S * dualMatrix k dual) (Matrix.diagonal θ) _ _ hτ0 (pow_ne_zero 2 hdim) hB
    (dualS_mul_twist_pow_three hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 hθ
      hθdual hθ1 hθ0)
    (dualS_pow_four hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1)
  refine ⟨A, B, fun x y => ?_, hB', hρ⟩
  rw [hA, mul_dualMatrix_apply, ← hSdual x (dual y), hdual y]

end ModularPair

end ModularData
