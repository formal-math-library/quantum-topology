import Canon.Lemmas.ModularData.SMatrix

/-!
# Linear algebra of twists and Gauss sums

The numerical content of Etingof–Gelaki–Nikshych–Ostrik, Sections 8.15 and 8.16.  In addition
to the data of `Canon.Lemmas.ModularData.SMatrix` we are given a function `θ : I → k` (the
twists) related to the matrix `S` by `θ x * θ y * S x y = ∑ z, N x y z * (θ z * d z)`
(formula (8.48)).  Writing `τ⁺ = ∑ x, θ x * d x ^ 2` and `τ⁻ = ∑ x, (θ x)⁻¹ * d x ^ 2` for the
Gauss sums and `T` for the diagonal matrix with entries `(θ x)⁻¹`, we prove Lemma 8.15.3,
Proposition 8.15.4, Corollary 8.15.5 and the two matrix identities `(S * T) ^ 3 = τ⁻ • (S * S)`
and `(S * S) * (S * S) = (∑ x, d x ^ 2) ^ 2 • 1` of Theorem 8.16.1.
-/

namespace ModularData

open Finset Matrix

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I k} {d θ : I → k}

omit [DecidableEq I] in
/-- Lemma 8.15.3 (formula (8.58)), written without inverses:
`θ y * ∑ x, θ x * d x * S x y = d y * τ⁺`. -/
theorem theta_mul_sum_theta_dim_S
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z)) (y : I) :
    θ y * ∑ x, θ x * d x * S x y = d y * ∑ z, θ z * d z ^ 2 := by
  calc θ y * ∑ x, θ x * d x * S x y
      = ∑ x, ∑ z, (N z (dual y) x : k) * d x * (θ z * d z) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have h1 : θ y * (θ x * d x * S x y) = d x * (θ x * θ y * S x y) := by ring
        rw [h1, hθ x y, mul_sum]
        exact sum_congr rfl fun z _ => by rw [hfrob x y z]; ring
    _ = ∑ z, (∑ x, (N z (dual y) x : k) * d x) * (θ z * d z) := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [sum_mul]
    _ = d y * ∑ z, θ z * d z ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [← dim_mul_dim_eq_sum hS hsymm hone hd1 z (dual y), hddual]
        ring

/-- Proposition 8.15.4 (formula (8.59)): for invertible `S`, the product of the two Gauss sums
is the global dimension `∑ x, d x ^ 2`. -/
theorem gaussSum_mul_gaussSum (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) :
    (∑ x, θ x * d x ^ 2) * ∑ x, (θ x)⁻¹ * d x ^ 2 = ∑ x, d x ^ 2 := by
  have h58 : ∀ y, ∑ x, θ x * d x * S x y = (θ y)⁻¹ * d y * ∑ z, θ z * d z ^ 2 := by
    intro y
    have h := theta_mul_sum_theta_dim_S hfrob hS hsymm hone hddual hd1 hθ y
    have hy := hθ0 y
    rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  calc (∑ x, θ x * d x ^ 2) * ∑ x, (θ x)⁻¹ * d x ^ 2
      = ∑ y, d y * ∑ x, θ x * d x * S x y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [h58 y]
        ring
    _ = ∑ x, θ x * d x * ∑ y, d y * S y x := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hsymm y x]; ring
    _ = ∑ x, d x ^ 2 := by
        simp_rw [sum_dim_mul_S hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1]
        simp [hθ1, hd1]

/-- Corollary 8.15.5 (formula (8.61)): for invertible `S`,
`∑ x, (θ x)⁻¹ * d x * S x y = d y * θ y * τ⁻`. -/
theorem sum_inv_theta_dim_S (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) (z : I) :
    ∑ x, (θ x)⁻¹ * d x * S x z = d z * θ z * ∑ x, (θ x)⁻¹ * d x ^ 2 := by
  have hτ := gaussSum_mul_gaussSum hdet hdual hfrob hcomm hS hsymm hone hd hddual hd1 hθ hθ1 hθ0
  have hdim := sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  have hτ0 : ∑ x, θ x * d x ^ 2 ≠ 0 := fun h => hdim (by rw [← hτ, h, zero_mul])
  have h58 : ∀ y, ∑ x, θ x * d x * S x y = (θ y)⁻¹ * d y * ∑ z, θ z * d z ^ 2 := by
    intro y
    have h := theta_mul_sum_theta_dim_S hfrob hS hsymm hone hddual hd1 hθ y
    have hy := hθ0 y
    rw [mul_assoc, ← h, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  have key : (∑ x, θ x * d x ^ 2) * ∑ x, (θ x)⁻¹ * d x * S x z
      = (∑ x, θ x * d x ^ 2) * (d z * θ z * ∑ x, (θ x)⁻¹ * d x ^ 2) := by
    calc (∑ x, θ x * d x ^ 2) * ∑ x, (θ x)⁻¹ * d x * S x z
        = (∑ x, θ x * d x ^ 2) * ∑ y, (θ (dual y))⁻¹ * d (dual y) * S (dual y) z := by
          congr 1
          exact (Equiv.sum_comp hdual.toPerm fun x => (θ x)⁻¹ * d x * S x z).symm
      _ = ∑ y, (∑ x, θ x * d x * S x y) * S y (dual z) := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          have h1 : S (dual y) z = S y (dual z) := by
            have := hSdual y (dual z)
            rwa [hdual z] at this
          rw [h58 y, hθdual, hddual, h1]
          ring
      _ = ∑ x, θ x * d x * (S * S) x (dual z) := by
          simp_rw [sum_mul, Matrix.mul_apply, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [mul_assoc]
      _ = (∑ x, θ x * d x ^ 2) * (d z * θ z * ∑ x, (θ x)⁻¹ * d x ^ 2) := by
          simp_rw [S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1,
            hdual z]
          rw [mul_left_comm, hτ]
          simp [mul_comm]
  exact mul_left_cancel₀ hτ0 key

/-- The entries of `S * T * S` for invertible `S`, where `T` is the diagonal matrix of the
inverse twists: `(S * T * S) x y = τ⁻ * (θ x * θ y * S x y)`. -/
theorem S_mul_T_mul_S_apply (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    (hθ : ∀ x y, θ x * θ y * S x y = ∑ z, (N x y z : k) * (θ z * d z))
    (hθdual : ∀ x, θ (dual x) = θ x) (hθ1 : θ one = 1) (hθ0 : ∀ x, θ x ≠ 0) (x y : I) :
    (S * Matrix.diagonal (fun v => (θ v)⁻¹) * S) x y
      = (∑ v, (θ v)⁻¹ * d v ^ 2) * (θ x * θ y * S x y) := by
  calc (S * Matrix.diagonal (fun v => (θ v)⁻¹) * S) x y
      = ∑ v, ∑ w, (N x y w : k) * ((θ v)⁻¹ * d v * S v w) := by
        rw [Matrix.mul_apply]
        refine sum_congr rfl fun v _ => ?_
        have h1 : (S * Matrix.diagonal fun v => (θ v)⁻¹) x v * S v y
            = (θ v)⁻¹ * (S v x * S v y) := by
          rw [Matrix.mul_diagonal, hsymm x v]
          ring
        rw [h1, hS v x y, mul_sum, mul_sum]
        exact sum_congr rfl fun w _ => by ring
    _ = ∑ w, (N x y w : k) * ∑ v, (θ v)⁻¹ * d v * S v w := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ => by rw [mul_sum]
    _ = (∑ v, (θ v)⁻¹ * d v ^ 2) * (θ x * θ y * S x y) := by
        simp_rw [sum_inv_theta_dim_S hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
          hθ hθdual hθ1 hθ0]
        rw [hθ x y, mul_sum]
        exact sum_congr rfl fun w _ => by ring

/-- The first identity of Theorem 8.16.1: `(S * T) ^ 3 = τ⁻ • (S * S)` for invertible `S`,
where `T` is the diagonal matrix of the inverse twists. -/
theorem S_mul_T_pow_three (hdet : IsUnit S.det)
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
    (S * Matrix.diagonal (fun v => (θ v)⁻¹)) ^ 3 = (∑ v, (θ v)⁻¹ * d v ^ 2) • (S * S) := by
  have hSTS : S * Matrix.diagonal (fun v => (θ v)⁻¹) * S
      = (∑ v, (θ v)⁻¹ * d v ^ 2) • (Matrix.diagonal θ * S * Matrix.diagonal θ) := by
    ext x y
    rw [S_mul_T_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1 hθ hθdual
      hθ1 hθ0, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    ring
  have hcommT : S * S * Matrix.diagonal (fun v => (θ v)⁻¹)
      = Matrix.diagonal (fun v => (θ v)⁻¹) * (S * S) := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
      S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1]
    split_ifs with hxy
    · rw [hxy, hθdual, mul_comm]
    · rw [mul_zero, zero_mul]
  have hTT : Matrix.diagonal θ * Matrix.diagonal (fun v => (θ v)⁻¹) = (1 : Matrix I I k) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext v
    exact mul_inv_cancel₀ (hθ0 v)
  calc (S * Matrix.diagonal (fun v => (θ v)⁻¹)) ^ 3
      = S * Matrix.diagonal (fun v => (θ v)⁻¹) * S * Matrix.diagonal (fun v => (θ v)⁻¹)
          * S * Matrix.diagonal (fun v => (θ v)⁻¹) := by
        rw [pow_succ, pow_two]
        simp only [Matrix.mul_assoc]
    _ = (∑ v, (θ v)⁻¹ * d v ^ 2) • (Matrix.diagonal θ
          * (S * S * Matrix.diagonal (fun v => (θ v)⁻¹))) := by
        rw [hSTS]
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.diagonal θ) (Matrix.diagonal fun v => (θ v)⁻¹), hTT,
          Matrix.one_mul]
    _ = (∑ v, (θ v)⁻¹ * d v ^ 2) • (S * S) := by
        rw [hcommT, ← Matrix.mul_assoc, hTT, Matrix.one_mul]

/-- The second identity of Theorem 8.16.1: the fourth power of an invertible `S`-matrix is the
square of the global dimension times the identity matrix. -/
theorem S_pow_four (hdet : IsUnit S.det)
    (hdual : Function.Involutive dual)
    (hN1 : ∀ y, N y (dual y) one = 1)
    (hfrob : ∀ x y z, N x y z = N z (dual y) x)
    (hcomm : ∀ x y z, N x y z = N y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (N y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1) :
    S ^ 4 = (∑ x, d x ^ 2) ^ 2 • (1 : Matrix I I k) := by
  have h4 : S ^ 4 = S * S * (S * S) := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
  rw [h4]
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [S_mul_S_apply hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, mul_one, sum_eq_single (dual x)]
    · rw [if_pos rfl, if_pos (hdual x).symm, sq]
    · intro u _ hu
      rw [if_neg hu, mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  · rw [if_neg hxy, mul_zero]
    refine sum_eq_zero fun u _ => ?_
    by_cases h1 : x = dual u
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      exact hxy (by rw [h1, h2, hdual y])
    · rw [if_neg h1, zero_mul]

end ModularData
