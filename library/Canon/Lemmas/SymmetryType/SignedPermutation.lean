import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic

/-!
# Signed permutation matrices, and matrices supported on blocks of coordinates

A signed permutation matrix sends the `j`-th coordinate vector to a multiple of the `σ j`-th one.
Two matrices, one equal to the identity on the coordinates below `r` and the other on the
coordinates from `r` on, commute.

## Main definitions

* `Matrix.signedPerm σ s`: the matrix with the entry `s j` in row `σ j` of column `j`.
* `Matrix.SupportedFrom r A`, `Matrix.SupportedBelow r A`: the matrix agrees with the identity
  outside the coordinates from `r` on, respectively below `r`.
-/

namespace Matrix

variable {N : ℕ}

/-- The matrix whose column `j` is `s j` times the coordinate vector of index `σ j`. -/
def signedPerm (σ : Equiv.Perm (Fin N)) (s : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if i = σ j then s j else 0

theorem signedPerm_apply (σ : Equiv.Perm (Fin N)) (s : Fin N → ℝ) (i j : Fin N) :
    signedPerm σ s i j = if i = σ j then s j else 0 :=
  rfl

/-- The product of two signed permutation matrices. -/
theorem signedPerm_mul (σ τ : Equiv.Perm (Fin N)) (s t : Fin N → ℝ) :
    signedPerm σ s * signedPerm τ t = signedPerm (σ * τ) fun j => s (τ j) * t j := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (τ j)]
  · simp only [signedPerm_apply, Equiv.Perm.mul_apply]
    split_ifs <;> simp_all
  · intro k _ hk
    simp [signedPerm_apply, hk]
  · simp

/-- The transpose of a signed permutation matrix. -/
theorem transpose_signedPerm (σ : Equiv.Perm (Fin N)) (s : Fin N → ℝ) :
    (signedPerm σ s)ᵀ = signedPerm σ⁻¹ fun j => s (σ⁻¹ j) := by
  ext i j
  simp only [transpose_apply, signedPerm_apply]
  by_cases h : j = σ i
  · subst h; simp
  · have : ¬ i = σ⁻¹ j := fun e => h (by simp [e])
    rw [if_neg h, if_neg this]

/-- A diagonal matrix is a signed permutation matrix of the identity permutation. -/
theorem signedPerm_one (s : Fin N → ℝ) : signedPerm 1 s = diagonal s := by
  ext i j
  by_cases h : i = j
  · subst h; simp [signedPerm_apply]
  · simp [signedPerm_apply, h]

/-- The matrix agrees with the identity in the rows and the columns below `r`. -/
def SupportedFrom (r : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, ((i : ℕ) < r ∨ (j : ℕ) < r) → A i j = if i = j then 1 else 0

/-- The matrix agrees with the identity in the rows and the columns from `r` on. -/
def SupportedBelow (r : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, (r ≤ (i : ℕ) ∨ r ≤ (j : ℕ)) → A i j = if i = j then 1 else 0

/-- A matrix supported below `r` and one supported from `r` on commute. -/
theorem SupportedBelow.commute {r : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (hA : SupportedBelow r A)
    (hB : SupportedFrom r B) : A * B = B * A := by
  have h : ∀ i j : Fin N, (r ≤ (i : ℕ) ∨ r ≤ (j : ℕ)) → (A - 1) i j = 0 := fun i j hij => by
    rw [sub_apply, hA i j hij, one_apply, sub_self]
  have h' : ∀ i j : Fin N, ((i : ℕ) < r ∨ (j : ℕ) < r) → (B - 1) i j = 0 := fun i j hij => by
    rw [sub_apply, hB i j hij, one_apply, sub_self]
  have h1 : (A - 1) * (B - 1) = 0 := by
    ext i j
    rw [mul_apply, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : r ≤ (k : ℕ)
    · simp only [h i k (Or.inr hk), zero_mul]
    · simp only [h' k j (Or.inl (not_le.1 hk)), mul_zero]
  have h2 : (B - 1) * (A - 1) = 0 := by
    ext i j
    rw [mul_apply, zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : r ≤ (k : ℕ)
    · simp only [h k j (Or.inl hk), mul_zero]
    · simp only [h' i k (Or.inr (not_le.1 hk)), zero_mul]
  simp only [mul_sub, sub_mul, mul_one, one_mul] at h1 h2
  have : A * B - B * A = 0 := by
    calc A * B - B * A = (A * B - B - (A - 1)) - (B * A - A - (B - 1)) := by abel
      _ = 0 := by rw [h1, h2, sub_zero]
  exact sub_eq_zero.1 this

/-- The identity matrix is supported below every bound. -/
theorem supportedBelow_one (r : ℕ) : SupportedBelow r (1 : Matrix (Fin N) (Fin N) ℝ) :=
  fun _ _ _ => one_apply

/-- The matrices supported below `r` are closed under products. -/
theorem SupportedBelow.mul {r : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (hA : SupportedBelow r A)
    (hB : SupportedBelow r B) : SupportedBelow r (A * B) := by
  intro i j hij
  rw [mul_apply]
  rcases hij with hi | hj
  · simp only [hA i _ (Or.inl hi), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    exact hB i j (Or.inl hi)
  · simp only [hB _ j (Or.inr hj), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    exact hA i j (Or.inr hj)

/-- The matrices supported below `r` are closed under transposition. -/
theorem SupportedBelow.transpose {r : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : SupportedBelow r A) :
    SupportedBelow r Aᵀ := fun i j hij => by
  simp only [transpose_apply, hA j i hij.symm, eq_comm]

end Matrix
