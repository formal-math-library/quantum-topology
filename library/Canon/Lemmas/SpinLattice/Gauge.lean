import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Products of anticommuting operators

Two products of anticommuting elements of a ring commute up to a sign, the product of the signs
of their factors. For families `b_j^α`, `c_j` with the anticommutation relations of the Majorana
operators this shows that the products `b_j^α c_j` and `b_j^α b_k^α c_j c_k` commute with the
products `b_l^x b_l^y b_l^z c_l`, and that the latter have square `1`.
-/

namespace SpinLattice

variable {R : Type*} [Ring R]

/-- If `x y = s y x` and `x z = t z x` for integers `s`, `t`, then `x (y z) = s t (y z) x`. -/
theorem mul_mul_eq_zsmul {x y z : R} {s t : ℤ} (hy : x * y = s • (y * x))
    (hz : x * z = t • (z * x)) : x * (y * z) = (s * t) • (y * z * x) := by
  rw [← mul_assoc, hy, smul_mul_assoc, mul_assoc, hz, mul_smul_comm, ← mul_assoc, smul_smul]

/-- If `x z = s z x` and `y z = t z y` for integers `s`, `t`, then `(x y) z = s t z (x y)`. -/
theorem mul_mul_eq_zsmul' {x y z : R} {s t : ℤ} (hx : x * z = s • (z * x))
    (hy : y * z = t • (z * y)) : x * y * z = (s * t) • (z * (x * y)) := by
  rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, mul_assoc, smul_smul,
    mul_comm t s]

/-- The product of two anticommuting elements of square `1` has square `-1`. -/
theorem mul_mul_mul_eq_neg_one {x y : R} (hx : x * x = 1) (hy : y * y = 1)
    (h : x * y = -(y * x)) : x * y * (x * y) = -1 := by
  have h' : y * x = -(x * y) := by rw [h, neg_neg]
  rw [mul_assoc, ← mul_assoc y, h', neg_mul, mul_neg, mul_assoc, hy, mul_one, hx]

/-- The product of four pairwise anticommuting elements of square `1` has square `1`. -/
theorem mul_four_mul_self {w x y z : R} (hw : w * w = 1) (hx : x * x = 1) (hy : y * y = 1)
    (hz : z * z = 1) (hwx : w * x = -(x * w)) (hwy : w * y = -(y * w))
    (hwz : w * z = -(z * w)) (hxy : x * y = -(y * x)) (hxz : x * z = -(z * x))
    (hyz : y * z = -(z * y)) : w * x * y * z * (w * x * y * z) = 1 := by
  have hc : y * z * (w * x) = w * x * (y * z) := by
    have h1 : z * (w * x) = w * x * z := by
      rw [← mul_assoc, ← neg_neg (z * w), ← hwz, neg_mul, mul_assoc, ← neg_neg (z * x), ← hxz,
        mul_neg, neg_neg, mul_assoc]
    have h2 : y * (w * x) = w * x * y := by
      rw [← mul_assoc, ← neg_neg (y * w), ← hwy, neg_mul, mul_assoc, ← neg_neg (y * x), ← hxy,
        mul_neg, neg_neg, mul_assoc]
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  calc w * x * y * z * (w * x * y * z) = w * x * (y * z * (w * x)) * (y * z) := by
        simp only [mul_assoc]
    _ = w * x * (w * x) * (y * z * (y * z)) := by rw [hc]; simp only [mul_assoc]
    _ = 1 := by
      rw [mul_mul_mul_eq_neg_one hw hx hwx, mul_mul_mul_eq_neg_one hy hz hyz, neg_mul_neg,
        one_mul]

variable {ι : Type*} {b : ι → Fin 3 → R} {c : ι → R}

/-- For families `b_j^α`, `c_j` in which two different elements anticommute, `b_j^α` and the
product `b_l^x b_l^y b_l^z c_l` commute if `j ≠ l` and anticommute if `j = l`. -/
theorem mul_gauge_eq_zsmul [DecidableEq ι]
    (hbb : ∀ j k α β, j ≠ k ∨ α ≠ β → b j α * b k β = -(b k β * b j α))
    (hbc : ∀ j k α, b j α * c k = -(c k * b j α)) (j l : ι) (α : Fin 3) :
    b j α * (b l 0 * b l 1 * b l 2 * c l) =
      (if j = l then -1 else 1 : ℤ) • (b l 0 * b l 1 * b l 2 * c l * b j α) := by
  have hb : ∀ β : Fin 3,
      b j α * b l β = (if j = l ∧ α = β then 1 else -1 : ℤ) • (b l β * b j α) := by
    intro β
    by_cases h : j = l ∧ α = β
    · rw [if_pos h, one_smul, h.1, h.2]
    · rw [if_neg h, neg_one_zsmul]
      exact hbb j l α β (by by_contra h'; exact h ⟨not_not.1 fun e => h' (Or.inl e),
        not_not.1 fun e => h' (Or.inr e)⟩)
  have hbc' : b j α * c l = (-1 : ℤ) • (c l * b j α) := by
    rw [neg_one_zsmul]
    exact hbc j l α
  rw [mul_mul_eq_zsmul (mul_mul_eq_zsmul (mul_mul_eq_zsmul (hb 0) (hb 1)) (hb 2)) hbc']
  congr 1
  by_cases e : j = l
  · fin_cases α <;> simp [e]
  · simp [e]

/-- For families `b_j^α`, `c_j` in which two different elements anticommute, `c_j` and the
product `b_l^x b_l^y b_l^z c_l` commute if `j ≠ l` and anticommute if `j = l`. -/
theorem mul_gauge_eq_zsmul' [DecidableEq ι] (hbc : ∀ j k α, b j α * c k = -(c k * b j α))
    (hcc : ∀ j k, j ≠ k → c j * c k = -(c k * c j)) (j l : ι) :
    c j * (b l 0 * b l 1 * b l 2 * c l) =
      (if j = l then -1 else 1 : ℤ) • (b l 0 * b l 1 * b l 2 * c l * c j) := by
  have hcb : ∀ β : Fin 3, c j * b l β = (-1 : ℤ) • (b l β * c j) := fun β => by
    rw [neg_one_zsmul, hbc l j β, neg_neg]
  have hc : c j * c l = (if j = l then 1 else -1 : ℤ) • (c l * c j) := by
    by_cases h : j = l
    · rw [if_pos h, one_smul, h]
    · rw [if_neg h, neg_one_zsmul]
      exact hcc j l h
  rw [mul_mul_eq_zsmul (mul_mul_eq_zsmul (mul_mul_eq_zsmul (hcb 0) (hcb 1)) (hcb 2)) hc]
  congr 1
  by_cases e : j = l <;> simp [e]

/-- For families `b_j^α`, `c_j` in which two different elements anticommute, the products
`b_j^α c_j` commute with the products `b_l^x b_l^y b_l^z c_l`. -/
theorem commute_mul_gauge
    (hbb : ∀ j k α β, j ≠ k ∨ α ≠ β → b j α * b k β = -(b k β * b j α))
    (hbc : ∀ j k α, b j α * c k = -(c k * b j α))
    (hcc : ∀ j k, j ≠ k → c j * c k = -(c k * c j)) (j l : ι) (α : Fin 3) :
    Commute (b j α * c j) (b l 0 * b l 1 * b l 2 * c l) := by
  classical
  have h := mul_mul_eq_zsmul' (mul_gauge_eq_zsmul hbb hbc j l α) (mul_gauge_eq_zsmul' hbc hcc j l)
  have hs : (if j = l then -1 else 1 : ℤ) * (if j = l then -1 else 1) = 1 := by
    by_cases e : j = l <;> simp [e]
  rw [hs, one_smul] at h
  exact h

/-- For families `b_j^α`, `c_j` in which two different elements anticommute, the products
`b_j^α b_k^α c_j c_k` commute with the products `b_l^x b_l^y b_l^z c_l`. -/
theorem commute_mul_mul_mul_gauge
    (hbb : ∀ j k α β, j ≠ k ∨ α ≠ β → b j α * b k β = -(b k β * b j α))
    (hbc : ∀ j k α, b j α * c k = -(c k * b j α))
    (hcc : ∀ j k, j ≠ k → c j * c k = -(c k * c j)) (j k l : ι) (α : Fin 3) :
    Commute (b j α * b k α * c j * c k) (b l 0 * b l 1 * b l 2 * c l) := by
  classical
  have h := mul_mul_eq_zsmul' (mul_mul_eq_zsmul' (mul_mul_eq_zsmul'
    (mul_gauge_eq_zsmul hbb hbc j l α) (mul_gauge_eq_zsmul hbb hbc k l α))
    (mul_gauge_eq_zsmul' hbc hcc j l)) (mul_gauge_eq_zsmul' hbc hcc k l)
  have hs : ((if j = l then -1 else 1 : ℤ) * (if k = l then -1 else 1)) *
      (if j = l then -1 else 1) * (if k = l then -1 else 1) = 1 := by
    by_cases e : j = l <;> by_cases e' : k = l <;> simp [e, e']
  rw [hs, one_smul] at h
  exact h

end SpinLattice
