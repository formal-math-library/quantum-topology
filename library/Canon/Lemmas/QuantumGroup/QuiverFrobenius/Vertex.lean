/-
R-matrices of pairs of vertices and their exchange identities.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equations
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RMatrix

/-!
# Inverses and flips of the R-matrices, and exchanged pairs of invertible matrices

* `QuantumGroup.QuiverFrobenius.rMat_mul_inv`, `vertexRMatrix_mul_inv`: the inverse at `q⁻¹`.
* `QuantumGroup.QuiverFrobenius.legOne`, `legTwo`: a matrix on one of two legs.
* `QuantumGroup.QuiverFrobenius.Exch`: `R S₂ T₁ = T₁ S₂ R`, with its consequences for inverses.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ)

theorem glRMatrix_mul_inv (N : ℕ) : glRMatrix q N * glRMatrix q⁻¹ N = 1 := by
  ext x y
  rw [Matrix.mul_apply]
  have h := sum_glRMatrix_mul q x fun z => glRMatrix q⁻¹ N z y
  simp only [smul_eq_mul] at h
  rw [h, glRMatrix_apply_eq, glRMatrix_apply_eq, Matrix.one_apply]
  obtain ⟨i, j⟩ := x
  obtain ⟨a, b⟩ := y
  have h1 : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  simp only [glRDiag, glROff, Prod.swap, Prod.mk.injEq, inv_inv]
  rcases lt_trichotomy i j with h' | h' | h' <;> grind

namespace QuiverFrobenius

variable {B : Type*} [Ring B] [Algebra k B]

theorem rMat_mul_inv (N : ℕ) : (rMat q N * rMat q⁻¹ N : Matrix _ _ B) = 1 := by
  rw [rMat, rMat, ← Matrix.map_mul, glRMatrix_mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem rMat_inv_mul (N : ℕ) : (rMat q⁻¹ N * rMat q N : Matrix _ _ B) = 1 := by
  simpa using rMat_mul_inv q⁻¹ N

theorem rMat21_mul_inv (N : ℕ) : (rMat21 q N * rMat21 q⁻¹ N : Matrix _ _ B) = 1 := by
  rw [rMat21, rMat21, ← Equiv.coe_prodComm, submatrix_mul_equiv, rMat_mul_inv, submatrix_one_equiv]

theorem rMat21_inv_mul (N : ℕ) : (rMat21 q⁻¹ N * rMat21 q N : Matrix _ _ B) = 1 := by
  simpa using rMat21_mul_inv q⁻¹ N

variable {V : Type*} [DecidableEq V] (d : V → ℕ)

theorem vertexRMatrix_self (v : V) : (vertexRMatrix q d v v : Matrix _ _ B) = rMat q (d v) := by
  ext x y
  simp [vertexRMatrix]

theorem vertexRMatrix_ne {v w : V} (h : v ≠ w) :
    (vertexRMatrix q d v w : Matrix _ _ B) = 1 := dif_neg h

theorem vertexRMatrix_mul_inv (v w : V) :
    (vertexRMatrix q d v w * vertexRMatrix q⁻¹ d v w : Matrix _ _ B) = 1 := by
  by_cases h : v = w
  · subst h
    simp only [vertexRMatrix_self, rMat_mul_inv]
  · simp only [vertexRMatrix_ne _ _ h, mul_one]

theorem vertexRMatrix_inv_mul (v w : V) :
    (vertexRMatrix q⁻¹ d v w * vertexRMatrix q d v w : Matrix _ _ B) = 1 := by
  simpa using vertexRMatrix_mul_inv q⁻¹ d v w

/-- A matrix on the first of two legs. -/
abbrev legOne {a b : ℕ} (A : Matrix (Fin a) (Fin b) B) (n : ℕ) :
    Matrix (Fin a × Fin n) (Fin b × Fin n) B := A ⊗ₖ (1 : Matrix (Fin n) (Fin n) B)

/-- A matrix on the second of two legs. -/
abbrev legTwo (n : ℕ) {a b : ℕ} (A : Matrix (Fin a) (Fin b) B) :
    Matrix (Fin n × Fin a) (Fin n × Fin b) B := (1 : Matrix (Fin n) (Fin n) B) ⊗ₖ A

theorem legTwo_mul_legOne_apply {a a' b b' : ℕ} (A : Matrix (Fin a) (Fin a') B)
    (C : Matrix (Fin b) (Fin b') B) (x : Fin a × Fin b) (y : Fin a' × Fin b') :
    (legTwo a C * legOne A b') x y = C x.2 y.2 * A x.1 y.1 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply]

theorem legOne_mul_legTwo_apply {a a' b b' : ℕ} (A : Matrix (Fin a) (Fin a') B)
    (C : Matrix (Fin b) (Fin b') B) (x : Fin a × Fin b) (y : Fin a' × Fin b') :
    (legOne A b * legTwo a' C) x y = A x.1 y.1 * C x.2 y.2 := by
  simp [kronecker_one_mul_one_kronecker]

omit [Algebra k B] in
theorem leg_comm {a a' b b' : ℕ} (A : Matrix (Fin a) (Fin a') B)
    (C : Matrix (Fin b) (Fin b') B) (h : ∀ i j x y, Commute (A i j) (C x y)) :
    legTwo a C * legOne A b' = legOne A b * legTwo a' C :=
  (kronecker_one_comm A C h).symm

/-- `R S₂ T₁ = T₁ S₂ R` for invertible matrices `T`, `S` on two legs. -/
structure Exch {n m : ℕ} (R R' : Matrix (Fin n × Fin m) (Fin n × Fin m) B)
    (T T' : Matrix (Fin n) (Fin n) B) (S S' : Matrix (Fin m) (Fin m) B) : Prop where
  exch : R * legTwo n S * legOne T m = legOne T m * legTwo n S * R
  r_mul : R * R' = 1
  r'_mul : R' * R = 1
  t_mul : T * T' = 1
  t'_mul : T' * T = 1
  s_mul : S * S' = 1
  s'_mul : S' * S = 1

section Monoid

variable {M : Type*} [Monoid M] {r r' a a' b b' : M}

theorem exch_inv_left (h : r * b * a = a * b * r) (ha : a * a' = 1) (ha' : a' * a = 1) :
    a' * r * b = b * r * a' :=
  calc a' * r * b = a' * (r * b * a) * a' := by simp only [mul_assoc, ha, mul_one]
    _ = b * r * a' := by rw [h, ← mul_assoc a', ← mul_assoc a', ha', one_mul]

theorem exch_conj (h : r * b * a = a * b * r) (hr : r * r' = 1) (hr' : r' * r = 1) :
    r' * a * b = b * a * r' :=
  calc r' * a * b = r' * (a * b * r) * r' := by simp only [mul_assoc, hr, mul_one]
    _ = b * a * r' := by rw [← h, ← mul_assoc r', ← mul_assoc r', hr', one_mul]

theorem exch_inv (h : r * b * a = a * b * r) (ha : a * a' = 1) (ha' : a' * a = 1)
    (hb : b * b' = 1) (hb' : b' * b = 1) : r * a' * b' = b' * a' * r :=
  calc r * a' * b' = b' * (b * r * a') * b' := by
        rw [← mul_assoc b', ← mul_assoc b', hb', one_mul]
    _ = b' * a' * r := by
        rw [← exch_inv_left h ha ha']
        simp only [mul_assoc, hb, mul_one]

theorem exch_conj_left (h : r * b * a = a * b * r) (hr : r * r' = 1) (hr' : r' * r = 1)
    (hb : b * b' = 1) (hb' : b' * b = 1) : a * r' * b' = b' * r' * a :=
  calc a * r' * b' = b' * (b * a * r') * b' := by
        rw [← mul_assoc b', ← mul_assoc b', hb', one_mul]
    _ = b' * r' * a := by
        rw [← exch_conj h hr hr']
        simp only [mul_assoc, hb, mul_one]

end Monoid

namespace Exch

omit [Algebra k B]

variable {n m : ℕ} {R R' : Matrix (Fin n × Fin m) (Fin n × Fin m) B}
  {T T' : Matrix (Fin n) (Fin n) B} {S S' : Matrix (Fin m) (Fin m) B} (h : Exch R R' T T' S S')
include h

theorem legOne_mul_inv : legOne T m * legOne T' m = 1 := by
  rw [kronecker_one_mul, h.t_mul, one_kronecker_one]

theorem legOne_inv_mul : legOne T' m * legOne T m = 1 := by
  rw [kronecker_one_mul, h.t'_mul, one_kronecker_one]

theorem legTwo_mul_inv : legTwo n S * legTwo n S' = 1 := by
  rw [one_kronecker_mul, h.s_mul, one_kronecker_one]

theorem legTwo_inv_mul : legTwo n S' * legTwo n S = 1 := by
  rw [one_kronecker_mul, h.s'_mul, one_kronecker_one]

/-- `T'₁ R S₂ = S₂ R T'₁`. -/
theorem inv_left : legOne T' m * R * legTwo n S = legTwo n S * R * legOne T' m :=
  exch_inv_left h.exch h.legOne_mul_inv h.legOne_inv_mul

/-- `R T'₁ S'₂ = S'₂ T'₁ R`. -/
theorem inv : R * legOne T' m * legTwo n S' = legTwo n S' * legOne T' m * R :=
  exch_inv h.exch h.legOne_mul_inv h.legOne_inv_mul h.legTwo_mul_inv h.legTwo_inv_mul

/-- `T₁ R' S'₂ = S'₂ R' T₁`. -/
theorem conj_left : legOne T m * R' * legTwo n S' = legTwo n S' * R' * legOne T m :=
  exch_conj_left h.exch h.r_mul h.r'_mul h.legTwo_mul_inv h.legTwo_inv_mul

/-- `T'₁ S'₂ R' = R' S'₂ T'₁`. -/
theorem conj_inv : legOne T' m * legTwo n S' * R' = R' * legTwo n S' * legOne T' m := by
  have := exch_inv h.exch h.legOne_mul_inv h.legOne_inv_mul h.legTwo_mul_inv h.legTwo_inv_mul
  calc legOne T' m * legTwo n S' * R'
      = R' * (R * legOne T' m * legTwo n S') * R' := by
        rw [← mul_assoc R', ← mul_assoc R', h.r'_mul, one_mul]
    _ = R' * legTwo n S' * legOne T' m := by
        rw [this]
        simp only [mul_assoc, h.r_mul, mul_one]

end Exch

end QuiverFrobenius

end QuantumGroup
