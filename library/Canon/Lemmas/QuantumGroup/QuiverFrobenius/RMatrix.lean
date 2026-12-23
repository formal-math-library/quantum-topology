/-
The Yang–Baxter equation of the R-matrix of gl_N and its two block forms.
-/
import Canon.QuantumGroup.GlRMatrix
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# The R-matrix of `gl_N` as a matrix of matrices

`glBlock q N true` is `R` and `glBlock q N false` is `R₂₁⁻¹`, read as matrices in the second
factor with values in the matrices of the first. Both satisfy `R S₂ S₁ = S₁ S₂ R`, and at `q⁻¹`
also `R S₁ S₂ = S₂ S₁ R`.

* `QuantumGroup.glRMatrix_yangBaxter`: the Yang–Baxter equation.
* `QuantumGroup.glBlock`: the two block forms, with their inverses.
-/

open Matrix
open scoped Kronecker

namespace QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ) {N : ℕ}

/-- The diagonal entry of `R` at `(i, j)`. -/
def glRDiag (i j : Fin N) : k := if i = j then (q : k) else 1

/-- The entry of `R` off the diagonal at `(i, j)`. -/
def glROff (i j : Fin N) : k := if j < i then (q : k) - ↑q⁻¹ else 0

theorem glRMatrix_apply_eq (x y : Fin N × Fin N) :
    glRMatrix q N x y =
      (if y = x then glRDiag q x.1 x.2 else 0) +
        if y = Prod.swap x then glROff q x.1 x.2 else 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨a, b⟩ := y
  simp only [glRMatrix, glRDiag, glROff, Matrix.of_apply, Prod.swap, Prod.mk.injEq]
  grind

/-- A row of `R` has at most two entries. -/
theorem sum_glRMatrix_mul {B : Type*} [Ring B] [Algebra k B] (x : Fin N × Fin N)
    (f : Fin N × Fin N → B) :
    ∑ y, glRMatrix q N x y • f y =
      glRDiag q x.1 x.2 • f x + glROff q x.1 x.2 • f (Prod.swap x) := by
  simp [glRMatrix_apply_eq, add_smul, Finset.sum_add_distrib, ite_smul]

/-- `R` on the legs 1 and 2 of three. -/
def leg12 (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) k :=
  Matrix.of fun x y => if x.2.2 = y.2.2 then M (x.1, x.2.1) (y.1, y.2.1) else 0

/-- `R` on the legs 1 and 3 of three. -/
def leg13 (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) k :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then M (x.1, x.2.2) (y.1, y.2.2) else 0

/-- `R` on the legs 2 and 3 of three. -/
def leg23 (M : Matrix (Fin N × Fin N) (Fin N × Fin N) k) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) k :=
  Matrix.of fun x y => if x.1 = y.1 then M x.2 y.2 else 0

theorem leg12_mulVec (f : Fin N × Fin N × Fin N → k) (i j l : Fin N) :
    (leg12 (glRMatrix q N) *ᵥ f) (i, j, l) =
      glRDiag q i j * f (i, j, l) + glROff q i j * f (j, i, l) := by
  simp only [leg12, mulVec, dotProduct, of_apply, ite_mul, zero_mul, Fintype.sum_prod_type,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := sum_glRMatrix_mul q (i, j) fun y => f (y.1, y.2, l)
  simpa [Fintype.sum_prod_type, smul_eq_mul] using h

theorem leg13_mulVec (f : Fin N × Fin N × Fin N → k) (i j l : Fin N) :
    (leg13 (glRMatrix q N) *ᵥ f) (i, j, l) =
      glRDiag q i l * f (i, j, l) + glROff q i l * f (l, j, i) := by
  simp only [leg13, mulVec, dotProduct, of_apply, ite_mul, zero_mul, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := sum_glRMatrix_mul q (i, l) fun y => f (y.1, j, y.2)
  simpa [Fintype.sum_prod_type, smul_eq_mul] using h

theorem leg23_mulVec (f : Fin N × Fin N × Fin N → k) (i j l : Fin N) :
    (leg23 (glRMatrix q N) *ᵥ f) (i, j, l) =
      glRDiag q j l * f (i, j, l) + glROff q j l * f (i, l, j) := by
  simp only [leg23, mulVec, dotProduct, of_apply, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h := sum_glRMatrix_mul q (j, l) fun y => f (i, y)
  simpa [smul_eq_mul] using h

/-- **The Yang–Baxter equation** `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
theorem glRMatrix_yangBaxter :
    leg12 (glRMatrix q N) * leg13 (glRMatrix q N) * leg23 (glRMatrix q N) =
      leg23 (glRMatrix q N) * leg13 (glRMatrix q N) * leg12 (glRMatrix q N) := by
  refine Matrix.ext_of_mulVec_single fun s => funext ?_
  rintro ⟨i, j, l⟩
  generalize (Pi.single s 1 : Fin N × Fin N × Fin N → k) = f
  simp only [← mulVec_mulVec, leg12_mulVec, leg13_mulVec, leg23_mulVec]
  have h1 : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  have h2 : (↑q⁻¹ : k) * (q : k) = 1 := q.inv_mul
  rcases lt_trichotomy i j with h | h | h <;> rcases lt_trichotomy j l with h' | h' | h' <;>
    rcases lt_trichotomy i l with h'' | h'' | h'' <;>
    first
      | (exfalso; omega)
      | (simp [glRDiag, glROff, h, h', h'', h.ne, h'.ne, h''.ne, h.ne', h'.ne', h''.ne',
          not_lt.2 h.le, not_lt.2 h'.le, not_lt.2 h''.le] <;> grind)
      | (simp only [glRDiag, glROff]; grind)

/-- The two block forms of the R-matrix: `R` for `true` and `R₂₁⁻¹` for `false`, as matrices in the
second factor with values in the matrices of the first. -/
def glBlock (N : ℕ) : Bool → Matrix (Fin N) (Fin N) (Matrix (Fin N) (Fin N) k)
  | true => Matrix.of fun i j => Matrix.of fun a b => glRMatrix q N (a, i) (b, j)
  | false => Matrix.of fun i j => Matrix.of fun a b => glRMatrix q⁻¹ N (i, a) (j, b)

end QuantumGroup
