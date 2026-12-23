import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Monomials whose exponents are linear or quadratic in exponent vectors

The summands of a generating function in quiver form carry a factor
`(-1) ^ S(d) * a ^ A(d) * q ^ E(d)` with `S`, `A` linear in `d` and `E` a linear form plus the
quadratic form of a symmetric integer matrix. This file sets up these forms and their closure
properties, among them the substitution of linear maps between exponent vectors.
-/

open Finset Matrix

namespace QuiverSeries

variable {ι κ : Type*} [Fintype ι]

/-- An exponent vector as a vector of integers. -/
def intVec (d : ι → ℕ) : ι → ℤ := fun i => d i

/-- An integral linear form in an exponent vector. -/
def IsLinForm (L : (ι → ℕ) → ℤ) : Prop := ∃ x : ι → ℤ, ∀ d, L d = x ⬝ᵥ intVec d

/-- The zero form is linear. -/
theorem IsLinForm.zero : IsLinForm (fun _ : ι → ℕ => 0) := ⟨0, fun d => by simp⟩

/-- A coordinate is a linear form. -/
theorem IsLinForm.coord (i : ι) : IsLinForm fun d => (d i : ℤ) := by
  classical exact ⟨Pi.single i 1, fun d => by rw [single_dotProduct, one_mul]; rfl⟩

/-- Linear forms add up. -/
theorem IsLinForm.add {L L' : (ι → ℕ) → ℤ} (h : IsLinForm L) (h' : IsLinForm L') :
    IsLinForm fun d => L d + L' d := by
  obtain ⟨x, hx⟩ := h; obtain ⟨y, hy⟩ := h'
  exact ⟨x + y, fun d => by simp only [hx, hy, add_dotProduct]⟩

/-- Integer multiples of linear forms are linear. -/
theorem IsLinForm.const_mul {L : (ι → ℕ) → ℤ} (h : IsLinForm L) (n : ℤ) :
    IsLinForm fun d => n * L d := by
  obtain ⟨x, hx⟩ := h
  exact ⟨n • x, fun d => by simp only [hx, smul_dotProduct, smul_eq_mul]⟩

/-- Negatives of linear forms are linear. -/
theorem IsLinForm.neg {L : (ι → ℕ) → ℤ} (h : IsLinForm L) : IsLinForm fun d => -L d := by
  simpa using h.const_mul (-1)

/-- Linear forms subtract. -/
theorem IsLinForm.sub {L L' : (ι → ℕ) → ℤ} (h : IsLinForm L) (h' : IsLinForm L') :
    IsLinForm fun d => L d - L' d := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- Finite sums of linear forms are linear. -/
theorem IsLinForm.sum {α : Type*} (t : Finset α) {L : α → (ι → ℕ) → ℤ}
    (h : ∀ x ∈ t, IsLinForm (L x)) : IsLinForm fun d => ∑ x ∈ t, L x d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsLinForm.zero
  | insert x t hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (mem_insert_self x t)).add (ih fun y hy => h y (mem_insert_of_mem hy))

/-- A linear form composed with a linear map of exponent vectors is linear. -/
theorem IsLinForm.comp [Fintype κ] {L : (κ → ℕ) → ℤ} (h : IsLinForm L) {f : (ι → ℕ) → κ → ℕ}
    (hf : ∀ s, IsLinForm fun d => (f d s : ℤ)) : IsLinForm fun d => L (f d) := by
  obtain ⟨x, hx⟩ := h
  simp only [hx, dotProduct, intVec]
  exact IsLinForm.sum _ fun s _ => (hf s).const_mul (x s)

/-- An exponent of the variable of a quiver series: sums of linear forms, squares of linear forms
and doubled products of two linear forms. -/
inductive IsQuadExp : ((ι → ℕ) → ℤ) → Prop
  | lin {L} : IsLinForm L → IsQuadExp L
  | sq {L} : IsLinForm L → IsQuadExp fun d => L d * L d
  | twoMul {L L'} : IsLinForm L → IsLinForm L' → IsQuadExp fun d => 2 * (L d * L' d)
  | add {E E'} : IsQuadExp E → IsQuadExp E' → IsQuadExp fun d => E d + E' d

/-- Negatives of quadratic exponents are quadratic exponents. -/
theorem IsQuadExp.neg {E : (ι → ℕ) → ℤ} (h : IsQuadExp E) : IsQuadExp fun d => -E d := by
  induction h with
  | lin h => exact .lin h.neg
  | @sq L h =>
    have := (IsQuadExp.twoMul h.neg h).add (IsQuadExp.sq h)
    convert this using 2 with d
    ring
  | @twoMul L L' h h' =>
    convert IsQuadExp.twoMul h.neg h' using 2 with d
    ring
  | @add E E' _ _ ih ih' =>
    convert ih.add ih' using 2 with d
    ring

/-- Differences of quadratic exponents are quadratic exponents. -/
theorem IsQuadExp.sub {E E' : (ι → ℕ) → ℤ} (h : IsQuadExp E) (h' : IsQuadExp E') :
    IsQuadExp fun d => E d - E' d := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- Quadratic exponents survive linear substitutions. -/
theorem IsQuadExp.comp [Fintype κ] {E : (κ → ℕ) → ℤ} (h : IsQuadExp E) {f : (ι → ℕ) → κ → ℕ}
    (hf : ∀ s, IsLinForm fun d => (f d s : ℤ)) : IsQuadExp fun d => E (f d) := by
  induction h with
  | lin h => exact .lin (h.comp hf)
  | sq h => exact .sq (h.comp hf)
  | twoMul h h' => exact .twoMul (h.comp hf) (h'.comp hf)
  | add _ _ ih ih' => exact ih.add ih'

/-- Finite sums of quadratic exponents are quadratic exponents. -/
theorem IsQuadExp.sum {α : Type*} (t : Finset α) {E : α → (ι → ℕ) → ℤ}
    (h : ∀ x ∈ t, IsQuadExp (E x)) : IsQuadExp fun d => ∑ x ∈ t, E x d := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsQuadExp.lin (IsLinForm.zero (ι := ι))
  | insert x t hx ih =>
    simp only [Finset.sum_insert hx]
    exact (h x (mem_insert_self x t)).add (ih fun y hy => h y (mem_insert_of_mem hy))

/-- The quadratic form of a product of two vectors is the product of the two linear forms. -/
theorem dotProduct_vecMulVec_mulVec (x y v : ι → ℤ) :
    v ⬝ᵥ Matrix.vecMulVec x y *ᵥ v = (x ⬝ᵥ v) * (y ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    ring)

/-- A quadratic exponent is the form of a symmetric integer matrix plus a linear form. -/
theorem IsQuadExp.exists_matrix {E : (ι → ℕ) → ℤ} (h : IsQuadExp E) :
    ∃ (C : Matrix ι ι ℤ) (x : ι → ℤ), C.IsSymm ∧
      ∀ d, E d = intVec d ⬝ᵥ C *ᵥ intVec d + x ⬝ᵥ intVec d := by
  induction h with
  | lin h =>
    obtain ⟨x, hx⟩ := h
    exact ⟨0, x, Matrix.isSymm_zero, fun d => by simp [hx]⟩
  | sq h =>
    obtain ⟨x, hx⟩ := h
    refine ⟨Matrix.vecMulVec x x, 0, transpose_vecMulVec x x, fun d => ?_⟩
    simp [hx, dotProduct_vecMulVec_mulVec]
  | twoMul h h' =>
    obtain ⟨x, hx⟩ := h; obtain ⟨y, hy⟩ := h'
    refine ⟨Matrix.vecMulVec x y + Matrix.vecMulVec y x, 0, ?_, fun d => ?_⟩
    · rw [Matrix.IsSymm, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]
    · simp only [hx, hy, Matrix.add_mulVec, dotProduct_vecMulVec_mulVec, dotProduct_add,
        zero_dotProduct, add_zero]
      ring
  | add _ _ ih ih' =>
    obtain ⟨C, x, hC, hx⟩ := ih; obtain ⟨C', y, hC', hy⟩ := ih'
    exact ⟨C + C', x + y, hC.add hC', fun d => by
      simp only [hx, hy, Matrix.add_mulVec, dotProduct_add, add_dotProduct]; ring⟩

variable {K : Type*} [Field K]

/-- A monomial `(-1) ^ S * a ^ A * q ^ E` with `S` and `A` linear and `E` quadratic. -/
def IsQuadMonomial (q a : K) (μ : (ι → ℕ) → K) : Prop :=
  ∃ S A E : (ι → ℕ) → ℤ, IsLinForm S ∧ IsLinForm A ∧ IsQuadExp E ∧
    ∀ d, μ d = (-1) ^ S d * a ^ A d * q ^ E d

variable {q a : K}

/-- The monomial with prescribed exponents. -/
theorem IsQuadMonomial.mk {μ : (ι → ℕ) → K} {S A E : (ι → ℕ) → ℤ} (hS : IsLinForm S)
    (hA : IsLinForm A) (hE : IsQuadExp E)
    (h : ∀ d, μ d = (-1) ^ S d * a ^ A d * q ^ E d) : IsQuadMonomial q a μ :=
  ⟨S, A, E, hS, hA, hE, h⟩

/-- The constant one is a monomial. -/
theorem IsQuadMonomial.one : IsQuadMonomial q a (fun _ : ι → ℕ => (1 : K)) :=
  .mk .zero .zero (.lin .zero) fun d => by simp

/-- Products of monomials are monomials. -/
theorem IsQuadMonomial.mul (hq : q ≠ 0) (ha : a ≠ 0) {μ ν : (ι → ℕ) → K}
    (h : IsQuadMonomial q a μ) (h' : IsQuadMonomial q a ν) :
    IsQuadMonomial q a fun d => μ d * ν d := by
  obtain ⟨S, A, E, hS, hA, hE, h⟩ := h; obtain ⟨S', A', E', hS', hA', hE', h'⟩ := h'
  refine .mk (hS.add hS') (hA.add hA') (hE.add hE') fun d => ?_
  simp only [h, h']
  rw [zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_add₀ ha, zpow_add₀ hq]
  ring

/-- Monomials survive linear substitutions. -/
theorem IsQuadMonomial.comp [Fintype κ] {μ : (κ → ℕ) → K} (h : IsQuadMonomial q a μ)
    {f : (ι → ℕ) → κ → ℕ} (hf : ∀ s, IsLinForm fun d => (f d s : ℤ)) :
    IsQuadMonomial q a fun d => μ (f d) := by
  obtain ⟨S, A, E, hS, hA, hE, h⟩ := h
  exact .mk (hS.comp hf) (hA.comp hf) (hE.comp hf) fun d => h (f d)

end QuiverSeries
