/-
The trace of a product of matrices as a cyclic state sum, and the state sum of an itinerary.
-/
import Canon.Lemmas.QuantumTrace.Classical.Itinerary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Complex.BigOperators

/-!
# The trace of a product of matrices as a state sum

The classical limit of the quantum trace compares two numbers attached to a closed curve that
crosses the edges of an ideal triangulation `m` times: the state sum of the trace, a sum over
the families of `m` signs of products of entries, and the trace of a product of `m` matrices
of `SL₂`, one for every crossing.  This file holds the linear algebra between the two, for
square matrices of any size over a commutative ring, and applies it to the itinerary trace.

## Main results

* `Matrix.list_prod_ofFn_apply`: the entries of a product of `m` matrices as a sum over the
  paths of `m` steps with given ends.
* `Matrix.trace_list_prod_ofFn`: the trace of a product of `m ≥ 1` matrices is the sum over the
  families `ε` of `m` indices of the products `∏ j, M j (ε j) (ε (j + 1))`, the successor being
  taken cyclically.
* `Matrix.trace_list_prod_ofFn_diagonal_mul`, `Matrix.trace_list_prod_ofFn_diagonal_two`: the
  same for the factors `diagonal (d j) * C j`; for matrices of size two this is the form of the
  state sum of a curve, with the weights `z j` and `zinv j` of the two signs at the crossing
  `j`.
* `Teichmuller.coe_itineraryTrace_eq_sum`: the itinerary trace of a cut curve as a sum over
  the assignments of a state to each of its `m` crossings.
-/

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The entries of a product of `m` square matrices as a sum over the paths of `m` steps: the
paths are the families of `m + 1` indices with given ends. -/
theorem list_prod_ofFn_apply (m : ℕ) (M : Fin m → Matrix n n R) (a b : n) :
    (List.ofFn M).prod a b = ∑ x : Fin (m + 1) → n,
      if x 0 = a ∧ x (Fin.last m) = b then ∏ j : Fin m, M j (x j.castSucc) (x j.succ)
      else 0 := by
  induction m generalizing a with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, univ_eq_empty, prod_empty]
    rw [Matrix.one_apply, ← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [if_neg hab, Finset.sum_eq_zero]
      intro c _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hab rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp only [ih]
    rw [← (Fin.consEquiv fun _ : Fin (m + 2) => n).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, Fin.cons_one]
    have h1 : ∀ (x : n) (x₁ : Fin (m + 1) → n),
        (Fin.cons x x₁ : Fin (m + 2) → n) (Fin.last (m + 1)) = x₁ (Fin.last m) := by
      intro x x₁
      rw [← Fin.succ_last, Fin.cons_succ]
    have h2 : ∀ (x : n) (x₁ : Fin (m + 1) → n) (i : Fin m),
        (Fin.cons x x₁ : Fin (m + 2) → n) i.succ.castSucc = x₁ i.castSucc := by
      intro x x₁ i
      rw [← Fin.succ_castSucc, Fin.cons_succ]
    simp only [h1, h2, Fin.cons_succ]
    trans ∑ x₁ : Fin (m + 1) → n, if x₁ (Fin.last m) = b then
        M 0 a (x₁ 0) * ∏ j : Fin m, M j.succ (x₁ j.castSucc) (x₁ j.succ) else 0
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single (x₁ 0)]
      · simp
      · intro c _ hc
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hc h.symm
      · simp
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun x₁ _ => ?_
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hc h
      · simp

/-- The trace of a product of `m ≥ 1` square matrices is the cyclic state sum: the sum over the
families of `m` indices of the products of the entries at consecutive indices, the index after
the last one being the first. -/
theorem trace_list_prod_ofFn {m : ℕ} [NeZero m] (M : Fin m → Matrix n n R) :
    (List.ofFn M).prod.trace = ∑ ε : Fin m → n, ∏ j : Fin m, M j (ε j) (ε (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, list_prod_ofFn_apply]
  rw [Finset.sum_comm, ← (Fin.snocEquiv fun _ : Fin (k + 2) => n).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have h0 : ∀ x : n, (Fin.snoc ε x : Fin (k + 2) → n) 0 = ε 0 := fun x => by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, h0]
  rw [Finset.sum_eq_single (ε 0), Finset.sum_eq_single (ε 0)]
  · rw [if_pos ⟨rfl, rfl⟩]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]
  · intro c _ hc
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hc h.symm
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]
    rintro ⟨h, h'⟩
    exact hc (h'.trans h.symm)
  · simp

/-- The trace of a product of the matrices `diagonal (d j) * C j`, for `m ≥ 1` factors, is the
sum over the families `ε` of `m` indices of the products of the weights `d j (ε j)` and of the
entries `C j (ε j) (ε (j + 1))`. -/
theorem trace_list_prod_ofFn_diagonal_mul {m : ℕ} [NeZero m] (d : Fin m → n → R)
    (C : Fin m → Matrix n n R) :
    (List.ofFn fun j => Matrix.diagonal (d j) * C j).prod.trace =
      ∑ ε : Fin m → n, ∏ j : Fin m, d j (ε j) * C j (ε j) (ε (j + 1)) := by
  rw [trace_list_prod_ofFn]
  simp only [Matrix.diagonal_mul]

/-- The state sum of a closed itinerary with `m ≥ 1` crossings, for matrices of size two: the
trace of the product of the matrices `diagonal ![z j, zinv j] * C j` is the sum over the
families of `m` signs of the products of the weights, `z j` for the first sign and `zinv j` for
the second one, and of the entries of the `C j` between consecutive signs. -/
theorem trace_list_prod_ofFn_diagonal_two {m : ℕ} [NeZero m] (z zinv : Fin m → R)
    (C : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (List.ofFn fun j => Matrix.diagonal ![z j, zinv j] * C j).prod.trace =
      ∑ ε : Fin m → Fin 2,
        ∏ j : Fin m, (if ε j = 0 then z j else zinv j) * C j (ε j) (ε (j + 1)) := by
  rw [trace_list_prod_ofFn_diagonal_mul]
  refine Finset.sum_congr rfl fun ε _ => Finset.prod_congr rfl fun j _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨ε j, rfl⟩ with h | h <;> simp [h]

end Matrix

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The matrix `Teichmuller.shearMatrix x` is the diagonal matrix with the entries `√x` and
`(√x)⁻¹`. -/
theorem shearMatrix_eq_diagonal (x : ℝ) :
    shearMatrix x = Matrix.diagonal ![Real.sqrt x, (Real.sqrt x)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix]

open Classical in
/-- The itinerary trace of a cut curve with `m ≥ 1` crossings is a state sum: the sum over the
assignments `ε` of a state to each crossing, `0` for `+` and `1` for `-`, of the products over
the pieces of the weight of the state at the entry of the piece, `√x` or `(√x)⁻¹` for the
number `x` of the edge crossed there, and of the entry of the turn matrix of the piece between
the states at its entry and at its exit. -/
theorem coe_itineraryTrace_eq_sum (lam : Surface.IdealTriangulation S F E) (x : E → ℝ)
    {m : ℕ} [NeZero m] (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ) :
    ((itineraryTrace lam x m t f a b y : ℝ) : ℂ) = ∑ ε : Fin m → Fin 2, ∏ j : Fin m,
      (if ε j = 0 then ((Real.sqrt (x (lam.side (f j) (a j))) : ℝ) : ℂ)
        else ((Real.sqrt (x (lam.side (f j) (a j))) : ℝ) : ℂ)⁻¹) *
      ((turnMatrix (a j) (b j) (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1))
        (ε j) (ε (j + 1)) : ℝ) : ℂ) := by
  rw [itineraryTrace]
  simp only [shearMatrix_eq_diagonal]
  rw [Matrix.trace_list_prod_ofFn_diagonal_two]
  push_cast
  refine Finset.sum_congr rfl fun ε _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

end Teichmuller
