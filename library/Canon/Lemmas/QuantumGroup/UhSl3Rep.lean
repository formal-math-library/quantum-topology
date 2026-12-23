/-
The three-dimensional representation of the h-adic quantum group of type A₂.
-/
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.Sl3VectorModule

/-!
# The vector representation of `U_h(𝔰𝔩₃)`

For the Cartan datum of type `A₂` the matrices `E_0 ↦ e_(01)`, `E_1 ↦ e_(12)`, `F_0 ↦ e_(10)`,
`F_1 ↦ e_(21)`, `H_0 ↦ diag (1, -1, 0)`, `H_1 ↦ diag (0, 1, -1)` over `k⟦X⟧` satisfy the
defining relations of `QuantumGroup.UhB k (CartanDatum.typeA 2) t`.  This gives an algebra
homomorphism to the `3 × 3` matrices over `k⟦X⟧`, which separates elements of `U_h` in rank
two.  In the tensor square of a matrix representation, the `q`-exponential of a multiple of
`a ⊗̂ b` with `a` acting by a matrix of square zero is `1 +` that multiple.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section TypeA2

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- The value of `Z(T) = sinh(X T s) / sinh(X s)` at `T = 0` is `0`. -/
theorem map_eval_zero_cartanSeries (s : k⟦X⟧) :
    PowerSeries.map (Polynomial.evalRingHom (0 : k)) (cartanSeries k s) = 0 := by
  have hX : (Polynomial.evalRingHom (0 : k)) Polynomial.X = 0 := by simp
  rw [map_cartanSeries, hX, map_zero, zero_mul, zero_mul]

/-- The weights of `H_0` and `H_1` on the basis of the vector representation: `(1, -1, 0)` and
`(0, 1, -1)`. -/
def vectorWeight (i : Fin 2) : Fin 3 → k :=
  ![![1, -1, 0], ![0, 1, -1]] i

/-- The matrices of `H_0`, `H_1` in the vector representation: `diag (1, -1, 0)` and
`diag (0, 1, -1)`. -/
noncomputable def vectorH (i : Fin 2) : Matrix (Fin 3) (Fin 3) k⟦X⟧ :=
  Matrix.diagonal fun a => (PowerSeries.C (vectorWeight k i a) : k⟦X⟧)

/-- The matrices of the vector representation satisfy the defining relations of `U_h` in type
`A₂`. -/
theorem typeA2_relations :
    ∀ r ∈ relators k t (CartanDatum.typeA 2),
      preEval k (Sl3Vector.E : Fin 2 → Matrix (Fin 3) (Fin 3) k⟦X⟧) Sl3Vector.F (vectorH k) r =
        0 := by
  have hexp : ∀ i j : Fin 2, i ≠ j → (CartanDatum.typeA 2).serreExp i j = 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => Sl3Vector.E_mul_F_of_ne hij) (fun i j hij => ?_)
    (fun i j hij => ?_)
  · rw [vectorH, vectorH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, vectorH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [vectorWeight, Sl3Vector.E, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] <;>
      norm_num
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, vectorH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
      Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [vectorWeight, Sl3Vector.F, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] <;>
      norm_num
  · rw [vectorH, cartanEval_diagonal]
    refine Matrix.ext fun a b => ?_
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [vectorWeight, Sl3Vector.E, Sl3Vector.F, map_eval_one_cartanSeries,
        map_eval_neg_one_cartanSeries, map_eval_zero_cartanSeries]
  · rw [hexp i j hij]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.E_mul_E_self i)
      (Sl3Vector.E_mul_E_mul_E i j)
  · rw [hexp i j hij]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.F_mul_F_self i)
      (Sl3Vector.F_mul_F_mul_F i j)

/-- The vector representation of `U_h` of type `A₂`: the algebra homomorphism to the `3 × 3`
matrices over `k⟦X⟧` with `E_i ↦ Sl3Vector.E i`, `F_i ↦ Sl3Vector.F i` and
`H_i ↦ vectorH k i`. -/
noncomputable def vectorRepA2 :
    UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧ :=
  lift k (CartanDatum.typeA 2) t _ _ _ (typeA2_relations k t)

theorem vectorRepA2_E (i : Fin 2) :
    vectorRepA2 k t (E k (CartanDatum.typeA 2) t i) = Sl3Vector.E i :=
  lift_E _ _ _ _ i

theorem vectorRepA2_F (i : Fin 2) :
    vectorRepA2 k t (F k (CartanDatum.typeA 2) t i) = Sl3Vector.F i :=
  lift_F _ _ _ _ i

theorem vectorRepA2_H (i : Fin 2) :
    vectorRepA2 k t (H k (CartanDatum.typeA 2) t i) = vectorH k i :=
  lift_H _ _ _ _ i

/-- In the vector representation `E_0` acts by the matrix unit `e_(01)`. -/
theorem vectorRepA2_E_zero :
    vectorRepA2 k t (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1 := by
  rw [vectorRepA2_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single]

/-- In the vector representation `E_1` acts by the matrix unit `e_(12)`. -/
theorem vectorRepA2_E_one :
    vectorRepA2 k t (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1 := by
  rw [vectorRepA2_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single]

/-- In the vector representation `F_0` acts by the matrix unit `e_(10)`. -/
theorem vectorRepA2_F_zero :
    vectorRepA2 k t (F k (CartanDatum.typeA 2) t 0) = Matrix.single 1 0 1 := by
  rw [vectorRepA2_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single]

/-- In the vector representation `F_1` acts by the matrix unit `e_(21)`. -/
theorem vectorRepA2_F_one :
    vectorRepA2 k t (F k (CartanDatum.typeA 2) t 1) = Matrix.single 2 1 1 := by
  rw [vectorRepA2_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single]

/-- In the vector representation `H_0` acts by `diag (1, -1, 0)`. -/
theorem vectorRepA2_H_zero :
    vectorRepA2 k t (H k (CartanDatum.typeA 2) t 0) = Matrix.diagonal ![1, -1, 0] := by
  rw [vectorRepA2_H, vectorH]
  congr 1
  funext a
  fin_cases a <;> simp [vectorWeight]

/-- In the vector representation `H_1` acts by `diag (0, 1, -1)`. -/
theorem vectorRepA2_H_one :
    vectorRepA2 k t (H k (CartanDatum.typeA 2) t 1) = Matrix.diagonal ![0, 1, -1] := by
  rw [vectorRepA2_H, vectorH]
  congr 1
  funext a
  fin_cases a <;> simp [vectorWeight]

end TypeA2

section TensorSquare

open Kronecker

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- In the tensor square of a matrix representation `ρ`, the `q`-exponential of a multiple
`c • a ⊗̂ b`, with `c` divisible by `h` and `ρ a` of square zero, is `1 + c • ρ a ⊗ ρ b`, at
every base. -/
theorem map_qExp_smul_tmul_of_sq_eq_zero {I : Type*} {C : CartanDatum I} {n : Type*} [Fintype n]
    [DecidableEq n] (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix n n k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] Matrix (n × n) (n × n) k⟦X⟧)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ b) (a b : UhB k C t) (ha : ρ a * ρ a = 0)
    (p : k⟦X⟧) {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Φ (Hadic.qExp k p (c • Hadic.tmul k a b)) = 1 + c • (ρ a ⊗ₖ ρ b) := by
  obtain ⟨c', rfl⟩ := hc
  have h2 : (ρ a ⊗ₖ ρ b) ^ 2 = 0 := by
    rw [pow_two, ← Matrix.mul_kronecker_mul, ha, Matrix.zero_kronecker]
  rw [Hadic.map_qExp_of_sq_eq_zero k Φ p ⟨c' • Hadic.tmul k a b, by rw [mul_smul]⟩
    (by rw [map_smul, hΦ, smul_pow, h2, smul_zero]), map_smul, hΦ]

/-- A product `(1 + c A) (1 + c B) (1 + c C)` in which the products `A B`, `A C`, `B C` vanish
is `1 + c (A + B + C)`. -/
theorem one_add_smul_mul_three {R M : Type*} [CommRing R] [Ring M] [Algebra R M] (c : R)
    (A B D : M) (hAB : A * B = 0) (hAD : A * D = 0) (hBD : B * D = 0) :
    (1 + c • A) * ((1 + c • B) * (1 + c • D)) = 1 + c • (A + B + D) := by
  simp only [mul_add, add_mul, mul_one, one_mul, hAB, hAD, hBD, smul_zero, add_zero, smul_add,
    mul_smul_comm, smul_mul_assoc]
  abel

end TensorSquare

end UhB

end QuantumGroup
