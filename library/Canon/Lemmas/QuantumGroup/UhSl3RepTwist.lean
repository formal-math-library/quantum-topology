/-
A second three-dimensional representation of the h-adic quantum group of type A₂, and the
tensor product of the two.
-/
import Canon.Lemmas.QuantumGroup.UhSl3Rep
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# The twisted vector representation of `U_h(𝔰𝔩₃)` and the order of products

The vector representation `ρ` of `QuantumGroup.UhB k (CartanDatum.typeA 2) t` composed with the
diagram automorphism is a second representation `ρ'` on `k⟦X⟧³`, with `E_0 ↦ e_(12)`,
`E_1 ↦ e_(01)`, `F_0 ↦ e_(21)`, `F_1 ↦ e_(10)`.  In the tensor square of `ρ` every product of
two root vectors `E_β ⊗̂ F_β`, `E_γ ⊗̂ F_γ` vanishes, so that it cannot tell in which order the
factors of an R-matrix are multiplied.  In `ρ ⊗ ρ'` the product of the factors of the two
simple roots survives in one order and vanishes in the other.  This file computes the entry
that tells the two orders apart for a product of three `q`-exponentials, and reduces a sum
over triples of natural numbers, such as a quasi-R-matrix along a word of three letters, to
its eight terms with exponents `0` and `1`.
-/

namespace Hadic

open PowerSeries

variable (k : Type*) [CommRing k]

/-- A linear map to a separated module sends the sum of a family indexed by the triples of
natural numbers, whose images vanish as soon as one member of the triple is at least `2`, to
the sum of the images at the eight triples of zeros and ones. -/
theorem HasSum.map_eq_sum_binary_triples {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [AddCommGroup W] [Module k⟦X⟧ W] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W]
    {x : (Fin 3 → ℕ) → V} {s : V} (hx : HasSum k x s) (f : V →ₗ[k⟦X⟧] W)
    (h : ∀ n : Fin 3 → ℕ, (∃ r, 2 ≤ n r) → f (x n) = 0) :
    f s = ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
      f (x ![a, b, c]) := by
  classical
  have hinj : Function.Injective fun p : ℕ × ℕ × ℕ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℕ) := by
    intro p p' hp
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    have h2 := congrFun hp 2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hF := (hx.map k f).unique k (hasSum_of_eq_zero k
    ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2).image
      fun p : ℕ × ℕ × ℕ => (![p.1, p.2.1, p.2.2] : Fin 3 → ℕ)) fun n hn => h n ?_)
  · rw [hF, Finset.sum_image fun p _ p' _ hp => hinj hp, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_product _ _ _
  · by_contra hcon
    push Not at hcon
    refine hn (Finset.mem_image.2 ⟨(n 0, n 1, n 2), ?_, ?_⟩)
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hcon 0, hcon 1, hcon 2⟩
    · funext r
      fin_cases r <;> rfl

end Hadic

namespace QuantumGroup

namespace UhB

open PowerSeries Kronecker

section Twist

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- The matrices of the vector representation, with the two indices exchanged, satisfy the
defining relations of `U_h` in type `A₂`. -/
theorem typeA2_relations_twist :
    ∀ r ∈ relators k t (CartanDatum.typeA 2),
      preEval k (fun i : Fin 2 => (Sl3Vector.E i.rev : Matrix (Fin 3) (Fin 3) k⟦X⟧))
        (fun i => Sl3Vector.F i.rev) (fun i => vectorH k i.rev) r = 0 := by
  have hexp : ∀ i j : Fin 2, i ≠ j → (CartanDatum.typeA 2).serreExp i j = 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  refine preEval_eq_zero_of_relations _ _ _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => Sl3Vector.E_mul_F_of_ne (Fin.rev_injective.ne hij))
    (fun i j hij => ?_) (fun i j hij => ?_)
  · rw [vectorH, vectorH, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, vectorH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [vectorWeight, Sl3Vector.E, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
        Fin.rev] <;>
      norm_num
  · refine Matrix.ext fun a b => ?_
    rw [Matrix.sub_apply, vectorH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
      Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [vectorWeight, Sl3Vector.F, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
        Fin.rev] <;>
      norm_num
  · rw [vectorH, cartanEval_diagonal]
    refine Matrix.ext fun a b => ?_
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [vectorWeight, Sl3Vector.E, Sl3Vector.F, map_eval_one_cartanSeries,
        map_eval_neg_one_cartanSeries, map_eval_zero_cartanSeries, Fin.rev]
  · rw [hexp i j hij]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.E_mul_E_self _)
      (Sl3Vector.E_mul_E_mul_E _ _)
  · rw [hexp i j hij]
    exact Sl3Vector.qSerre_two_eq_zero _ _ _ (Sl3Vector.F_mul_F_self _)
      (Sl3Vector.F_mul_F_mul_F _ _)

/-- The vector representation of `U_h` of type `A₂` twisted by the diagram automorphism: the
algebra homomorphism to the `3 × 3` matrices over `k⟦X⟧` with `E_0 ↦ e_(12)`, `E_1 ↦ e_(01)`,
`F_0 ↦ e_(21)`, `F_1 ↦ e_(10)`, `H_0 ↦ diag (0, 1, -1)` and `H_1 ↦ diag (1, -1, 0)`. -/
noncomputable def vectorRepA2Twist :
    UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧ :=
  lift k (CartanDatum.typeA 2) t _ _ _ (typeA2_relations_twist k t)

/-- In the twisted vector representation `E_0` acts by the matrix unit `e_(12)`. -/
theorem vectorRepA2Twist_E_zero :
    vectorRepA2Twist k t (E k (CartanDatum.typeA 2) t 0) = Matrix.single 1 2 1 := by
  rw [vectorRepA2Twist, lift_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single, Fin.rev]

/-- In the twisted vector representation `E_1` acts by the matrix unit `e_(01)`. -/
theorem vectorRepA2Twist_E_one :
    vectorRepA2Twist k t (E k (CartanDatum.typeA 2) t 1) = Matrix.single 0 1 1 := by
  rw [vectorRepA2Twist, lift_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single, Fin.rev]

/-- In the twisted vector representation `F_0` acts by the matrix unit `e_(21)`. -/
theorem vectorRepA2Twist_F_zero :
    vectorRepA2Twist k t (F k (CartanDatum.typeA 2) t 0) = Matrix.single 2 1 1 := by
  rw [vectorRepA2Twist, lift_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single, Fin.rev]

/-- In the twisted vector representation `F_1` acts by the matrix unit `e_(10)`. -/
theorem vectorRepA2Twist_F_one :
    vectorRepA2Twist k t (F k (CartanDatum.typeA 2) t 1) = Matrix.single 1 0 1 := by
  rw [vectorRepA2Twist, lift_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single, Fin.rev]

end Twist

section TensorTwist

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- In the tensor product of two matrix representations `ρ` and `ρ'`, the `q`-exponential of a
multiple `c • a ⊗̂ b`, with `c` divisible by `h` and `ρ a` of square zero, is
`1 + c • ρ a ⊗ ρ' b`, at every base. -/
theorem map_qExp_smul_tmul_of_sq_eq_zero₂ {I : Type*} {C : CartanDatum I} {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix m m k⟦X⟧) (ρ' : UhB k C t →ₐ[k⟦X⟧] Matrix n n k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] Matrix (m × n) (m × n) k⟦X⟧)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ' b) (a b : UhB k C t) (ha : ρ a * ρ a = 0)
    (p : k⟦X⟧) {c : k⟦X⟧} (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Φ (Hadic.qExp k p (c • Hadic.tmul k a b)) = 1 + c • (ρ a ⊗ₖ ρ' b) := by
  obtain ⟨c', rfl⟩ := hc
  have h2 : (ρ a ⊗ₖ ρ' b) ^ 2 = 0 := by
    rw [pow_two, ← Matrix.mul_kronecker_mul, ha, Matrix.zero_kronecker]
  rw [Hadic.map_qExp_of_sq_eq_zero k Φ p ⟨c' • Hadic.tmul k a b, by rw [mul_smul]⟩
    (by rw [map_smul, hΦ, smul_pow, h2, smul_zero]), map_smul, hΦ]

/-- A product `(1 + c A) (1 + c B) (1 + c D)` in which the products `A B` and `B D` vanish is
`1 + c (A + B + D) + c² A D`. -/
theorem one_add_smul_mul_three_of_mul_eq_zero {R M : Type*} [CommRing R] [Ring M] [Algebra R M]
    (c : R) (A B D : M) (hAB : A * B = 0) (hBD : B * D = 0) :
    (1 + c • A) * ((1 + c • B) * (1 + c • D)) = 1 + c • (A + B + D) + (c * c) • (A * D) := by
  simp only [mul_add, add_mul, mul_one, one_mul, hAB, hBD, smul_zero, add_zero, smul_add,
    mul_smul_comm, smul_mul_assoc, smul_smul]
  abel

variable (ρ ρ' : UhB k (CartanDatum.typeA 2) t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧)
  (Φ : Hadic.completedTensor k (UhB k (CartanDatum.typeA 2) t) (UhB k (CartanDatum.typeA 2) t)
    →ₐ[k⟦X⟧] Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) k⟦X⟧)

/-- **The order of three `q`-exponentials, read off in rank two.**  Let `ρ` act by the matrix
units `e_(01)`, `e_(12)` for `E_0`, `E_1` and `ρ'` by `e_(21)`, `e_(10)` for `F_0`, `F_1`, and
let `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ' b`.  The product of the `q`-exponentials of `c • E_0 ⊗̂ F_0`, of
`c • (E_0 E_1 - u E_1 E_0) ⊗̂ (F_1 F_0 - p F_0 F_1)` and of `c • E_1 ⊗̂ F_1`, in this order, has
the entry `c (c - p)` at the row `(0, 2)` and the column `(2, 0)`: the cross term of the first
and the last factor contributes `c²`. -/
theorem map_qExp_triple_twist_apply
    (hE0 : ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1)
    (hE1 : ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1)
    (hF0 : ρ' (F k (CartanDatum.typeA 2) t 0) = Matrix.single 2 1 1)
    (hF1 : ρ' (F k (CartanDatum.typeA 2) t 1) = Matrix.single 1 0 1)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ' b) (b₀ b₁ b₂ u p : k⟦X⟧) {c : k⟦X⟧}
    (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Φ (Hadic.qExp k b₀ (c • Hadic.tmul k (E k (CartanDatum.typeA 2) t 0)
          (F k (CartanDatum.typeA 2) t 0)) *
        (Hadic.qExp k b₁ (c • Hadic.tmul k
            (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
              u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0))
            (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
              p • (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1))) *
          Hadic.qExp k b₂ (c • Hadic.tmul k (E k (CartanDatum.typeA 2) t 1)
            (F k (CartanDatum.typeA 2) t 1)))) (0, 2) (2, 0) = c * (c - p) := by
  have hX : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) =
      Matrix.single 0 2 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have hY : ρ' (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
      p • (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1)) =
      -(p • Matrix.single 2 0 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one]
  have h0 : ρ (E k (CartanDatum.typeA 2) t 0) * ρ (E k (CartanDatum.typeA 2) t 0) = 0 := by
    rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h1 : ρ (E k (CartanDatum.typeA 2) t 1) * ρ (E k (CartanDatum.typeA 2) t 1) = 0 := by
    rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h2 : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
        u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) *
      ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
        u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) = 0 := by
    rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  rw [map_mul, map_mul, map_qExp_smul_tmul_of_sq_eq_zero₂ k t ρ ρ' Φ hΦ _ _ h0 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero₂ k t ρ ρ' Φ hΦ _ _ h1 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero₂ k t ρ ρ' Φ hΦ _ _ h2 _ hc, hX, hY, hE0, hE1, hF0, hF1,
    one_add_smul_mul_three_of_mul_eq_zero _ _ _ _ ?_ ?_, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  · simp
    ring
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      Matrix.zero_kronecker]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide),
      Matrix.zero_kronecker]

/-- The product of the three `q`-exponentials of `map_qExp_triple_twist_apply` in the other
order has the entry `-c p` at the row `(0, 2)` and the column `(2, 0)`: the cross term of the
two outer factors vanishes. -/
theorem map_qExp_triple_twist_reverse_apply
    (hE0 : ρ (E k (CartanDatum.typeA 2) t 0) = Matrix.single 0 1 1)
    (hE1 : ρ (E k (CartanDatum.typeA 2) t 1) = Matrix.single 1 2 1)
    (hF0 : ρ' (F k (CartanDatum.typeA 2) t 0) = Matrix.single 2 1 1)
    (hF1 : ρ' (F k (CartanDatum.typeA 2) t 1) = Matrix.single 1 0 1)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ' b) (b₀ b₁ b₂ u p : k⟦X⟧) {c : k⟦X⟧}
    (hc : ∃ c' : k⟦X⟧, c = X * c') :
    Φ (Hadic.qExp k b₂ (c • Hadic.tmul k (E k (CartanDatum.typeA 2) t 1)
          (F k (CartanDatum.typeA 2) t 1)) *
        (Hadic.qExp k b₁ (c • Hadic.tmul k
            (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
              u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0))
            (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
              p • (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1))) *
          Hadic.qExp k b₀ (c • Hadic.tmul k (E k (CartanDatum.typeA 2) t 0)
            (F k (CartanDatum.typeA 2) t 0)))) (0, 2) (2, 0) = -(c * p) := by
  have hX : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
      u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) =
      Matrix.single 0 2 1 := by
    rw [map_sub, map_mul, map_smul, map_mul, hE0, hE1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), smul_zero, sub_zero, mul_one]
  have hY : ρ' (F k (CartanDatum.typeA 2) t 1 * F k (CartanDatum.typeA 2) t 0 -
      p • (F k (CartanDatum.typeA 2) t 0 * F k (CartanDatum.typeA 2) t 1)) =
      -(p • Matrix.single 2 0 1) := by
    rw [map_sub, map_mul, map_smul, map_mul, hF0, hF1, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_sub, mul_one]
  have h0 : ρ (E k (CartanDatum.typeA 2) t 0) * ρ (E k (CartanDatum.typeA 2) t 0) = 0 := by
    rw [hE0, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h1 : ρ (E k (CartanDatum.typeA 2) t 1) * ρ (E k (CartanDatum.typeA 2) t 1) = 0 := by
    rw [hE1, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  have h2 : ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
        u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) *
      ρ (E k (CartanDatum.typeA 2) t 0 * E k (CartanDatum.typeA 2) t 1 -
        u • (E k (CartanDatum.typeA 2) t 1 * E k (CartanDatum.typeA 2) t 0)) = 0 := by
    rw [hX, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  rw [map_mul, map_mul, map_qExp_smul_tmul_of_sq_eq_zero₂ k t ρ ρ' Φ hΦ _ _ h0 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero₂ k t ρ ρ' Φ hΦ _ _ h1 _ hc,
    map_qExp_smul_tmul_of_sq_eq_zero₂ k t ρ ρ' Φ hΦ _ _ h2 _ hc, hX, hY, hE0, hE1, hF0, hF1,
    one_add_smul_mul_three_of_mul_eq_zero _ _ _ _ ?_ ?_, ← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 1 2 0 (by decide), Matrix.zero_kronecker]
  · simp
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 1 2 0 (by decide),
      Matrix.zero_kronecker]
  · rw [← Matrix.mul_kronecker_mul, Matrix.single_mul_single_of_ne (1 : k⟦X⟧) 0 2 0 (by decide),
      Matrix.zero_kronecker]

end TensorTwist

section SumTriple

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)

/-- **A sum over triples in a tensor product of matrix representations.**  Let `ρ`, `ρ'` be
matrix representations of `U_h` and `Φ (a ⊗̂ b) = ρ a ⊗ₖ ρ' b`.  If `θ` is the sum of the family
`σ n • (f₂^(n₂) f₁^(n₁) f₀^(n₀)) ⊗̂ (e₂^n₂ e₁^n₁ e₀^n₀)` over the triples `n` of natural numbers,
with divided powers on the left, and the three `ρ' e_r` have square zero, then `Φ θ` is the sum
of the eight terms with `n` a triple of zeros and ones. -/
theorem map_hasSum_triple {I : Type*} {C : CartanDatum I} {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix m m k⟦X⟧) (ρ' : UhB k C t →ₐ[k⟦X⟧] Matrix n n k⟦X⟧)
    (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] Matrix (m × n) (m × n) k⟦X⟧)
    (hΦ : ∀ a b, Φ (Hadic.tmul k a b) = ρ a ⊗ₖ ρ' b) (v₀ v₁ v₂ : k⟦X⟧ˣ)
    (f₀ f₁ f₂ e₀ e₁ e₂ : UhB k C t) (he₀ : ρ' e₀ * ρ' e₀ = 0) (he₁ : ρ' e₁ * ρ' e₁ = 0)
    (he₂ : ρ' e₂ * ρ' e₂ = 0) (σ : (Fin 3 → ℕ) → k⟦X⟧)
    {x : (Fin 3 → ℕ) → Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    {θ : Hadic.completedTensor k (UhB k C t) (UhB k C t)} (hx : Hadic.HasSum k x θ)
    (hterm : ∀ n, x n = σ n • Hadic.tmul k
      (dividedPowerB v₂ f₂ (n 2) * (dividedPowerB v₁ f₁ (n 1) * dividedPowerB v₀ f₀ (n 0)))
      (e₂ ^ n 2 * (e₁ ^ n 1 * e₀ ^ n 0))) :
    Φ θ = σ ![0, 0, 0] • 1 + σ ![1, 0, 0] • (ρ f₀ ⊗ₖ ρ' e₀) + σ ![0, 1, 0] • (ρ f₁ ⊗ₖ ρ' e₁) +
      σ ![0, 0, 1] • (ρ f₂ ⊗ₖ ρ' e₂) + σ ![1, 1, 0] • ((ρ f₁ * ρ f₀) ⊗ₖ (ρ' e₁ * ρ' e₀)) +
      σ ![1, 0, 1] • ((ρ f₂ * ρ f₀) ⊗ₖ (ρ' e₂ * ρ' e₀)) +
      σ ![0, 1, 1] • ((ρ f₂ * ρ f₁) ⊗ₖ (ρ' e₂ * ρ' e₁)) +
      σ ![1, 1, 1] • ((ρ f₂ * (ρ f₁ * ρ f₀)) ⊗ₖ (ρ' e₂ * (ρ' e₁ * ρ' e₀))) := by
  have hval : ∀ n, Φ (x n) = σ n •
      ((ρ (dividedPowerB v₂ f₂ (n 2)) *
          (ρ (dividedPowerB v₁ f₁ (n 1)) * ρ (dividedPowerB v₀ f₀ (n 0)))) ⊗ₖ
        (ρ' e₂ ^ n 2 * (ρ' e₁ ^ n 1 * ρ' e₀ ^ n 0))) := fun n => by
    simp only [hterm, map_smul, hΦ, map_mul, map_pow]
  have h := hx.map_eq_sum_binary_triples k Φ.toLinearMap fun n hn => by
    obtain ⟨r, hr⟩ := hn
    rw [AlgHom.toLinearMap_apply, hval]
    have h0 : ρ' e₂ ^ n 2 * (ρ' e₁ ^ n 1 * ρ' e₀ ^ n 0) = 0 := by
      fin_cases r
      · have hr' : 2 ≤ n 0 := hr
        rw [pow_eq_zero_of_le hr' (by rw [pow_two]; exact he₀), mul_zero, mul_zero]
      · have hr' : 2 ≤ n 1 := hr
        rw [pow_eq_zero_of_le hr' (by rw [pow_two]; exact he₁), zero_mul, mul_zero]
      · have hr' : 2 ≤ n 2 := hr
        rw [pow_eq_zero_of_le hr' (by rw [pow_two]; exact he₂), zero_mul]
    rw [h0, Matrix.kronecker_zero, smul_zero]
  rw [AlgHom.toLinearMap_apply] at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, AlgHom.toLinearMap_apply,
    hval]
  simp
  abel

end SumTriple

end UhB

end QuantumGroup
