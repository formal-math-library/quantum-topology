/-
The Cartan datum of type A₁ × A₁ and the matrices of the tensor square of the vector
representation of 𝔰𝔩₂ × 𝔰𝔩₂.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Canon.QuantumGroup.Component
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# Type `A₁ × A₁`: the Cartan datum and the matrices of a representation

The Cartan datum of type `A₁ × A₁` has two vertices and no edge, so its Dynkin diagram has two
components, and a family indexed by the components is a pair.  On the tensor square of `R²` the
matrices `!![0, 1; 0, 0]`, `!![0, 0; 1, 0]`, `!![1, 0; 0, -1]` of the vector representation of
`𝔰𝔩₂`, placed on the first factor and on the second, satisfy the relations of `𝔰𝔩₂ × 𝔰𝔩₂`.
Over `k⟦X⟧` the values of power series at the diagonal matrices `pairH` are computed: these are
the matrix identities behind the representation of the h-adic quantum group of type `A₁ × A₁`
with a parameter for each component, and they do not depend on that algebra.

## Main definitions

* `QuantumGroup.CartanDatum.typeA1A1`: the Cartan datum.
* `QuantumGroup.UhComp.ofSeries.pairE`, `QuantumGroup.UhComp.ofSeries.pairF`,
  `QuantumGroup.UhComp.ofSeries.pairH`: the matrices.

## Main statements

* `QuantumGroup.CartanDatum.typeA1A1_component_injective`,
  `QuantumGroup.CartanDatum.typeA1A1_component_zero_ne_one`: the two vertices lie in different
  components, and there is no other component.
* `QuantumGroup.UhComp.ofSeries.pairH_mul_pairE`, `QuantumGroup.UhComp.ofSeries.pairE_mul_pairF`, …:
  the relations.
* `QuantumGroup.UhComp.ofSeries.cartanEval_pairH_cartanSeries`,
  `QuantumGroup.UhComp.ofSeries.cartanEval_pairH_zero_exp`,
  `QuantumGroup.UhComp.ofSeries.cartanEval_pairH_one_exp`: the values of `sinh(X T s) / sinh(X s)`
  and of `e^{X T s}` at the matrices `pairH`.
-/

namespace QuantumGroup

open PowerSeries Kronecker

namespace CartanDatum

/-- The Cartan datum of type `A₁ × A₁`: two vertices and no edge, with the Cartan matrix
`diag (2, 2)` and both symmetrizers `1`. -/
def typeA1A1 : CartanDatum (Fin 2) :=
  ofSymm !![2, 0; 0, 2] (by decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide)
    (by decide)

theorem typeA1A1_cartan_self (i : Fin 2) : typeA1A1.cartan i i = 2 :=
  typeA1A1.cartan_diag i

theorem typeA1A1_cartan_of_ne {i j : Fin 2} (h : i ≠ j) : typeA1A1.cartan i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

theorem typeA1A1_d (i : Fin 2) : typeA1A1.d i = 1 :=
  rfl

theorem typeA1A1_serreExp_of_ne {i j : Fin 2} (h : i ≠ j) : typeA1A1.serreExp i j = 1 := by
  rw [serreExp, typeA1A1_cartan_of_ne h]
  rfl

/-- In type `A₁ × A₁` different vertices lie in different components. -/
theorem typeA1A1_component_injective : Function.Injective typeA1A1.component := by
  have h : ∀ i j : Fin 2, typeA1A1.cartan i j ≠ 0 → i = j := fun i j hij =>
    by_contra fun hne => hij (typeA1A1_cartan_of_ne hne)
  intro i j hij
  exact congrArg (Quot.lift (fun i : Fin 2 => i) h) hij

/-- The two vertices of type `A₁ × A₁` lie in different components. -/
theorem typeA1A1_component_zero_ne_one : typeA1A1.component 0 ≠ typeA1A1.component 1 :=
  fun h => absurd (typeA1A1_component_injective h) (by decide)

/-- The Dynkin diagram of type `A₁ × A₁` has the two components of its two vertices, and no
other. -/
theorem typeA1A1_component_eq (κ : typeA1A1.Component) :
    κ = typeA1A1.component 0 ∨ κ = typeA1A1.component 1 := by
  obtain ⟨i, rfl⟩ := typeA1A1.component_surjective κ
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A family of parameters for type `A₁ × A₁` is any pair: the two values may be prescribed. -/
theorem typeA1A1_exists_family {α : Type*} (a b : α) :
    ∃ t : typeA1A1.Component → α, t (typeA1A1.component 0) = a ∧ t (typeA1A1.component 1) = b := by
  have h : ∀ i j : Fin 2, typeA1A1.cartan i j ≠ 0 → ![a, b] i = ![a, b] j := fun i j hij => by
    rw [show i = j from by_contra fun hne => hij (typeA1A1_cartan_of_ne hne)]
  exact ⟨Quot.lift ![a, b] h, rfl, rfl⟩

end CartanDatum

namespace UhComp.ofSeries

open CartanDatum

section Matrices

variable (R : Type*) [CommRing R]

/-- The matrices of `E_0`, `E_1` on the tensor square of `R²`: the matrix `!![0, 1; 0, 0]` on
the first factor and on the second. -/
def pairE (i : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  ![!![0, 1; 0, 0] ⊗ₖ 1, 1 ⊗ₖ !![0, 1; 0, 0]] i

/-- The matrices of `F_0`, `F_1` on the tensor square of `R²`: the matrix `!![0, 0; 1, 0]` on
the first factor and on the second. -/
def pairF (i : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  ![!![0, 0; 1, 0] ⊗ₖ 1, 1 ⊗ₖ !![0, 0; 1, 0]] i

/-- The matrices of `H_0`, `H_1` on the tensor square of `R²`: the matrix `!![1, 0; 0, -1]` on
the first factor and on the second. -/
def pairH (i : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  ![!![1, 0; 0, -1] ⊗ₖ 1, 1 ⊗ₖ !![1, 0; 0, -1]] i

variable {R}

theorem sl2_h_mul_e :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) * !![0, 1; 0, 0] =
      !![0, 1; 0, 0] * !![1, 0; 0, -1] + (2 : ℤ) • !![0, 1; 0, 0] := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;> first | (simp; done) | (simp; norm_num)

theorem sl2_h_mul_f :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; 1, 0] + (2 : ℤ) • !![0, 0; 1, 0] =
      !![0, 0; 1, 0] * !![1, 0; 0, -1] := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;> first | (simp; done) | (simp; norm_num)

theorem sl2_e_mul_f :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; 1, 0] =
      !![0, 0; 1, 0] * !![0, 1; 0, 0] + !![1, 0; 0, -1] := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp

theorem pairH_mul_pairH (i j : Fin 2) : pairH R i * pairH R j = pairH R j * pairH R i := by
  fin_cases i <;> fin_cases j <;> simp [pairH, ← Matrix.mul_kronecker_mul]

theorem pairH_mul_pairE (i j : Fin 2) :
    pairH R i * pairE R j = pairE R j * pairH R i + typeA1A1.cartan i j • pairE R j := by
  fin_cases i <;> fin_cases j
  · change !![1, 0; 0, -1] ⊗ₖ 1 * !![0, 1; 0, 0] ⊗ₖ 1 = !![0, 1; 0, 0] ⊗ₖ 1 * !![1, 0; 0, -1] ⊗ₖ 1
      + (2 : ℤ) • (!![0, 1; 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sl2_h_mul_e, Matrix.add_kronecker,
      Matrix.smul_kronecker, mul_one]
  · change !![1, 0; 0, -1] ⊗ₖ 1 * 1 ⊗ₖ !![0, 1; 0, 0] = 1 ⊗ₖ !![0, 1; 0, 0] * !![1, 0; 0, -1] ⊗ₖ 1
      + (0 : ℤ) • ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![0, 1; 0, 0])
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul,
      zero_smul, add_zero]
  · change 1 ⊗ₖ !![1, 0; 0, -1] * !![0, 1; 0, 0] ⊗ₖ 1 = !![0, 1; 0, 0] ⊗ₖ 1 * 1 ⊗ₖ !![1, 0; 0, -1]
      + (0 : ℤ) • (!![0, 1; 0, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul,
      zero_smul, add_zero]
  · change 1 ⊗ₖ !![1, 0; 0, -1] * 1 ⊗ₖ !![0, 1; 0, 0] = 1 ⊗ₖ !![0, 1; 0, 0] * 1 ⊗ₖ !![1, 0; 0, -1]
      + (2 : ℤ) • ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![0, 1; 0, 0])
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sl2_h_mul_e, Matrix.kronecker_add,
      Matrix.kronecker_smul, mul_one]

theorem pairH_mul_pairF (i j : Fin 2) :
    pairH R i * pairF R j + typeA1A1.cartan i j • pairF R j = pairF R j * pairH R i := by
  fin_cases i <;> fin_cases j
  · change !![1, 0; 0, -1] ⊗ₖ 1 * !![0, 0; 1, 0] ⊗ₖ 1
      + (2 : ℤ) • (!![0, 0; 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) =
        !![0, 0; 1, 0] ⊗ₖ 1 * !![1, 0; 0, -1] ⊗ₖ 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← sl2_h_mul_f,
      Matrix.add_kronecker, Matrix.smul_kronecker, mul_one]
  · change !![1, 0; 0, -1] ⊗ₖ 1 * 1 ⊗ₖ !![0, 0; 1, 0]
      + (0 : ℤ) • ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![0, 0; 1, 0]) =
        1 ⊗ₖ !![0, 0; 1, 0] * !![1, 0; 0, -1] ⊗ₖ 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul,
      zero_smul, add_zero]
  · change 1 ⊗ₖ !![1, 0; 0, -1] * !![0, 0; 1, 0] ⊗ₖ 1
      + (0 : ℤ) • (!![0, 0; 1, 0] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)) =
        !![0, 0; 1, 0] ⊗ₖ 1 * 1 ⊗ₖ !![1, 0; 0, -1]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul,
      zero_smul, add_zero]
  · change 1 ⊗ₖ !![1, 0; 0, -1] * 1 ⊗ₖ !![0, 0; 1, 0]
      + (2 : ℤ) • ((1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![0, 0; 1, 0]) =
        1 ⊗ₖ !![0, 0; 1, 0] * 1 ⊗ₖ !![1, 0; 0, -1]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← sl2_h_mul_f,
      Matrix.kronecker_add, Matrix.kronecker_smul, mul_one]

theorem pairE_mul_pairF (i : Fin 2) :
    pairE R i * pairF R i = pairF R i * pairE R i + pairH R i := by
  fin_cases i
  · change !![0, 1; 0, 0] ⊗ₖ 1 * !![0, 0; 1, 0] ⊗ₖ 1 = !![0, 0; 1, 0] ⊗ₖ 1 * !![0, 1; 0, 0] ⊗ₖ 1
      + !![1, 0; 0, -1] ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) R)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sl2_e_mul_f, Matrix.add_kronecker,
      mul_one]
  · change 1 ⊗ₖ !![0, 1; 0, 0] * 1 ⊗ₖ !![0, 0; 1, 0] = 1 ⊗ₖ !![0, 0; 1, 0] * 1 ⊗ₖ !![0, 1; 0, 0]
      + (1 : Matrix (Fin 2) (Fin 2) R) ⊗ₖ !![1, 0; 0, -1]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, sl2_e_mul_f, Matrix.kronecker_add,
      mul_one]

theorem pairE_mul_pairF_of_ne {i j : Fin 2} (hij : i ≠ j) :
    pairE R i * pairF R j = pairF R j * pairE R i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    simp [pairE, pairF, ← Matrix.mul_kronecker_mul]

theorem pairE_mul_pairE (i j : Fin 2) : pairE R i * pairE R j = pairE R j * pairE R i := by
  fin_cases i <;> fin_cases j <;> simp [pairE, ← Matrix.mul_kronecker_mul]

theorem pairF_mul_pairF (i j : Fin 2) : pairF R i * pairF R j = pairF R j * pairF R i := by
  fin_cases i <;> fin_cases j <;> simp [pairF, ← Matrix.mul_kronecker_mul]

/-- The matrix `!![1, 0; 0, -1]` on the first factor is diagonal, with constant entries. -/
theorem pairH_zero_eq_diagonal :
    (pairH R⟦X⟧ 0) = Matrix.diagonal fun p : Fin 2 × Fin 2 => (C (![1, -1] p.1 : R) : R⟦X⟧) := by
  ext ⟨a, b⟩ ⟨c, d⟩ : 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pairH]

/-- The matrix `!![1, 0; 0, -1]` on the second factor is diagonal, with constant entries. -/
theorem pairH_one_eq_diagonal :
    (pairH R⟦X⟧ 1) = Matrix.diagonal fun p : Fin 2 × Fin 2 => (C (![1, -1] p.2 : R) : R⟦X⟧) := by
  ext ⟨a, b⟩ ⟨c, d⟩ : 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pairH]

end Matrices

section Series

variable (k : Type*) [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- For exponent `1` the quantum Serre element is the commutator. -/
theorem qSerre_one_eq {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (v : (k⟦X⟧)ˣ) (x y : A) :
    qSerre k⟦X⟧ v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]

/-- The value of `Z(T) = sinh(X T s) / sinh(X s)` at the matrix of `H_i` is that matrix, for
every `s`: its diagonal entries are `1` and `-1`. -/
theorem cartanEval_pairH_cartanSeries (i : Fin 2) (s : k⟦X⟧) :
    UhB.cartanEval k (pairH k⟦X⟧ i) (UhB.cartanSeries k s) = pairH k⟦X⟧ i := by
  fin_cases i
  · change UhB.cartanEval k (pairH k⟦X⟧ 0) _ = pairH k⟦X⟧ 0
    rw [pairH_zero_eq_diagonal, UhB.cartanEval_diagonal]
    congr 1
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases a <;>
      simp [UhB.map_eval_one_cartanSeries, UhB.map_eval_neg_one_cartanSeries]
  · change UhB.cartanEval k (pairH k⟦X⟧ 1) _ = pairH k⟦X⟧ 1
    rw [pairH_one_eq_diagonal, UhB.cartanEval_diagonal]
    congr 1
    funext p
    obtain ⟨a, b⟩ := p
    fin_cases b <;>
      simp [UhB.map_eval_one_cartanSeries, UhB.map_eval_neg_one_cartanSeries]

/-- The value of `e^{X T s}` at the matrix of `H_0` is `diag (e^{X s}, e^{-X s})` on the first
factor. -/
theorem cartanEval_pairH_zero_exp (s : k⟦X⟧) :
    UhB.cartanEval k (pairH k⟦X⟧ 0) ((exp (Polynomial k)).subst (UhB.cartanArg k s)) =
      !![(exp k).subst (X * s), 0; 0, (exp k).subst (-(X * s))] ⊗ₖ 1 := by
  rw [pairH_zero_eq_diagonal, UhB.cartanEval_diagonal]
  ext ⟨a, b⟩ ⟨c, d⟩ : 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [UhB.map_eval_exp_subst_cartanArg]

/-- The value of `e^{X T s}` at the matrix of `H_1` is `diag (e^{X s}, e^{-X s})` on the second
factor. -/
theorem cartanEval_pairH_one_exp (s : k⟦X⟧) :
    UhB.cartanEval k (pairH k⟦X⟧ 1) ((exp (Polynomial k)).subst (UhB.cartanArg k s)) =
      1 ⊗ₖ !![(exp k).subst (X * s), 0; 0, (exp k).subst (-(X * s))] := by
  rw [pairH_one_eq_diagonal, UhB.cartanEval_diagonal]
  ext ⟨a, b⟩ ⟨c, d⟩ : 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [UhB.map_eval_exp_subst_cartanArg]

end Series

end UhComp.ofSeries

end QuantumGroup
