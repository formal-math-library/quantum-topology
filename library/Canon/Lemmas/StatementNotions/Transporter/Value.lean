/-
Polynomial maps to a vector space as elements of a tensor product.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PolynomialMap
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.FunctionRing
import Mathlib.Algebra.Lie.BaseChange

/-!
# Polynomial maps as elements of a tensor product

The polynomial maps from a vector space `V` to a vector space `L` are the elements of the tensor
product of the ring of polynomial functions on `V` with `L`.  If `L` is a Lie algebra so is this
tensor product, with the bracket of the values.  Derivations of the ring act on it.

## Main definitions

* `StatementNotions.evalAt v`: the value of a polynomial function at a point.
* `StatementNotions.valueAt v`: the value of a polynomial map at a point.
* `StatementNotions.derive D`: a derivation on a tensor product.
* `StatementNotions.timeDerivation K V`: the derivation along `K` of the functions on `K × V`.
* `StatementNotions.originIdeal K V`: the polynomial functions that vanish at the origin.

## Main results

* `StatementNotions.ext_valueAt`: a polynomial map is determined by its values.
* `StatementNotions.exists_valueAt_eq`: every polynomial map is an element of the tensor product.
-/

noncomputable section

open Module TensorProduct

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

variable {K V L R : Type*} [Field K] [AddCommGroup V] [Module K V] [CommRing R] [Algebra K R]

/-- The value of a polynomial function at a point. -/
def evalAt (v : V) : FunctionRing K V →ₐ[K] K :=
  (Pi.evalAlgHom K (fun _ ↦ K) v).comp (FunctionRing.toFun K V)

theorem evalAt_apply (v : V) (p : FunctionRing K V) : evalAt v p = p v := rfl

@[simp]
theorem evalAt_linear (v : V) (l : Dual K V) : evalAt v (FunctionRing.linear K V l) = l v := rfl

theorem ext_evalAt {p q : FunctionRing K V} (h : ∀ v, evalAt v p = evalAt v q) : p = q :=
  FunctionRing.ext h

variable (K V) in
/-- The polynomial functions that vanish at the origin. -/
def originIdeal : Ideal (FunctionRing K V) := RingHom.ker (evalAt (K := K) (0 : V))

variable (K V) in
/-- The derivation along `K` of the polynomial functions on `K × V`. -/
def timeDerivation [Infinite K] [FiniteDimensional K V] :
    Derivation K (FunctionRing K (K × V)) (FunctionRing K (K × V)) :=
  FunctionRing.derivative K (K × V) (1, 0)

section Module

variable [AddCommGroup L] [Module K L]

/-- The value of a polynomial map at a point. -/
def valueAt (v : V) : FunctionRing K V ⊗[K] L →ₗ[K] L :=
  (TensorProduct.lid K L).toLinearMap ∘ₗ (evalAt v).toLinearMap.rTensor L

@[simp]
theorem valueAt_tmul (v : V) (p : FunctionRing K V) (x : L) :
    valueAt v (p ⊗ₜ[K] x) = evalAt v p • x := rfl

@[simp]
theorem valueAt_smul (v : V) (p : FunctionRing K V) (m : FunctionRing K V ⊗[K] L) :
    valueAt v (p • m) = evalAt v p • valueAt v m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => rw [smul_add, map_add, map_add, h, h', smul_add]
  | tmul q x => rw [TensorProduct.smul_tmul', valueAt_tmul, valueAt_tmul, smul_eq_mul, map_mul,
      mul_smul]

/-- The coordinates of a value are the values of the coordinates. -/
theorem repr_valueAt {n : Type*} (b : Basis n K L) (v : V) (m : FunctionRing K V ⊗[K] L) (i : n) :
    b.repr (valueAt v m) i = evalAt v ((b.baseChange (FunctionRing K V)).repr m i) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => simp only [map_add, Finsupp.add_apply, h, h']
  | tmul q x => simp [mul_comm]

/-- A polynomial map is determined by its values. -/
theorem ext_valueAt [FiniteDimensional K L] {m m' : FunctionRing K V ⊗[K] L}
    (h : ∀ v, valueAt v m = valueAt v m') : m = m' :=
  ((finBasis K L).baseChange _).ext_elem fun i ↦ ext_evalAt fun v ↦ by
    rw [← repr_valueAt, ← repr_valueAt, h]

/-- A polynomial map is determined by its values at general points. -/
theorem ext_valueAt_of_ne_zero [Infinite K] [FiniteDimensional K V] [FiniteDimensional K L]
    {m m' : FunctionRing K V ⊗[K] L} {D : FunctionRing K V} (hD : D ≠ 0)
    (h : ∀ v, D v ≠ 0 → valueAt v m = valueAt v m') : m = m' :=
  ((finBasis K L).baseChange _).ext_elem fun i ↦ mul_left_cancel₀ hD <| ext_evalAt fun v ↦ by
    rw [map_mul, map_mul, ← repr_valueAt, ← repr_valueAt]
    by_cases hv : D v = 0
    · rw [evalAt_apply, hv, zero_mul, zero_mul]
    · rw [h v hv]

/-- The values of an element of the tensor product are a polynomial map. -/
theorem isPolynomialMap_valueAt (m : FunctionRing K V ⊗[K] L) :
    IsPolynomialMap K fun v ↦ valueAt v m := by
  induction m using TensorProduct.induction_on with
  | zero => simpa using isPolynomialMap_const 0
  | add m m' h h' => simpa using h.add h'
  | tmul q x =>
    intro l
    convert (polynomialFunctions K V).smul_mem q.2 (l x) using 1
    exact funext fun v ↦ (map_smul l (evalAt v q) x).trans (mul_comm _ _)

/-- Every polynomial map is an element of the tensor product. -/
theorem exists_valueAt_eq [FiniteDimensional K L] {τ : V → L} (hτ : IsPolynomialMap K τ) :
    ∃ m : FunctionRing K V ⊗[K] L, ∀ v, valueAt v m = τ v := by
  let b := finBasis K L
  let c (i) : FunctionRing K V := ⟨_, hτ (b.coord i)⟩
  refine ⟨∑ i, c i ⊗ₜ b i, fun v ↦ ?_⟩
  rw [map_sum]
  exact b.sum_repr (τ v)

variable (L) in
/-- A derivation of an algebra on a tensor product with the algebra. -/
def derive (D : Derivation K R R) : R ⊗[K] L →ₗ[K] R ⊗[K] L := (D : R →ₗ[K] R).rTensor L

@[simp]
theorem derive_tmul (D : Derivation K R R) (p : R) (x : L) : derive L D (p ⊗ₜ x) = D p ⊗ₜ x := rfl

/-- The rule for multiples. -/
theorem derive_smul (D : Derivation K R R) (p : R) (m : R ⊗[K] L) :
    derive L D (p • m) = D p • m + p • derive L D m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' h h' => rw [smul_add, map_add, h, h', map_add, smul_add, smul_add]; abel
  | tmul q x =>
    rw [TensorProduct.smul_tmul', derive_tmul, derive_tmul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul, smul_eq_mul, D.leibniz, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, add_comm, mul_comm q]

end Module

variable [LieRing L] [LieAlgebra K L]

/-- The bracket of polynomial maps is that of the values. -/
@[simp]
theorem valueAt_lie (v : V) (m m' : FunctionRing K V ⊗[K] L) :
    valueAt v ⁅m, m'⁆ = ⁅valueAt v m, valueAt v m'⁆ := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n h h' => rw [add_lie, map_add, map_add, h, h', add_lie]
  | tmul p x =>
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | add m n h h' => rw [lie_add, map_add, map_add, h, h', lie_add]
    | tmul q y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, valueAt_tmul, valueAt_tmul, valueAt_tmul, map_mul,
        smul_lie, lie_smul, mul_smul]

/-- The rule for brackets. -/
theorem derive_lie (D : Derivation K R R) (m m' : R ⊗[K] L) :
    derive L D ⁅m, m'⁆ = ⁅derive L D m, m'⁆ + ⁅m, derive L D m'⁆ := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m n h h' => rw [add_lie, map_add, map_add, h, h', add_lie, add_lie]; abel
  | tmul p x =>
    induction m' using TensorProduct.induction_on with
    | zero => simp
    | add m n h h' => rw [lie_add, map_add, map_add, h, h', lie_add, lie_add]; abel
    | tmul q y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, derive_tmul, derive_tmul, derive_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
        ← TensorProduct.add_tmul, D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm q]

end StatementNotions
