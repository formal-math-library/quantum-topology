import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The fields of commutative vertex algebras

Two families of vertex operators on an algebra, with no vertex algebra structure involved:

* `VertexOperator.mulField R S a`, the field `a ·` with the single mode `a₍₋₁₎`, on any
  algebra `S`;
* `VertexOperator.derivField R a` on `R[X]`, the field `(e^{z ∂} a) ·` of the differential
  algebra `(R[X], ∂ = d/dX)`, written with Hasse derivatives so that no division is needed;

and the degree pieces `Polynomial.degreePiece R n` of `R[X]` indexed by `ℤ`.
-/

open VertexOperator

noncomputable section

namespace VertexOperator

variable {R : Type*} [CommRing R]

/-- A vertex operator is determined by its modes. -/
theorem ext_ncoeff {V : Type*} [AddCommGroup V] [Module R V] {F G : VertexOperator R V}
    (h : ∀ n : ℤ, F[[n]] = G[[n]]) : F = G := by
  apply HVertexOperator.coeff_inj
  funext k
  have := h (-k - 1)
  rwa [ncoeff_apply, ncoeff_apply, neg_sub, Int.sub_neg, add_sub_cancel_left] at this

section MulField

variable (R) (S : Type*) [Ring S] [Algebra R S]

/-- The modes of a field with the single mode `a₍₋₁₎` are bounded below. -/
theorem mulCoeff_bddBelow (a x : S) : BddBelow (Function.support fun k : ℤ =>
    (if k = 0 then LinearMap.mulLeft R a else 0 : Module.End R S) x) := by
  refine ⟨0, fun k hk => ?_⟩
  by_contra h
  exact hk (by simp [show k ≠ 0 by omega])

/-- The field `Y(a, z) = a ·` of an algebra: left multiplication by `a`, with no `z`. -/
def mulField (a : S) : VertexOperator R S :=
  VertexOperator.of_coeff (fun k => if k = 0 then LinearMap.mulLeft R a else 0)
    (mulCoeff_bddBelow R S a)

/-- The modes of the multiplication field: `a₍ₙ₎ = δ_{n,-1} (a ·)`. -/
theorem mulField_ncoeff (a : S) (n : ℤ) :
    (mulField R S a)[[n]] = if n = -1 then LinearMap.mulLeft R a else 0 := by
  rw [mulField, ncoeff_of_coeff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- The map `a ↦ (a ·)` into fields is linear. -/
def mulFieldₗ : S →ₗ[R] VertexOperator R S where
  toFun := mulField R S
  map_add' a b := ext_ncoeff fun n => by
    rw [map_add, Pi.add_apply, mulField_ncoeff, mulField_ncoeff, mulField_ncoeff]
    split_ifs
    · ext x; simp [add_mul]
    · simp
  map_smul' r a := ext_ncoeff fun n => by
    rw [map_smul, Pi.smul_apply, mulField_ncoeff, mulField_ncoeff]
    split_ifs
    · ext x; simp
    · simp

end MulField

section DerivField

open Polynomial

variable (R)

/-- The modes of `(e^{z ∂} a) ·` are bounded below. -/
theorem derivCoeff_bddBelow (a x : R[X]) : BddBelow (Function.support fun j : ℤ =>
    (if 0 ≤ j then LinearMap.mulLeft R (hasseDeriv j.toNat a) else 0 : Module.End R R[X]) x) := by
  refine ⟨0, fun j hj => ?_⟩
  by_contra h
  exact hj (by simp [show ¬ 0 ≤ j by omega])

/-- The field `Y(a, z) = (e^{z ∂} a) · = ∑ₖ (∂ᵏ a / k!) zᵏ ·` of the differential algebra
`(R[X], ∂ = d/dX)`; the divided power `∂ᵏ / k!` is the Hasse derivative. -/
def derivField (a : R[X]) : VertexOperator R R[X] :=
  VertexOperator.of_coeff
    (fun j => if 0 ≤ j then LinearMap.mulLeft R (hasseDeriv j.toNat a) else 0)
    (derivCoeff_bddBelow R a)

/-- The modes of `(e^{z ∂} a) ·`: `a₍₋ₖ₋₁₎ = (∂ᵏ a / k!) ·`, and `a₍ₙ₎ = 0` for `n ≥ 0`. -/
theorem derivField_ncoeff (a : R[X]) (n : ℤ) : (derivField R a)[[n]] =
    if n ≤ -1 then LinearMap.mulLeft R (hasseDeriv (-n - 1).toNat a) else 0 := by
  rw [derivField, ncoeff_of_coeff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- The map `a ↦ (e^{z ∂} a) ·` into fields is linear. -/
def derivFieldₗ : R[X] →ₗ[R] VertexOperator R R[X] where
  toFun := derivField R
  map_add' a b := ext_ncoeff fun n => by
    rw [map_add, Pi.add_apply, derivField_ncoeff, derivField_ncoeff, derivField_ncoeff]
    split_ifs
    · refine LinearMap.ext fun x => ?_; simp [add_mul]
    · simp
  map_smul' r a := ext_ncoeff fun n => by
    rw [map_smul, Pi.smul_apply, derivField_ncoeff, derivField_ncoeff]
    split_ifs
    · refine LinearMap.ext fun x => ?_; simp
    · simp

end DerivField

end VertexOperator

namespace Polynomial

variable (R : Type*) [CommRing R]

/-- `∂ (∂ᵏ a / k!) = (k + 1) (∂ᵏ⁺¹ a / (k + 1)!)` for Hasse derivatives. -/
theorem derivative_hasseDeriv (k : ℕ) (a : R[X]) :
    derivative (hasseDeriv k a) = (k + 1) • hasseDeriv (k + 1) a := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := R) 1 k) a
  rw [LinearMap.comp_apply, hasseDeriv_one', LinearMap.smul_apply, add_comm 1 k,
    Nat.choose_one_right] at h
  exact h

/-- The degree pieces of `R[X]`, indexed by `ℤ`: the monomials `c Xⁿ` in degree `n ≥ 0`, and
`0` in negative degrees. -/
def degreePiece (n : ℤ) : Submodule R R[X] where
  carrier := {p | ∀ k : ℕ, (k : ℤ) ≠ n → p.coeff k = 0}
  add_mem' hp hq k hk := by rw [coeff_add, hp k hk, hq k hk, add_zero]
  zero_mem' k _ := coeff_zero k
  smul_mem' r p hp k hk := by rw [coeff_smul, hp k hk, smul_zero]

/-- `Xᵏ` has degree `k`. -/
theorem X_pow_mem_degreePiece (k : ℕ) : (X : R[X]) ^ k ∈ degreePiece R k := fun j hj => by
  rw [coeff_X_pow, if_neg (by rintro rfl; exact hj rfl)]

/-- The product of pieces of degrees `m` and `n` lies in degree `m + n`. -/
theorem mul_mem_degreePiece {m n : ℤ} {a b : R[X]} (ha : a ∈ degreePiece R m)
    (hb : b ∈ degreePiece R n) : a * b ∈ degreePiece R (m + n) := fun j hj => by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases hi : (x.1 : ℤ) = m
  · rw [hb x.2 (fun h2 => hj (by rw [← hx]; push_cast; rw [hi, h2])), mul_zero]
  · rw [ha x.1 hi, zero_mul]

end Polynomial
