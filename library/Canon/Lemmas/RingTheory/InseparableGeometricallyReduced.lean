import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-!
# A purely inseparable extension is not geometrically reduced

Over a field `k` of characteristic `p`, the algebra `k[x] / (x ^ p - a)` is never geometrically
reduced: over the algebraic closure, `a` has a `p`th root `b`, and `b ⊗ 1 - 1 ⊗ x` is a nonzero
element whose `p`th power vanishes.  When `a` is not a `p`th power in `k` this algebra is a field,
so that reduced algebras need not be geometrically reduced.  The rational function `X` over
`𝔽₂` is not a square, which gives the example `𝔽₂(X)[x] / (x ^ 2 - X)`.

## Main results

* `AdjoinRoot.not_isGeometricallyReduced_X_pow_sub_C`: `k[x] / (x ^ p - a)` is not geometrically
  reduced in characteristic `p`.
* `RatFunc.X_ne_sq`: `X` is not a square in a field of rational functions.
* `RatFunc.irreducible_X_sq_sub_C_X`: `x ^ 2 - X` is irreducible over `K(X)`.
-/

open Polynomial TensorProduct

namespace AdjoinRoot

variable {k : Type*} [Field k]

/-- In characteristic `p`, the algebra `k[x] / (x ^ p - a)` is not geometrically reduced. -/
theorem not_isGeometricallyReduced_X_pow_sub_C (p : ℕ) [hp : Fact p.Prime] [CharP k p] (a : k) :
    ¬ Algebra.IsGeometricallyReduced k (AdjoinRoot (X ^ p - C a : k[X])) := by
  intro h
  have hred := (Algebra.isGeometricallyReduced_field_iff k _).1 h
  have hmonic : (X ^ p - C a : k[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hdeg : (X ^ p - C a : k[X]).natDegree = p := natDegree_X_pow_sub_C
  -- the coordinate of `x` in the basis `1, x, …, x ^ (p - 1)`
  let pb := powerBasis' hmonic
  have hdim : pb.dim = p := hdeg
  let i0 : Fin pb.dim := ⟨0, by rw [hdim]; exact hp.out.pos⟩
  let i1 : Fin pb.dim := ⟨1, by rw [hdim]; exact hp.out.one_lt⟩
  let φ : AdjoinRoot (X ^ p - C a : k[X]) →ₗ[k] k := pb.basis.coord i1
  have h01 : i0 ≠ i1 := fun h01 ↦ zero_ne_one (congrArg Fin.val h01)
  have hφ1 : φ 1 = 0 := by
    have h1 : (1 : AdjoinRoot (X ^ p - C a : k[X])) = pb.basis i0 := by
      rw [pb.basis_eq_pow]
      exact (pow_zero _).symm
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg h01]
  have hφx : φ (root (X ^ p - C a : k[X])) = 1 := by
    have h1 : root (X ^ p - C a : k[X]) = pb.basis i1 := by
      rw [pb.basis_eq_pow]
      exact (pow_one _).symm
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  -- a `p`th root of `a` in the algebraic closure
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (AlgebraicClosure k) a)
    hp.out.pos
  let z : AlgebraicClosure k ⊗[k] AdjoinRoot (X ^ p - C a : k[X]) :=
    b ⊗ₜ 1 - 1 ⊗ₜ root (X ^ p - C a : k[X])
  have hz : z ≠ 0 := by
    intro hz0
    have h1 := congrArg (fun t ↦ TensorProduct.rid k (AlgebraicClosure k)
      (LinearMap.lTensor (AlgebraicClosure k) φ t)) hz0
    simp only [z, map_sub, LinearMap.lTensor_tmul, hφ1, hφx, TensorProduct.tmul_zero, map_zero,
      zero_sub] at h1
    rw [map_neg, TensorProduct.rid_tmul, one_smul, neg_eq_zero] at h1
    exact one_ne_zero h1
  have : Nontrivial (AlgebraicClosure k ⊗[k] AdjoinRoot (X ^ p - C a : k[X])) := ⟨⟨z, 0, hz⟩⟩
  have : CharP (AlgebraicClosure k ⊗[k] AdjoinRoot (X ^ p - C a : k[X])) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  have hroot : root (X ^ p - C a : k[X]) ^ p = of (X ^ p - C a : k[X]) a := by
    have h1 := eval₂_root (X ^ p - C a : k[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h1
    exact h1
  have hzp : z ^ p = 0 := by
    simp only [z]
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      one_pow, hb, hroot, sub_eq_zero]
    have h1 : of (X ^ p - C a : k[X]) a = algebraMap k _ a := rfl
    rw [h1, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  exact hz (IsReduced.eq_zero z ⟨p, hzp⟩)

end AdjoinRoot

namespace RatFunc

variable (K : Type*) [Field K]

/-- The rational function `X` is not a square: squares have even degree. -/
theorem X_ne_sq (f : RatFunc K) : f ^ 2 ≠ X := by
  intro h
  have hf : f ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have h1 := congrArg intDegree h
  rw [pow_two, intDegree_mul hf hf, intDegree_X] at h1
  omega

/-- The polynomial `x ^ 2 - X` is irreducible over the field of rational functions `K(X)`. -/
theorem irreducible_X_sq_sub_C_X :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (X : RatFunc K) : (RatFunc K)[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two (X_ne_sq K)

end RatFunc
