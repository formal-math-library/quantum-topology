import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Adjoining an inseparable square root

For a field `k` of characteristic `2` and `a : k`, the algebra `k[Y]/(Y² - a)` becomes non-reduced
after base change to any extension of `k` in which `a` is a square. Over `k = F(t)` with `a = t`
the polynomial `Y² - t` is irreducible, so that `k[Y]/(Y² - t)` is a field: a reduced, finitely
generated `k`-algebra that is not geometrically reduced.
-/

open Polynomial TensorProduct

namespace InseparableSqrt

/-- The variable of a field of rational functions is not a square. -/
theorem ratFuncX_ne_sq (F : Type*) [Field F] (r : RatFunc F) : r ^ 2 ≠ RatFunc.X := by
  intro h
  have hint : IsIntegral F[X] r :=
    ⟨X ^ 2 - C X, monic_X_pow_sub_C _ two_ne_zero, by simp [h, RatFunc.algebraMap_X]⟩
  obtain ⟨q, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have h2 : q ^ 2 = X := IsFractionRing.injective F[X] (RatFunc F) (by
    simpa [RatFunc.algebraMap_X] using h)
  have := congrArg natDegree h2
  rw [natDegree_pow, natDegree_X] at this
  omega

/-- The polynomial `Y² - t` is irreducible over the field `F(t)` of rational functions. -/
theorem irreducible_X_sq_sub_C_ratFuncX (F : Type*) [Field F] :
    Irreducible (X ^ 2 - C (RatFunc.X : RatFunc F)) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b => ratFuncX_ne_sq F b

/-- The `F(t)`-algebra `F(t)[Y]/(Y² - t)` is reduced: it is a field. -/
theorem isReduced_adjoinRoot_X_sq_sub_C_ratFuncX (F : Type*) [Field F] :
    IsReduced (AdjoinRoot (X ^ 2 - C (RatFunc.X : RatFunc F))) :=
  haveI := Fact.mk (irreducible_X_sq_sub_C_ratFuncX F)
  inferInstance

/-- In characteristic `2`, if `a` has a square root `s` in an extension `K` of `k`, then
`K ⊗[k] k[Y]/(Y² - a)` is not reduced: `s ⊗ 1 - 1 ⊗ Y` is nonzero and squares to zero. -/
theorem not_isReduced_tensorProduct_adjoinRoot_sq {k K : Type*} [Field k] [CharP k 2] [Field K]
    [Algebra k K] (a : k) (s : K) (hs : s ^ 2 = algebraMap k K a) :
    ¬ IsReduced (K ⊗[k] AdjoinRoot (X ^ 2 - C a : k[X])) := by
  intro h
  have hf : (X ^ 2 - C a : k[X]).Monic := monic_X_pow_sub_C a two_ne_zero
  have hdeg : (X ^ 2 - C a : k[X]).natDegree = 2 := natDegree_X_pow_sub_C
  set f : k[X] := X ^ 2 - C a with hfdef
  have hroot : AdjoinRoot.root f ^ 2 = algebraMap k (AdjoinRoot f) a := by
    have := AdjoinRoot.eval₂_root f
    rw [hfdef] at this
    simpa [sub_eq_zero, AdjoinRoot.algebraMap_eq] using this
  have htwo : (2 : K ⊗[k] AdjoinRoot f) = 0 := by
    rw [← map_ofNat (algebraMap k (K ⊗[k] AdjoinRoot f)) 2, CharTwo.two_eq_zero, map_zero]
  have hz2 : (s ⊗ₜ[k] (1 : AdjoinRoot f) - 1 ⊗ₜ[k] AdjoinRoot.root f) ^ 2 = 0 := by
    have e1 : (s ⊗ₜ[k] (1 : AdjoinRoot f)) ^ 2 = a • (1 : K ⊗[k] AdjoinRoot f) := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, hs, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def]
    have e2 : ((1 : K) ⊗ₜ[k] AdjoinRoot.root f) ^ 2 = a • (1 : K ⊗[k] AdjoinRoot f) := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow, hroot, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def]
    rw [sub_sq, e1, e2, mul_assoc, htwo, zero_mul, sub_zero, ← add_smul,
      CharTwo.add_self_eq_zero, zero_smul]
  have hz : s ⊗ₜ[k] (1 : AdjoinRoot f) - 1 ⊗ₜ[k] AdjoinRoot.root f ≠ 0 := by
    intro h0
    let pb := AdjoinRoot.powerBasis' hf
    let i0 : Fin pb.dim := ⟨0, by show 0 < f.natDegree; omega⟩
    let i1 : Fin pb.dim := ⟨1, by show 1 < f.natDegree; omega⟩
    have hb0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow]; simp [i0]
    have hb1 : pb.basis i1 = AdjoinRoot.root f := by
      rw [pb.basis_eq_pow]; simp [i1, pb, AdjoinRoot.powerBasis'_gen]
    have hφ0 : pb.basis.coord i1 1 = 0 := by
      rw [← hb0, Module.Basis.coord_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_of_ne (by simp [i0, i1, Fin.ext_iff])
    have hφ1 : pb.basis.coord i1 (AdjoinRoot.root f) = 1 := by
      rw [← hb1, Module.Basis.coord_apply, Module.Basis.repr_self]
      exact Finsupp.single_eq_same
    have := congrArg (fun w => TensorProduct.rid k K (LinearMap.lTensor K (pb.basis.coord i1) w)) h0
    simp [hφ0, hφ1] at this
  exact hz (h.eq_zero _ ⟨2, hz2⟩)

end InseparableSqrt
