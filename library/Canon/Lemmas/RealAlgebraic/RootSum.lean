/-
A polynomial vanishing at the sums of two roots of a monic polynomial.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Sums of two roots

The matrix of multiplication by the variable modulo a monic polynomial has the roots as
eigenvalues, so the characteristic polynomial of its Kronecker sum with itself vanishes at the sums
of two roots.  Twice the real part of a root of a real polynomial is such a sum.

## Main results

* `RealAlgebraic.exists_rootSum_polynomial`.
-/

open Polynomial Matrix

namespace RealAlgebraic

/-- **Sums of two roots.**  For a monic polynomial there is a monic one which, at every
specialisation of the coefficients, vanishes at the sums of two roots of the given one. -/
theorem exists_rootSum_polynomial {S : Type*} [CommRing S] {P : S[X]} (hP : P.Monic) :
    ∃ M : S[X], M.Monic ∧ ∀ (f : S →+* ℂ) (r r' : ℂ), (P.map f).IsRoot r → (P.map f).IsRoot r' →
      (M.map f).IsRoot (r + r') := by
  classical
  set A : Matrix (Fin P.natDegree) (Fin P.natDegree) S :=
    Matrix.of fun i j => ((X ^ ((i : ℕ) + 1)) %ₘ P).coeff j with hA
  refine ⟨(kroneckerMap (· * ·) A 1 + kroneckerMap (· * ·) 1 A).charpoly,
    Matrix.charpoly_monic _, fun f r r' hr hr' => ?_⟩
  have hpos : 0 < P.natDegree := by
    by_contra h
    have h1 : P = 1 := hP.natDegree_eq_zero.1 (by omega)
    simp [h1] at hr
  have : Nontrivial S := f.domain_nontrivial
  have hv : ∀ z, (P.map f).IsRoot z →
      A.map f *ᵥ (fun j : Fin P.natDegree => z ^ (j : ℕ)) =
        z • fun j : Fin P.natDegree => z ^ (j : ℕ) := fun z hz => funext fun i => by
    have h1 : (((X ^ ((i : ℕ) + 1)) %ₘ P).map f).eval z = z ^ ((i : ℕ) + 1) := by
      rw [map_modByMonic f hP, Polynomial.map_pow, map_X]
      conv_rhs => rw [← eval_X (x := z), ← eval_pow,
        ← modByMonic_add_div ((X : ℂ[X]) ^ ((i : ℕ) + 1)) (P.map f)]
      simp [hz.eq_zero]
    rw [eval_eq_sum_range' (n := P.natDegree) (lt_of_le_of_lt natDegree_map_le ?_),
      Finset.sum_range] at h1
    · rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← h1]
      simp [Matrix.mulVec, dotProduct, hA, coeff_map]
    · exact natDegree_modByMonic_lt _ hP fun h => by simp [h] at hpos
  rw [IsRoot.def, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => r ^ (i.1 : ℕ) * r' ^ (i.2 : ℕ), fun h => ?_, ?_⟩
  · simpa using congrFun h (⟨0, hpos⟩, ⟨0, hpos⟩)
  · funext i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    have h1 := congrFun (hv r hr) i.1
    have h2 := congrFun (hv r' hr') i.2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, kroneckerMap_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, ite_mul, zero_mul, map_add,
      Matrix.one_apply, apply_ite f, map_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, add_mul, Finset.sum_add_distrib,
      Fintype.sum_prod_type, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
    have h3 : ∑ x, f (A i.2 x) * (r ^ (i.1 : ℕ) * r' ^ (x : ℕ)) =
        r ^ (i.1 : ℕ) * (r' * r' ^ (i.2 : ℕ)) := by
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [← mul_assoc, ← Finset.sum_mul, h1] at h3 ⊢
    rw [h3]
    ring

end RealAlgebraic
