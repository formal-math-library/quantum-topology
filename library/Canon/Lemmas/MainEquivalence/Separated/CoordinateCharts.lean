/-
Charts of a curve with a coordinate over any field of characteristic zero.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Charts of a curve with a coordinate

Let `A` be an algebra over `k` with an étale coordinate.  Over every extension `K` of `k` the
algebra `K ⊗ A` is a Dedekind domain if it is a domain, and in characteristic zero the vector field
dual to the coordinate vanishes at no point of it.

## Main results

* `MainEquivalence.isDedekindDomain_of_formallyUnramified_polynomial`: Dedekind domains.
* `MainEquivalence.exists_mem_baseDerivation_notMem`: the vector field.
-/

noncomputable section

universe u

open Polynomial
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open StatementNotions.EtaleCohomology (isDedekindDomain_of_formallyUnramified)
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {A : Type u} [CommRing A]
  [Algebra k A] [Algebra.FiniteType k A]

/-- **The functions on a chart with an étale coordinate form a Dedekind domain** over every field
over which the chart is irreducible. -/
theorem isDedekindDomain_of_formallyUnramified_polynomial [Algebra k[X] A] [IsScalarTower k k[X] A]
    [Algebra.FormallyUnramified k[X] A] [IsDomain (K ⊗[k] A)] : IsDedekindDomain (K ⊗[k] A) := by
  let φ : K[X] →ₐ[K] K ⊗[k] A := aeval (1 ⊗ₜ algebraMap k[X] A X)
  let _ : Algebra K[X] (K ⊗[k] A) := φ.toRingHom.toAlgebra
  have : IsScalarTower K K[X] (K ⊗[k] A) := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.FiniteType K[X] (K ⊗[k] A) := .of_restrictScalars_finiteType K K[X] (K ⊗[k] A)
  have : Algebra.FormallyUnramified K[X] (K ⊗[k] A) := by
    refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI f g hfg => ?_
    let _ : Algebra k[X] B := ((algebraMap K[X] B).comp (mapRingHom (algebraMap k K))).toAlgebra
    have hc : ∀ (h : K ⊗[k] A →ₐ[K[X]] B) (p : k[X]), h (1 ⊗ₜ algebraMap k[X] A p) =
        algebraMap k[X] B p := fun h p => by
      have e : (1 ⊗ₜ algebraMap k[X] A p : K ⊗[k] A) =
          algebraMap K[X] (K ⊗[k] A) (p.map (algebraMap k K)) := by
        refine Eq.trans ?_ (aeval_map_algebraMap K _ p).symm
        refine Eq.trans ?_ (aeval_algHom_apply
          (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) _ p).symm
        rw [aeval_algebraMap_apply, aeval_X_left_apply]
        rfl
      rw [e, h.commutes]
      rfl
    let f' : A →ₐ[k[X]] B :=
      { f.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom with
        commutes' := hc f }
    let g' : A →ₐ[k[X]] B :=
      { g.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom with
        commutes' := hc g }
    have h : f' = g' := Algebra.FormallyUnramified.comp_injective I hI
      (AlgHom.ext fun a => DFunLike.congr_fun hfg (1 ⊗ₜ a))
    refine AlgHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c a =>
      have e : (c ⊗ₜ a : K ⊗[k] A) = algebraMap K[X] (K ⊗[k] A) (C c) * (1 ⊗ₜ a) := by
        rw [show algebraMap K[X] (K ⊗[k] A) (C c) = c ⊗ₜ 1 from aeval_C _ _]
        simp
      rw [e, map_mul, map_mul, f.commutes, g.commutes]
      exact congrArg _ (DFunLike.congr_fun h a)
  exact isDedekindDomain_of_formallyUnramified K[X] (K ⊗[k] A)

/-- **A vector field with a coordinate vanishes at no point**, over every field of characteristic
zero. -/
theorem exists_mem_baseDerivation_notMem [CharZero K] {D : Derivation k A A} {x : A} (hx : D x = 1)
    {m : Ideal (K ⊗[k] A)} (hm : m.IsMaximal) : ∃ t ∈ m, baseDerivation K D t ∉ m := by
  let _ : Field (K ⊗[k] A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (K ⊗[k] A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (K ⊗[k] A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  set c : K ⊗[k] A ⧸ m := Ideal.Quotient.mkₐ K m (1 ⊗ₜ x)
  have hc : IsIntegral K c := Algebra.IsIntegral.isIntegral c
  have hd : ∀ p : K[X], baseDerivation K D (aeval (1 ⊗ₜ x : K ⊗[k] A) p) =
      aeval (1 ⊗ₜ x : K ⊗[k] A) (derivative p) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow, baseDerivation_tmul, hx, ← Algebra.TensorProduct.one_def,
        show baseDerivation K D (algebraMap K (K ⊗[k] A) a) = a ⊗ₜ D 1 from rfl,
        D.map_one_eq_zero, TensorProduct.tmul_zero, map_mul, map_natCast]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
  refine ⟨aeval (1 ⊗ₜ x) (minpoly K c), Ideal.Quotient.eq_zero_iff_mem.1 ?_, fun h => ?_⟩
  · exact (aeval_algHom_apply (Ideal.Quotient.mkₐ K m) _ _).symm.trans (minpoly.aeval K c)
  · rw [hd] at h
    refine (minpoly.irreducible hc).separable.aeval_derivative_ne_zero (minpoly.aeval K c) ?_
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ K m) _ _).trans
      (Ideal.Quotient.eq_zero_iff_mem.2 h)

end MainEquivalence
