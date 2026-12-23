/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Dimension and extension of the base field

Extending the base field does not change the Krull dimension of an algebra of finite type.

## Main results

* `Algebra.FiniteType.ringKrullDim_baseChange`
-/

open scoped TensorProduct

namespace Algebra.FiniteType

/-- Extending the base field of an algebra of finite type over a field does not change its Krull
dimension. -/
theorem ringKrullDim_baseChange (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
    (A : Type*) [CommRing A] [Algebra k A] [Nontrivial A] [Algebra.FiniteType k A] :
    ringKrullDim (K ⊗[k] A) = ringKrullDim A := by
  obtain ⟨s, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg k A
  rw [ringKrullDim_eq_of_integral_inj k g hg hgi]
  let G : K ⊗[k] MvPolynomial (Fin s) k →ₐ[K] K ⊗[k] A :=
    Algebra.TensorProduct.map (AlgHom.id K K) g
  let e := MvPolynomial.algebraTensorAlgEquiv (R := k) (σ := Fin s) (A := K)
  have hG : Function.Injective G :=
    Module.Flat.lTensor_preserves_injective_linearMap g.toLinearMap hg
  have hGi : G.toRingHom.IsIntegral := by
    intro x
    induction x with
    | zero => exact RingHom.isIntegralElem_zero _
    | add x y hx hy => exact RingHom.IsIntegralElem.add _ hx hy
    | tmul c a =>
      rw [show (c ⊗ₜ[k] a : K ⊗[k] A) = (c ⊗ₜ 1) * (1 ⊗ₜ a) by simp]
      refine RingHom.IsIntegralElem.mul _ ?_ ?_
      · rw [show (c ⊗ₜ[k] (1 : A)) = G (c ⊗ₜ 1) by simp [G]]
        exact RingHom.isIntegralElem_map _
      · have h := (hgi a).map (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom
        refine RingHom.IsIntegralElem.of_comp
          (f := (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom) ?_
        have hc : G.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom =
            (Algebra.TensorProduct.includeRight (R := k) (A := K)).toRingHom.comp g.toRingHom :=
          RingHom.ext fun p => by simp [G]
        rw [hc]
        exact h
  refine ringKrullDim_eq_of_integral_inj K (G.comp e.symm.toAlgHom) (hG.comp e.symm.injective) ?_
  exact (RingHom.isIntegral_of_surjective _ e.symm.surjective).trans _ _ hGi

end Algebra.FiniteType
