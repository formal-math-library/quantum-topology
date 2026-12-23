/-
The integral form of a quantum group of finite type is free over the Laurent polynomials.
-/
import Canon.Lemmas.QuantumGroup.IntegralFree.Triangular
import Canon.Lemmas.QuantumGroup.IntegralFree.Parts
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Mathlib.RingTheory.Flat.Basic

/-!
# Lusztig's integral form is free

For a Cartan datum of finite type and every lattice datum `R`, Lusztig's integral form
`U_A = Uq.lusztigForm ℤ ℚ R` of the generic quantum group is a free module over
`A = ℤ[q, q⁻¹]` (`Uq.free_lusztigForm`).  More precisely there is a family of elements of the
quantum group that is linearly independent over `ℚ(q)` and whose `A`-span is `U_A`
(`Uq.exists_linearIndependent_span_eq_lusztigForm`): the products `x h y` of the PBW monomials
`x` in the divided powers of the root vectors of `U⁻`, the elements
`h = K_c ∏ i, K_i^(δ i) [K_i; 0 choose t i]` of the Cartan part, and the PBW monomials `y` of
`U⁺`.

The family spans `U_A` by the triangular decomposition `U_A = U_A⁻ U_A⁰ U_A⁺` of the integral
form and the integral PBW theorem for `U_A^±`; it is linearly independent by the triangular
decomposition `U⁻ ⊗ U⁰ ⊗ U⁺ ≃ U` of the quantum group over the field.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {Λ : Type v} [AddCommGroup Λ]

section Field

variable {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- Products `x h y` of members of three linearly independent families, in the negative part,
the Cartan part and the positive part of the quantum group, are linearly independent. -/
theorem linearIndependent_mul_mul {ι κ ν : Type*} {x : ι → Uq k q R} {h : κ → Uq k q R}
    {y : ν → Uq k q R} (hx : LinearIndependent k x) (hh : LinearIndependent k h)
    (hy : LinearIndependent k y)
    (hxm : ∀ i, x i ∈ Algebra.adjoin k (Set.range (F k q R)))
    (hhm : ∀ i, h i ∈ Algebra.adjoin k (Set.range (K k q R)))
    (hym : ∀ i, y i ∈ Algebra.adjoin k (Set.range (E k q R))) :
    LinearIndependent k fun p : (ι × κ) × ν => x p.1.1 * h p.1.2 * y p.2 := by
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv k q R
  have hx' : LinearIndependent k fun i => (⟨x i, hxm i⟩ : Algebra.adjoin k (Set.range (F k q R))) :=
    LinearIndependent.of_comp (Algebra.adjoin k (Set.range (F k q R))).val.toLinearMap hx
  have hh' : LinearIndependent k fun i => (⟨h i, hhm i⟩ : Algebra.adjoin k (Set.range (K k q R))) :=
    LinearIndependent.of_comp (Algebra.adjoin k (Set.range (K k q R))).val.toLinearMap hh
  have hy' : LinearIndependent k fun i => (⟨y i, hym i⟩ : Algebra.adjoin k (Set.range (E k q R))) :=
    LinearIndependent.of_comp (Algebra.adjoin k (Set.range (E k q R))).val.toLinearMap hy
  have h1 := ((hx'.tmul_of_flat_left hh').tmul_of_flat_left hy').map_injOn φ.toLinearMap
    φ.injective.injOn
  have e : (fun p : (ι × κ) × ν => x p.1.1 * h p.1.2 * y p.2) = ⇑φ.toLinearMap ∘
      fun p : (ι × κ) × ν =>
        ((⟨x p.1.1, hxm p.1.1⟩ : Algebra.adjoin k (Set.range (F k q R))) ⊗ₜ[k]
          (⟨h p.1.2, hhm p.1.2⟩ : Algebra.adjoin k (Set.range (K k q R)))) ⊗ₜ[k]
          (⟨y p.2, hym p.2⟩ : Algebra.adjoin k (Set.range (E k q R))) :=
    funext fun p => (hφ ⟨x p.1.1, hxm p.1.1⟩ ⟨h p.1.2, hhm p.1.2⟩ ⟨y p.2, hym p.2⟩).symm
  rw [e]
  exact h1

end Field

section Generic

variable [Fintype I] {C : CartanDatum I}

/-- The generic parameter is not a root of unity. -/
theorem genericParameter_pow_ne_one (n : ℕ) (hn : n ≠ 0) : genericParameter ℚ ^ n ≠ 1 := by
  have h := pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl one_ne_zero n hn
  rwa [pow_one] at h

/-- **A basis of Lusztig's integral form.**  For a Cartan datum of finite type there is a family
of elements of the generic quantum group that is linearly independent over `ℚ(q)` and whose span
over `ℤ[q, q⁻¹]` is Lusztig's integral form. -/
theorem exists_linearIndependent_span_eq_lusztigForm (hC : C.IsFiniteType) (R : LatticeDatum C Λ) :
    ∃ (ι : Type (max u v)) (b : ι → Uq (RatFunc ℚ) (genericParameter ℚ) R),
      LinearIndependent (RatFunc ℚ) b ∧
        Subalgebra.toSubmodule (lusztigForm ℤ ℚ R) =
          Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hq := genericParameter_pow_ne_one
  have hqA := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hqA' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hF := lift_F_eq_zero_iff (RatFunc ℚ) (genericParameter ℚ) R
  have hE := lift_E_eq_zero_iff (RatFunc ℚ) (genericParameter ℚ) R
  set x : LusztigAlgebraB.pbwMonomials C w → Uq (RatFunc ℚ) (genericParameter ℚ) R := fun p =>
    LusztigAlgebraB.liftOfSerre hC (F (RatFunc ℚ) (genericParameter ℚ) R) hF
      (p : LusztigAlgebraB C) with hx
  set y : LusztigAlgebraB.pbwMonomials C w → Uq (RatFunc ℚ) (genericParameter ℚ) R := fun p =>
    LusztigAlgebraB.liftOfSerre hC (E (RatFunc ℚ) (genericParameter ℚ) R) hE
      (p : LusztigAlgebraB C) with hy
  have hxs := LusztigAlgebraB.span_liftOfSerre_pbwMonomials hC _ hF hw
  have hys := LusztigAlgebraB.span_liftOfSerre_pbwMonomials hC _ hE hw
  have hhs := span_field_cartanFamily (genericParameter ℚ) R hq
  refine ⟨_, fun p : (LusztigAlgebraB.pbwMonomials C w ×
      ((Λ ⧸ (KBinomial.rootHom R.root).range) × (I → Bool) × (I → ℕ))) ×
      LusztigAlgebraB.pbwMonomials C w =>
      x p.1.1 * cartanFamily (RatFunc ℚ) (genericParameter ℚ) R p.1.2 * y p.2, ?_, ?_⟩
  · refine linearIndependent_mul_mul (genericParameter ℚ) R
      (LusztigAlgebraB.linearIndependent_liftOfSerre_pbwMonomials hC _ hF hw)
      (linearIndependent_cartanFamily (genericParameter ℚ) R two_ne_zero hq hC)
      (LusztigAlgebraB.linearIndependent_liftOfSerre_pbwMonomials hC _ hE hw)
      (fun p => ?_) (fun c => ?_) (fun p => ?_)
    · rw [← Subalgebra.mem_toSubmodule, ← hxs]
      exact Submodule.subset_span ⟨p, rfl⟩
    · rw [← Subalgebra.mem_toSubmodule, ← hhs]
      exact Submodule.subset_span ⟨c, rfl⟩
    · rw [← Subalgebra.mem_toSubmodule, ← hys]
      exact Submodule.subset_span ⟨p, rfl⟩
  · have hr : (Set.range fun p : (LusztigAlgebraB.pbwMonomials C w ×
        ((Λ ⧸ (KBinomial.rootHom R.root).range) × (I → Bool) × (I → ℕ))) ×
        LusztigAlgebraB.pbwMonomials C w =>
        x p.1.1 * cartanFamily (RatFunc ℚ) (genericParameter ℚ) R p.1.2 * y p.2) =
        Set.range x * Set.range (cartanFamily (RatFunc ℚ) (genericParameter ℚ) R) *
          Set.range y := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact Set.mul_mem_mul (Set.mul_mem_mul ⟨p.1.1, rfl⟩ ⟨p.1.2, rfl⟩) ⟨p.2, rfl⟩
      · rintro ⟨_, ⟨_, ⟨p, rfl⟩, _, ⟨c, rfl⟩, rfl⟩, _, ⟨p', rfl⟩, rfl⟩
        exact ⟨((p, c), p'), rfl⟩
    rw [hr, ← Submodule.span_mul_span, ← Submodule.span_mul_span,
      toSubmodule_lusztigFormOver (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ) hq hqA hqA']
    congr 1
    · congr 1
      · exact (LusztigAlgebraB.span_laurent_liftOfSerre_pbwMonomials hC _ hF hw).symm
      · exact (span_cartanFamily (genericParameter ℚ) R hq hqA hqA').symm
    · exact (LusztigAlgebraB.span_laurent_liftOfSerre_pbwMonomials hC _ hE hw).symm

/-- **Lusztig's integral form is free.**  For a Cartan datum of finite type and every lattice
datum, Lusztig's integral form of the generic quantum group is a free module over the ring
`ℤ[q, q⁻¹]` of Laurent polynomials. -/
theorem free_lusztigForm (hC : C.IsFiniteType) (R : LatticeDatum C Λ) :
    Module.Free (laurentSubalgebra ℤ ℚ) (lusztigForm ℤ ℚ R) := by
  obtain ⟨ι, b, hb, hspan⟩ := exists_linearIndependent_span_eq_lusztigForm hC R
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) R) :=
    isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) R
  have hbA : LinearIndependent (laurentSubalgebra ℤ ℚ) b :=
    LinearIndependent.restrict_scalars' (laurentSubalgebra ℤ ℚ) hb
  have e : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range b) ≃ₗ[laurentSubalgebra ℤ ℚ]
      lusztigForm ℤ ℚ R :=
    (LinearEquiv.ofEq _ _ hspan.symm).trans (Subalgebra.toSubmoduleEquiv _)
  exact Module.Free.of_equiv' (Module.Free.of_basis (Module.Basis.span hbA)) e

end Generic

end Uq

end QuantumGroup
