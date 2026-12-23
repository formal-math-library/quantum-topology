/-
The action of the restricted quantum group on the specialization of a module over Lusztig's form.
-/
import Canon.Lemmas.Tilting.Ribbon.Specialization
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The action on a specialization

Let `U_A'` be Lusztig's form of the generic quantum group of the root lattice datum over
`A' = ℚ[q, q⁻¹]`, `ζ` a unit of a commutative `ℚ`-algebra `B` and `N` a module over `U_A'`.  The
specialization `B ⊗_A' N` is a module over the restricted quantum group at `ζ`; its elements
`c ⊗ x` are `Tilting.Specialization.mk C B ζ N c x`.

* `Tilting.Specialization.mk_add`, `mk_zero`, `zero_mk`, `mk_sum`, `smul_mk`,
  `mk_algebraMap_smul`, `induction_on`: the elements `c ⊗ x` are additive in the second
  argument, scalars of `B` act on the first one, scalars of `A'` pass through the tensor sign,
  and the `c ⊗ x` generate.
* `Tilting.Specialization.action_tmul_mk`, `ofLusztigForm_smul_mk`: the action of `b ⊗ u`,
  `u` in the form over `ℤ[q, q⁻¹]`.
* `Tilting.Specialization.basis`: the basis `1 ⊗ e j` of the specialization of a module with a
  basis `e` over `A'`.
-/

namespace Tilting

open QuantumGroup TensorProduct

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

namespace Specialization

variable (N : Type*) [AddCommGroup N] [Module (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) N]

theorem mk_add (c : B) (x y : N) :
    mk C B ζ N c (x + y) = mk C B ζ N c x + mk C B ζ N c y := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact TensorProduct.tmul_add _ _ _

@[simp]
theorem mk_zero (c : B) : mk C B ζ N c 0 = 0 := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact TensorProduct.tmul_zero _ _

@[simp]
theorem zero_mk (x : N) : mk C B ζ N 0 x = 0 := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact TensorProduct.zero_tmul _ _

theorem mk_sum {ι : Type*} (s : Finset ι) (c : B) (x : ι → N) :
    mk C B ζ N c (∑ i ∈ s, x i) = ∑ i ∈ s, mk C B ζ N c (x i) := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact TensorProduct.tmul_sum _ _ _

/-- Scalars of `B` act on the first factor: `b • (c ⊗ x) = b c ⊗ x`. -/
theorem smul_mk (b c : B) (x : N) : b • mk C B ζ N c x = mk C B ζ N (b * c) x := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact TensorProduct.smul_tmul' _ _ _

/-- Scalars of `A' = ℚ[q, q⁻¹]` pass through the tensor sign with `q ↦ ζ`:
`c ⊗ a x = a(ζ) c ⊗ x`. -/
theorem mk_algebraMap_smul (a : laurentSubalgebra ℚ ℚ) (c : B) (x : N) :
    letI := fieldSpecializationAlgebra ℚ B ζ
    mk C B ζ N c (algebraMap (laurentSubalgebra ℚ ℚ)
        (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) a • x) =
      mk C B ζ N (algebraMap (laurentSubalgebra ℚ ℚ) B a * c) x := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  change c ⊗ₜ[laurentSubalgebra ℚ ℚ] (a • x) = (algebraMap _ B a * c) ⊗ₜ[laurentSubalgebra ℚ ℚ] x
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]

variable {N} in
/-- Induction on the elements of a specialization: the `c ⊗ x` generate it additively. -/
theorem induction_on {motive : Specialization C B ζ N → Prop} (z : Specialization C B ζ N)
    (zero : motive 0) (mk : ∀ c x, motive (mk C B ζ N c x))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact TensorProduct.induction_on (R := laurentSubalgebra ℚ ℚ) z zero mk add

/-- The restricted quantum group acts on a specialization through
`Tilting.Specialization.action`. -/
theorem smul_eq_action (u : RestrictedUq (RootDatum.rootLattice C) B ζ)
    (z : Specialization C B ζ N) : u • z = action C B ζ N u z :=
  rfl

/-- The action of `b ⊗ u`, for `u` in Lusztig's form over `ℤ[q, q⁻¹]`, on a specialization:
it sends `c ⊗ x` to `b c ⊗ u x`. -/
theorem action_tmul_mk (b : B) (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (c : B)
    (x : N) :
    letI := specializationAlgebra B ζ
    action C B ζ N (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u) (mk C B ζ N c x) =
      mk C B ζ N (b * c)
        ((⟨u.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) u.2⟩ :
          Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) • x) := by
  let _ := specializationAlgebra B ζ
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  have : IsScalarTower (laurentSubalgebra ℚ ℚ)
      (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) N :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  change baseChangeAction (laurentSubalgebra ℚ ℚ) B
    (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) N
    (RestrictedUq.rationalEquiv (RootDatum.rootLattice C) B ζ (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u))
    (c ⊗ₜ[laurentSubalgebra ℚ ℚ] x) = _
  rw [RestrictedUq.rationalEquiv_tmul, baseChangeAction_tmul]
  rfl

variable {B ζ N} in
/-- The image `1 ⊗ u` in the restricted quantum group of an element `u` of Lusztig's form over
`ℤ[q, q⁻¹]` sends `c ⊗ x` to `c ⊗ u x`. -/
theorem ofLusztigForm_smul_mk (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (c : B)
    (x : N) :
    RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u • Specialization.mk C B ζ N c x =
      Specialization.mk C B ζ N c
        ((⟨u.1, Uq.lusztigForm_le_of_algebra ℤ ℚ (RootDatum.rootLattice C) u.2⟩ :
          Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) • x) := by
  have h := action_tmul_mk C B ζ N 1 u c x
  rw [one_mul] at h
  exact h

section Basis

variable {N} {J : Type*}

/-- The basis of the specialization of a module with a basis `e` over `A' = ℚ[q, q⁻¹]`: the
vectors `1 ⊗ e j`. -/
noncomputable def basis
    (e : letI := lusztigFormLaurentModule C N
      Module.Basis J (laurentSubalgebra ℚ ℚ) N) :
    Module.Basis J B (Specialization C B ζ N) :=
  letI := fieldSpecializationAlgebra ℚ B ζ
  letI := lusztigFormLaurentModule C N
  Module.Basis.baseChange B e

theorem basis_apply
    (e : letI := lusztigFormLaurentModule C N
      Module.Basis J (laurentSubalgebra ℚ ℚ) N) (j : J) :
    basis C B ζ e j = mk C B ζ N 1 (e j) := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ := lusztigFormLaurentModule C N
  exact Module.Basis.baseChange_apply B e j

end Basis

end Specialization

end Tilting
