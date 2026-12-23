/-
Central elements act by scalars in an irreducible representation of an algebra.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Irreducible

/-!
# Central elements act by scalars in an irreducible representation

Schur's lemma for a finite-dimensional irreducible representation `ρ : B →ₐ[k] End V` of an
algebra `B` over an algebraically closed field `k` (irreducible as a representation of the
multiplicative monoid of `B`): every central element of `B` acts by a scalar.

## Main results

* `Representation.IsIrreducible.nontrivial_space`: an irreducible representation is not on the
  zero space.
* `Representation.exists_eq_smul_one_of_mem_center`: a central element acts by a scalar.
* `Representation.exists_algHom_eq_smul_one`: if a homomorphism of algebras `f : B' →ₐ[k] B` has
  central image, then `ρ (f x) = χ x • 1` for a homomorphism of algebras `χ : B' →ₐ[k] k`.
-/

namespace Representation

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-- An irreducible representation is not on the zero space. -/
theorem IsIrreducible.nontrivial_space {G : Type*} [Monoid G] (ρ : Representation k G V)
    (hρ : ρ.IsIrreducible) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  obtain ⟨a, b, hab⟩ := hρ.toNontrivial
  exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

variable [IsAlgClosed k] [FiniteDimensional k V] {B : Type*} [Ring B] [Algebra k B]

/-- **Schur's lemma**: in an irreducible finite-dimensional representation of an algebra over an
algebraically closed field, every central element acts by a scalar. -/
theorem exists_eq_smul_one_of_mem_center (ρ : B →ₐ[k] Module.End k V)
    (hρ : IsIrreducible (ρ : B →* Module.End k V)) {z : B} (hz : z ∈ Subalgebra.center k B) :
    ∃ c : k, ρ z = c • (1 : Module.End k V) := by
  have hz' : z ∈ Submonoid.center B := hz
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := (ρ : B →* Module.End k V))).2
      (IntertwiningMap.centralMul (ρ : B →* Module.End k V) z hz')
  refine ⟨c, ?_⟩
  have h := congrArg IntertwiningMap.toLinearMap hc
  rw [IntertwiningMap.algebraMap_apply] at h
  exact h.symm

/-- In an irreducible finite-dimensional representation `ρ` of an algebra `B` over an
algebraically closed field, a homomorphism of algebras `f` into `B` with central image acts
through a character: `ρ (f x) = χ x • 1` for a homomorphism of algebras `χ` to the field. -/
theorem exists_algHom_eq_smul_one {B' : Type*} [Ring B'] [Algebra k B']
    (ρ : B →ₐ[k] Module.End k V) (hρ : IsIrreducible (ρ : B →* Module.End k V))
    (f : B' →ₐ[k] B) (hcen : ∀ x, f x ∈ Subalgebra.center k B) :
    ∃ χ : B' →ₐ[k] k, ∀ x, ρ (f x) = χ x • (1 : Module.End k V) := by
  have hV : Nontrivial V := IsIrreducible.nontrivial_space _ hρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V, φ v = 1 := by
    have h := (Module.forall_dual_apply_eq_zero_iff k v).not.2 hv
    push Not at h
    obtain ⟨φ, hφ⟩ := h
    exact ⟨(φ v)⁻¹ • φ, by simp [hφ]⟩
  have hsc : ∀ x, ∃ c : k, ρ (f x) = c • (1 : Module.End k V) := fun x =>
    exists_eq_smul_one_of_mem_center ρ hρ (hcen x)
  let χ : B' →ₗ[k] k := φ ∘ₗ LinearMap.applyₗ v ∘ₗ (ρ.comp f).toLinearMap
  have hχ : ∀ x c, ρ (f x) = c • (1 : Module.End k V) → χ x = c := fun x c hc => by
    change φ (ρ (f x) v) = c
    rw [hc]
    simp [hφ]
  have hχ1 : χ 1 = 1 := hχ 1 1 (by simp)
  have hχm : ∀ x y, χ (x * y) = χ x * χ y := fun x y => by
    obtain ⟨c, hc⟩ := hsc x
    obtain ⟨d, hd⟩ := hsc y
    rw [hχ x c hc, hχ y d hd]
    refine hχ _ _ ?_
    rw [map_mul, map_mul, hc, hd, smul_mul_smul_comm, mul_one]
  refine ⟨AlgHom.ofLinearMap χ hχ1 hχm, fun x => ?_⟩
  obtain ⟨c, hc⟩ := hsc x
  rw [AlgHom.ofLinearMap_apply, hχ x c hc, hc]

end Representation
