/-
Krull–Schmidt decompositions of finitely generated graded modules over the zigzag algebra.
-/
import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Canon.Lemmas.CategoryTheory.KrullSchmidt.NilIdeal
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Zigzag.Modules

/-!
# The Krull–Schmidt theorem for graded modules over the zigzag algebra

The homomorphisms between finitely generated graded modules over `A_m` form finite-dimensional
spaces and idempotents split, so every module is a finite direct sum of modules with local
endomorphism rings, and the summands are unique up to order and isomorphism.

## Main results

* `ZigzagAlgebra.finite_moduleCat_hom`: the homomorphism spaces are finite-dimensional.
* `ZigzagAlgebra.exists_iso_biproduct_isLocalRing_end`: existence of the decompositions.
* `ZigzagAlgebra.exists_equiv_of_iso_biproduct`: their uniqueness.
-/

universe u

open CategoryTheory Limits

namespace ZigzagAlgebra

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {m : ℕ}

/-- The degree-preserving maps between two finitely generated graded modules over the zigzag
algebra form a finite-dimensional space. -/
theorem finite_moduleCat_hom (M N : ModuleCat k m) : Module.Finite k (M ⟶ N) :=
  haveI : Module.Finite (ZigzagAlgebra k m) M.obj := M.2
  haveI : Module.Finite (ZigzagAlgebra k m) N.obj := N.2
  haveI := GradedModuleCatB.finite_hom (k := k) (fun _ => inferInstance) M.obj N.obj
  Module.Finite.equiv
    (InducedCategory.homLinearEquiv (R := k) (F := ObjectProperty.FullSubcategory.obj)
      (X := M) (Y := N)).symm

/-- **Krull–Schmidt, existence**: a finitely generated graded module over the zigzag algebra is a
finite direct sum of modules with local endomorphism rings. -/
theorem exists_iso_biproduct_isLocalRing_end (M : ModuleCat k m) :
    ∃ (n : ℕ) (S : Fin n → ModuleCat k m),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (M ≅ ⨁ S) := by
  refine exists_iso_biproduct_isLocalRing_end_of_nil k (fun X => ⟨⊥, fun f hf g => ?_, ?_, ?_⟩) M
  · rw [Submodule.mem_bot] at hf
    simp [hf]
  · intro f hf
    rw [Submodule.mem_bot] at hf
    exact ⟨1, by rw [pow_one]; exact hf⟩
  · have := finite_moduleCat_hom X X
    infer_instance

/-- **Krull–Schmidt, uniqueness**: two decompositions of a finitely generated graded module over
the zigzag algebra into modules with local endomorphism rings agree up to order and
isomorphism. -/
theorem exists_equiv_of_iso_biproduct {a b : ℕ} (M : ModuleCat k m) (S : Fin a → ModuleCat k m)
    (T : Fin b → ModuleCat k m) (hS : ∀ i, IsLocalRing (End (S i)))
    (hT : ∀ j, IsLocalRing (End (T j))) (φ : M ≅ ⨁ S) (ψ : M ≅ ⨁ T) :
    ∃ e : Fin a ≃ Fin b, ∀ i, Nonempty (S i ≅ T (e i)) :=
  exists_equiv_of_iso_biproduct_of_isLocalRing S T hS hT (φ.symm ≪≫ ψ)

/-- A module with no idempotent endomorphisms besides zero and the identity has a local
endomorphism ring, so this is the property of the indecomposable modules. -/
theorem isLocalRing_end_of_forall_idempotent (M : ModuleCat k m) (hM : ¬IsZero M)
    (h : ∀ e : M ⟶ M, e ≫ e = e → e = 0 ∨ e = 𝟙 M) : IsLocalRing (End M) :=
  haveI := finite_moduleCat_hom M M
  CategoryTheory.Linear.isLocalRing_end_of_forall_idempotent k M hM h

end ZigzagAlgebra
