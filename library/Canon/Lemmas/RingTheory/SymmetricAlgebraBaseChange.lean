import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.IsTensorProduct

/-!
# Symmetric algebras commute with base change

## Main results

* `IsSymmetricAlgebra.isBaseChange`: symmetric algebras commute with base change.
-/

open TensorProduct

/-- Symmetric algebras commute with base change. -/
theorem IsSymmetricAlgebra.isBaseChange {R S M N B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] {j : M →ₗ[R] N}
    (hj : IsBaseChange S j) {f : N →ₗ[S] B} (hf : IsSymmetricAlgebra f) :
    IsBaseChange S (SymmetricAlgebra.lift (f.restrictScalars R ∘ₗ j)).toLinearMap := by
  let φ := SymmetricAlgebra.lift (f.restrictScalars R ∘ₗ j)
  let a : S ⊗[R] SymmetricAlgebra R M →ₐ[S] B :=
    Algebra.TensorProduct.lift (Algebra.ofId S B) φ fun _ _ => Commute.all _ _
  let i : M →ₗ[R] S ⊗[R] SymmetricAlgebra R M :=
    (Algebra.TensorProduct.includeRight : SymmetricAlgebra R M →ₐ[R] _).toLinearMap ∘ₗ
      SymmetricAlgebra.ι R M
  let b : B →ₐ[S] S ⊗[R] SymmetricAlgebra R M := hf.lift (hj.lift i)
  have ha : ∀ m, a (i m) = f (j m) := fun m => by
    change a (1 ⊗ₜ SymmetricAlgebra.ι R M m) = _
    simp [a, φ]
  have hb : ∀ m, b (f (j m)) = i m := fun m => (hf.lift_eq _ _).trans (hj.lift_eq i m)
  have hab : a.comp b = AlgHom.id S B :=
    hf.algHom_ext (hj.algHom_ext _ _ fun m => (congrArg a (hb m)).trans (ha m))
  have hba : b.comp a = AlgHom.id S _ := Algebra.TensorProduct.ext (by ext)
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => (congrArg b (ha m)).trans (hb m)))
  refine .of_equiv (AlgEquiv.ofAlgHom a b hab hba).toLinearEquiv fun x => ?_
  change a (1 ⊗ₜ x) = φ x
  simp [a]
