/-
Points over a field and tensor products.
-/
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Points separate tensor products

Expanding in a basis of `R`, points of `A` over a field which separate `A` also separate
`R ⊗ A`.  Over an algebraically closed field a tensor product of reduced algebras is therefore
reduced.

## Main results

* `Algebra.TensorProduct.eq_zero_of_forall_lift_eq_zero`: points separate after tensoring.
* `Algebra.TensorProduct.isReduced`: a tensor product of reduced algebras is reduced.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace Algebra.TensorProduct

/-- If the points of `A` over a field separate it, they do so after tensoring with any algebra. -/
theorem eq_zero_of_forall_lift_eq_zero {k : Type u} [Field k] {R A : Type u} [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A] (hA : ∀ a : A, (∀ ψ : A →ₐ[k] k, ψ a = 0) → a = 0)
    {x : R ⊗[k] A}
    (h : ∀ ψ : A →ₐ[k] k, Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp ψ)
      (fun _ _ ↦ Commute.all _ _) x = 0) : x = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k R
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  obtain ⟨c, rfl⟩ := e.symm.surjective x
  suffices c = 0 by simp [this]
  refine Finsupp.ext fun i ↦ hA _ fun ψ ↦ ?_
  have hsum : Finsupp.linearCombination k b (c.mapRange ψ (map_zero ψ)) = 0 := by
    rw [← h ψ, TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (fun j ↦ zero_smul k (b j)), map_finsuppSum]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    simp [Algebra.smul_def, mul_comm]
  exact DFunLike.congr_fun (linearIndependent_iff.1 b.linearIndependent _ hsum) i

end Algebra.TensorProduct

namespace Algebra.TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k] {A R : Type u} [CommRing A] [Algebra k A]
  [CommRing R] [Algebra k R]

/-- Over an algebraically closed field the tensor product of a reduced algebra with a reduced
algebra of finite type is reduced. -/
theorem isReduced_of_finiteType [IsReduced R] [IsReduced A]
    [Algebra.FiniteType k A] : IsReduced (R ⊗[k] A) :=
  ⟨fun _ hx ↦ Algebra.TensorProduct.eq_zero_of_forall_lift_eq_zero
    (fun a h ↦ OpenOrbit.eq_zero_of_forall_point (k := k) a h) fun _ ↦
      IsReduced.eq_zero _ (hx.map _)⟩

/-- Over an algebraically closed field a tensor product of reduced algebras is reduced. -/
theorem isReduced [IsReduced R] [IsReduced A] : IsReduced (R ⊗[k] A) :=
  IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦
    have : Algebra.FiniteType k B := B.fg_iff_finiteType.1 hB
    have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
    isReduced_of_finiteType

end Algebra.TensorProduct
