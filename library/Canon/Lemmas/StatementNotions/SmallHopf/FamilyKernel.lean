/-
The common kernel of a family of representations as a Hopf ideal.
-/
import Canon.Hopf.Representation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Quotient

/-!
# The common kernel of a family of representations

The elements of a Hopf algebra over a field that act by zero on every member of a family of
representations form a Hopf ideal if they act by zero on the trivial representation, on the tensor
products of the members and on their duals.

## Main results

* `Supplements.SmallHopf.eq_zero_of_forall_tensor`: tensors of elements of an algebra are
  determined by their actions on the tensor products of a faithful family of modules.
* `Supplements.SmallHopf.isHopfIdeal_of_forall`: the common kernel is a Hopf ideal.
-/

open TensorProduct

noncomputable section

namespace Supplements.SmallHopf

variable {k ι : Type*} [Field k] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- A tensor of elements of an algebra that acts by zero on all tensor products of the members of a
faithful family of modules is zero. -/
theorem eq_zero_of_forall_tensor {H : Type*} [Ring H] [Algebra k H]
    (ρ : ∀ i, H →ₐ[k] Module.End k (V i)) (hρ : ∀ a, (∀ i, ρ i a = 0) → a = 0) {t : H ⊗[k] H}
    (ht : ∀ i j, Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map (ρ i) (ρ j) t) = 0) : t = 0 := by
  -- the contraction of the first leg against a matrix coefficient acts by zero on all members
  have h1 (i : ι) (v : V i) (f : Module.Dual k (V i)) : TensorProduct.lid k H
      ((f ∘ₗ LinearMap.applyₗ v ∘ₗ (ρ i).toLinearMap).rTensor H t) = 0 := by
    refine hρ _ fun j => LinearMap.ext fun w => ?_
    have h2 (x : H ⊗[k] H) : ρ j (TensorProduct.lid k H
        ((f ∘ₗ LinearMap.applyₗ v ∘ₗ (ρ i).toLinearMap).rTensor H x)) w =
          TensorProduct.lid k (V j) (f.rTensor (V j) (Module.endTensorEndAlgHom (R := k) (S := k)
            (A := k) (Algebra.TensorProduct.map (ρ i) (ρ j) x) (v ⊗ₜ[k] w))) := by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul a b =>
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
        rfl
    rw [h2, ht, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply]
  classical
  let b := Module.Basis.ofVectorSpace k H
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun c => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hρ _ fun i => LinearMap.ext fun v =>
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
  have h3 (x : H ⊗[k] H) : f (ρ i (TensorProduct.equivFinsuppOfBasisRight b x c) v) =
      b.repr (TensorProduct.lid k H
        ((f ∘ₗ LinearMap.applyₗ v ∘ₗ (ρ i).toLinearMap).rTensor H x)) c := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, LinearMap.add_apply, hx, hy]
    | tmul a d => simp [mul_comm]
  rw [h3, h1, map_zero, Finsupp.zero_apply]

/-- **The common kernel of a family of representations is a Hopf ideal** if it kills the trivial
representation, the tensor products and the duals of the members. -/
theorem isHopfIdeal_of_forall {H : Type*} [Ring H] [HopfAlgebra k H]
    (ρ : ∀ i, H →ₐ[k] Module.End k (V i)) {I : Ideal H} [I.IsTwoSided]
    (hI : ∀ a, a ∈ I ↔ ∀ i, ρ i a = 0) (hε : ∀ a ∈ I, Coalgebra.counit (R := k) a = 0)
    (hΔ : ∀ a ∈ I, ∀ i j, Hopf.tensorRep (ρ i) (ρ j) a = 0)
    (hS : ∀ a ∈ I, ∀ i, Hopf.dualRep (ρ i) a = 0) : I.IsHopfIdeal k := by
  let ρ' (i : ι) : H ⧸ I →ₐ[k] Module.End k (V i) :=
    Ideal.Quotient.liftₐ I (ρ i) fun a ha => (hI a).1 ha i
  have h1 (a : H) (ha : a ∈ I) : Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ k I) (Coalgebra.comul (R := k) a) = 0 := by
    refine eq_zero_of_forall_tensor ρ' (fun a h => ?_) fun i j => ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).2 h)
    · refine Eq.trans ?_ (hΔ a ha i j)
      refine congrArg _ ?_
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
      rfl
  exact
    { counit_eq_zero := hε
      map_mkQ_comul_eq_zero := h1
      antipode_mem := fun a ha => (hI _).2 fun i => LinearMap.ext fun u =>
        (Module.forall_dual_apply_eq_zero_iff k _).1 fun f =>
          LinearMap.congr_fun (LinearMap.congr_fun (hS a ha i) f) u }

end Supplements.SmallHopf
