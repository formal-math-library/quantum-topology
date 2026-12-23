/-
Tensor powers of the modules of a quantum group, for the two coproducts.
-/
import Canon.Lemmas.QuantumGroup.HopfOpposite
import Canon.QuantumGroup.QuantumDModule.Operators
import Canon.QuantumGroup.UniversalKMatrix

/-!
# Tensor powers in `O_int`

The tensor powers `OIntRep.tensorPower` of a module of a quantum group are formed with the opposite
coproduct and bracketed to the right.  They are the tensor powers `tensorPower` with the factors in
the opposite order (`exists_equiv_tensorPower_oInt`).
-/

noncomputable section

namespace Hopf.RibbonCompletion

universe u

open TensorProduct QuantumGroup

variable {k : Type u} [Field k] {I : Type*} [Fintype I] {C : CartanDatum I} [Fact C.IsFiniteType]
  {q : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The flip carries the tensor product of two modules to that for the opposite coproduct. -/
private theorem isRepHom_comm (M N : OIntRep C q) :
    IsRepHom (tensorRep N.ρ M.ρ) (M.tensor N).ρ (TensorProduct.comm k N.V M.V).toLinearMap := by
  have h : ∀ t : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C),
      (TensorProduct.comm k N.V M.V).toLinearMap ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k)
          (A := k) (Algebra.TensorProduct.map N.ρ M.ρ t) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Algebra.TensorProduct.map M.ρ N.ρ (TensorProduct.comm k _ _ t)) ∘ₗ
          (TensorProduct.comm k N.V M.V).toLinearMap := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
    | tmul a b => exact TensorProduct.ext' fun x v => rfl
  intro u
  refine (h _).trans ?_
  change _ = OIntRep.tensorRho M.ρ N.ρ u ∘ₗ _
  rw [OIntRep.tensorRho_apply, Uq.comulOp_eq]
  rfl

/-- The tensor powers of an object of `O_int`, which are formed with the opposite coproduct, are
these with the factors in the opposite order. -/
theorem exists_equiv_tensorPower_oInt (M : OIntRep C q) :
    ∃ e : ∀ n, (tensorPower ⟨M.V, M.ρ⟩ n).V ≃ₗ[k] (M.tensorPower n).V, e 0 (1 : k) = (1 : k) ∧
      (∀ n (x : (tensorPower ⟨M.V, M.ρ⟩ n).V) (v : M.V), e (n + 1) (x ⊗ₜ[k] v) = v ⊗ₜ[k] e n x) ∧
      ∀ n, IsRepHom (tensorPower ⟨M.V, M.ρ⟩ n).ρ (M.tensorPower n).ρ (e n).toLinearMap := by
  let e : ∀ n, (tensorPower ⟨M.V, M.ρ⟩ n).V ≃ₗ[k] (M.tensorPower n).V := fun n => Nat.rec
    (LinearEquiv.refl k k) (fun n e => (TensorProduct.congr e (.refl k M.V)).trans
      (TensorProduct.comm k (M.tensorPower n).V M.V)) n
  refine ⟨e, rfl, fun _ _ _ => rfl, fun n => ?_⟩
  induction n with
  | zero => exact fun u => rfl
  | succ n ih =>
    have h : (e (n + 1)).toLinearMap = (TensorProduct.comm k (M.tensorPower n).V M.V).toLinearMap ∘ₗ
        TensorProduct.map (e n).toLinearMap .id := TensorProduct.ext' fun x v => rfl
    rw [h]
    exact IsRepHom.comp (isRepHom_comm M (M.tensorPower n)) (ih.tensor (.id M.ρ))

end Hopf.RibbonCompletion
