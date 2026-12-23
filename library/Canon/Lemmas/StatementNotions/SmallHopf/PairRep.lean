/-
Universal R-matrices from faithful representations.
-/
import Canon.Hopf.Quasitriangular
import Canon.Hopf.Representation
import Canon.Lemmas.ChainFactorization.CharacterVariety.Twist

/-!
# Universal R-matrices and faithful representations

Let `ρ` be a faithful representation of a finite-dimensional Hopf algebra `H` on a space `P`.  The
actions of `H ⊗ H` on `P ⊗ P` and of `H ⊗ H ⊗ H` on `P ⊗ P ⊗ P` are faithful, so an element of
`H ⊗ H` is a universal R-matrix when it acts like one.

## Main results

* `StatementNotions.SmallHopf.pairRep`: the action of a tensor product of algebras.
* `StatementNotions.SmallHopf.isUniversalRMatrix_of_injective`: the criterion.
-/

open TensorProduct ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

/-- Both maps from tensors of endomorphisms to endomorphisms agree. -/
theorem endTensorEndAlgHom_eq {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]
    (x : Module.End k V ⊗[k] Module.End k W) :
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k) x = endTensor k V W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [homTensorHomEquiv_apply, homTensorHomMap_apply]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable {k H P : Type*} [Field k] [Ring H] [AddCommGroup P] [Module k P]

/-- The action of a tensor product of two algebras. -/
def pairRep {H H' P P' : Type*} [Ring H] [Algebra k H] [AddCommGroup P] [Module k P] [Ring H']
    [Algebra k H'] [AddCommGroup P'] [Module k P'] (ρ : H →ₐ[k] Module.End k P)
    (ρ' : H' →ₐ[k] Module.End k P') : H ⊗[k] H' →ₐ[k] Module.End k (P ⊗[k] P') :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map ρ ρ')

/-- The tensor product of faithful actions is faithful. -/
theorem pairRep_injective {H' P' : Type*} [Algebra k H] [Module.Finite k P] [Ring H'] [Algebra k H']
    [AddCommGroup P'] [Module k P'] [Module.Finite k P'] {ρ : H →ₐ[k] Module.End k P}
    {ρ' : H' →ₐ[k] Module.End k P'} (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ') :
    Function.Injective (pairRep ρ ρ') := fun x y h ↦ by
  refine TensorProduct.map_injective_of_flat_flat ρ.toLinearMap ρ'.toLinearMap hρ hρ'
    ((endTensor k P P').injective ?_)
  exact (endTensorEndAlgHom_eq _).symm.trans (h.trans (endTensorEndAlgHom_eq _))

variable [HopfAlgebra k H] (ρ : H →ₐ[k] Module.End k P) (R : H ⊗[k] H)

/-- The first two legs. -/
theorem pairRep_leg12 :
    pairRep (pairRep ρ ρ) ρ (Hopf.leg12 k R) = Slot.p12 k P P P (pairRep ρ ρ R) := by
  simp [pairRep, Hopf.leg12]
  rfl

/-- The outer two legs. -/
theorem pairRep_leg13 :
    pairRep (pairRep ρ ρ) ρ (Hopf.leg13 k R) = Slot.p13 k P P P (pairRep ρ ρ R) := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext_threefold fun _ _ _ ↦ ?_
    simp [pairRep, Hopf.leg13]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The last two legs. -/
theorem pairRep_leg23 :
    pairRep (pairRep ρ ρ) ρ (Hopf.leg23 k R) = Slot.p23 k P P P (pairRep ρ ρ R) := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext_threefold fun _ _ _ ↦ ?_
    simp [pairRep, Hopf.leg23]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The exchange of the legs. -/
theorem pairRep_comm (y : P ⊗[k] P) : pairRep ρ ρ (TensorProduct.comm k H H R)
    (TensorProduct.comm k P P y) = TensorProduct.comm k P P (pairRep ρ ρ R y) := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The comultiplication of the first leg. -/
theorem pairRep_rTensor_comul :
    pairRep (pairRep ρ ρ) ρ ((Coalgebra.comul (R := k) (A := H)).rTensor H R) =
      pairRep (Hopf.tensorRep ρ ρ) ρ R := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The bracketing of three legs. -/
theorem pairRep_assoc_symm (z : H ⊗[k] (H ⊗[k] H)) (y : (P ⊗[k] P) ⊗[k] P) :
    TensorProduct.assoc k P P P
        (pairRep (pairRep ρ ρ) ρ ((TensorProduct.assoc k H H H).symm z) y) =
      pairRep ρ (pairRep ρ ρ) z (TensorProduct.assoc k P P P y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      exact LinearMap.congr_fun
        (f := (TensorProduct.assoc k P P P).toLinearMap ∘ₗ pairRep (pairRep ρ ρ) ρ ((a ⊗ₜ b) ⊗ₜ c))
        (g := pairRep ρ (pairRep ρ ρ) (a ⊗ₜ (b ⊗ₜ c)) ∘ₗ (TensorProduct.assoc k P P P).toLinearMap)
        (TensorProduct.ext_threefold fun _ _ _ ↦ rfl) y
    | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hb, hc]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- The comultiplication of the second leg. -/
theorem pairRep_lTensor_comul :
    pairRep ρ (pairRep ρ ρ) ((Coalgebra.comul (R := k) (A := H)).lTensor H R) =
      pairRep ρ (Hopf.tensorRep ρ ρ) R := by
  induction R using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable {ρ R}

/-- An element of the square of a finite-dimensional Hopf algebra is a universal R-matrix if it acts
on the powers of a faithful representation like one. -/
theorem isUniversalRMatrix_of_injective [Module.Finite k H] [Module.Finite k P]
    (hρ : Function.Injective ρ) {T : (Module.End k (P ⊗[k] P))ˣ} (hT : pairRep ρ ρ R = T.1)
    (h₁ : ∀ x y, TensorProduct.comm k P P (T.1 (Hopf.tensorRep ρ ρ x y)) =
      Hopf.tensorRep ρ ρ x (TensorProduct.comm k P P (T.1 y)))
    (h₂ : ∀ y, pairRep (Hopf.tensorRep ρ ρ) ρ R y =
      Slot.p13 k P P P T.1 (Slot.p23 k P P P T.1 y))
    (h₃ : ∀ y, (TensorProduct.assoc k P P P).symm (pairRep ρ (Hopf.tensorRep ρ ρ) R
      (TensorProduct.assoc k P P P y)) = Slot.p13 k P P P T.1 (Slot.p12 k P P P T.1 y)) :
    Hopf.IsUniversalRMatrix k R := by
  have hi := pairRep_injective hρ hρ
  have hi' := pairRep_injective hi hρ
  refine ⟨?_, fun x ↦ hi (LinearMap.ext fun y ↦ ?_), hi' (LinearMap.ext fun y ↦ ?_),
    hi' (LinearMap.ext fun y ↦ ?_)⟩
  · have h4 : Function.Injective (LinearMap.mulLeft k R) := fun x y h ↦ hi <| by
      have h5 : pairRep ρ ρ (R * x) = pairRep ρ ρ (R * y) := congrArg _ h
      rw [map_mul, map_mul, hT] at h5
      exact T.isUnit.mul_left_cancel h5
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 h4 1
    exact ⟨⟨R, x, hx, h4 (by
      change R * (x * R) = R * 1
      rw [← mul_assoc, show R * x = 1 from hx, one_mul, mul_one])⟩, rfl⟩
  · rw [map_mul, map_mul, hT]
    refine ((TensorProduct.comm k P P).injective ?_)
    refine (h₁ x y).trans ?_
    have h4 := pairRep_comm ρ (Coalgebra.comul x) (TensorProduct.comm k P P (T.1 y))
    rw [TensorProduct.comm_comm] at h4
    rw [Module.End.mul_apply, h4, TensorProduct.comm_comm]
    rfl
  · rw [pairRep_rTensor_comul, h₂, map_mul, pairRep_leg13, pairRep_leg23, hT]
    rfl
  · rw [map_mul, pairRep_leg13, pairRep_leg12, hT]
    refine Eq.trans ?_ (h₃ y)
    rw [← pairRep_lTensor_comul, ← pairRep_assoc_symm, LinearEquiv.symm_apply_apply]

end StatementNotions.SmallHopf

end
