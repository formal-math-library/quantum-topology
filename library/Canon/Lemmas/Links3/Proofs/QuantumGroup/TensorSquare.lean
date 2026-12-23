import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Links3.Proofs.QuantumGroup.VermaModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.ToGeneric
import Canon.Other.Proofs.Lemmas.QuantumGroup.VectorSquare
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.Coevaluation

/-!
# The tensor square of a representation of a quantum group

At a transcendental parameter `ζ` a module `V` of the specialised form is a representation of the
official quantum group `U_ζ`.  The operators `squareE`, `squareF` and `squareK` of the proofs are
the action of `E i`, `F i` and `K γ` on the official tensor product `V ⊗ V`, and the height of a
weight is its pairing with the official `2ρ`.  The cup vector and the cap form of a basis are
Mathlib's coevaluation and contraction, read through an isomorphism of `V` with its dual.

## Main results

* `squareE_agreement`, `squareF_agreement`, `squareK_agreement`: the action on the square.
* `height_agreement`: heights.
* `cupVector_agreement`, `capForm_agreement`: the invariant vector and form.
* `isRepHom_dualEquiv`: the isomorphism with the dual is one of representations.
-/

noncomputable section

open QuantumGroup TensorProduct
open Canon.LusztigSpecialisation (genericAction squareE squareF squareK cupVector capForm height)

namespace Published3.Links.TensorSquare

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] {ζ : kˣ}

section Action

variable [CharZero k] (hζ : Function.Injective (Canon.evalLaurent ζ)) (V : Type*)
  [AddCommGroup V] [Module k V] [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V]

/-- A module of the specialised form as a representation of the official quantum group. -/
def rep : Uq k ζ (RootDatum.rootLattice C) →ₐ[k] Module.End k V :=
  (Algebra.lsmul k k V).comp
    ((Canon.LusztigSpecialisation.fieldHom C.toOther hζ).comp (Uq.otherEquiv C ζ).toAlgHom)

/-- The generators act as in the proofs. -/
theorem rep_generators : (∀ i, rep C hζ V (Uq.E k ζ _ i) =
      genericAction C.toOther hζ V (Canon.QuantumGroup.E i)) ∧
    (∀ i, rep C hζ V (Uq.F k ζ _ i) = genericAction C.toOther hζ V (Canon.QuantumGroup.F i)) ∧
    ∀ γ, rep C hζ V (Uq.K k ζ _ γ) = genericAction C.toOther hζ V (Canon.QuantumGroup.K γ) := by
  have h (u : Uq k ζ (RootDatum.rootLattice C)) : rep C hζ V u =
    Algebra.lsmul k k V (Canon.LusztigSpecialisation.fieldHom C.toOther hζ (Uq.otherEquiv C ζ u)) :=
      rfl
  refine ⟨fun i => ?_, fun i => ?_, fun γ => ?_⟩
  · rw [h, Uq.otherEquiv_E, Canon.LusztigSpecialisation.fieldHom_E]
    rfl
  · rw [h, Uq.otherEquiv_F, Canon.LusztigSpecialisation.fieldHom_F]
    rfl
  · rw [h, Uq.otherEquiv_K, Canon.LusztigSpecialisation.fieldHom_K]
    rfl

/-- **The action of `E i` on the square** is that of the official tensor product. -/
theorem squareE_agreement (i : I) :
    squareE C.toOther hζ V i =
      Hopf.tensorRep (rep C hζ V) (rep C hζ V) (Uq.E k ζ (RootDatum.rootLattice C) i) := by
  rw [Hopf.tensorRep_of_comul_eq _ _ (Uq.comul_E i), (rep_generators C hζ V).1,
    (rep_generators C hζ V).2.2]
  rfl

/-- **The action of `F i` on the square** is that of the official tensor product. -/
theorem squareF_agreement (i : I) :
    squareF C.toOther hζ V i =
      Hopf.tensorRep (rep C hζ V) (rep C hζ V) (Uq.F k ζ (RootDatum.rootLattice C) i) := by
  have h : Coalgebra.comul (R := k) (Uq.F k ζ (RootDatum.rootLattice C) i) =
    Uq.F k ζ _ i ⊗ₜ[k] 1 + Uq.K k ζ _ (-(RootDatum.rootLattice C).root i) ⊗ₜ[k] Uq.F k ζ _ i :=
      Uq.comul_F i
  rw [Hopf.tensorRep_apply, h, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, (rep_generators C hζ V).2.1,
    (rep_generators C hζ V).2.2, Module.endTensorEndAlgHom_apply, Module.endTensorEndAlgHom_apply]
  rfl

/-- **The action of `K γ` on the square** is that of the official tensor product. -/
theorem squareK_agreement (γ : I →₀ ℤ) :
    squareK C.toOther hζ V γ =
      Hopf.tensorRep (rep C hζ V) (rep C hζ V) (Uq.K k ζ (RootDatum.rootLattice C) γ) := by
  have h : Coalgebra.comul (R := k) (Uq.K k ζ (RootDatum.rootLattice C) γ) =
    Uq.K k ζ _ γ ⊗ₜ[k] Uq.K k ζ _ γ := Uq.comul_K γ
  rw [Hopf.tensorRep_apply, h, Algebra.TensorProduct.map_tmul, (rep_generators C hζ V).2.2,
    Module.endTensorEndAlgHom_apply]
  rfl

end Action

/-- **The height** of a basis vector is the pairing of its weight with the official `2ρ`. -/
theorem height_agreement [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {m : ℕ}
    (μ : Fin (m + 2) → I → ℤ) (x : Fin (m + 2)) :
    height C.toOther μ x = C.weight (μ x) C.twoRho := by
  rw [height, CartanDatum.twoRho_toOther C hC, VermaModule.weight_eq]

section Duality

variable {V : Type*} [AddCommGroup V] [Module k V] {m : ℕ} (e : Module.Basis (Fin (m + 2)) k V)
  (c : Fin (m + 2) → k)

/-- The isomorphism of the dual with the space that takes the `a`-th vector of the dual basis to
`c a` times the basis vector `e (rev a)`. -/
def dualEquiv (hc : ∀ a, c a ≠ 0) : Module.Dual k V ≃ₗ[k] V :=
  e.dualBasis.equiv (e.unitsSMul fun a => Units.mk0 (c a.rev) (hc _)) Fin.revPerm

/-- The value on the dual basis. -/
theorem dualEquiv_dualBasis (hc : ∀ a, c a ≠ 0) (a : Fin (m + 2)) :
    dualEquiv e c hc (e.dualBasis a) = c a • e a.rev := by
  rw [dualEquiv, Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
  simp [Units.smul_def]

/-- **The invariant vector** is the coevaluation, its second factor moved to the space. -/
theorem cupVector_agreement [FiniteDimensional k V] (hc : ∀ a, c a ≠ 0) :
    cupVector e c = (dualEquiv e c hc).toLinearMap.lTensor V (coevaluation k V 1) := by
  rw [coevaluation_apply_one_eq_sum e, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, ← e.coe_dualBasis, dualEquiv_dualBasis,
    tmul_smul]

/-- **The invariant form** is the evaluation, its first factor moved to the dual. -/
theorem capForm_agreement (hc : ∀ a, c a ≠ 0) :
    capForm e c = contractLeft k V ∘ₗ (dualEquiv e c hc).symm.toLinearMap.rTensor V := by
  refine (e.tensorProduct e).ext fun ⟨x, y⟩ => ?_
  have h : (dualEquiv e c hc).symm (e x) = (c x.rev)⁻¹ • e.dualBasis x.rev := by
    rw [LinearEquiv.symm_apply_eq, map_smul, dualEquiv_dualBasis, Fin.rev_rev, smul_smul,
      inv_mul_cancel₀ (hc _), one_smul]
  rw [Module.Basis.tensorProduct_apply, Canon.LusztigSpecialisation.capForm_tmul,
    LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, h, contractLeft_apply,
    LinearMap.smul_apply, e.dualBasis_apply_self, smul_eq_mul]
  simp

/-- The isomorphism in terms of the invariant vector. -/
theorem dualEquiv_apply (hc : ∀ a, c a ≠ 0) (f : Module.Dual k V) :
    dualEquiv e c hc f = TensorProduct.lid k V (f.rTensor V (cupVector e c)) := by
  have h : (dualEquiv e c hc).toLinearMap = (TensorProduct.lid k V).toLinearMap ∘ₗ
      LinearMap.applyₗ (cupVector e c) ∘ₗ LinearMap.rTensorHom V := by
    refine e.dualBasis.ext fun a => ?_
    change dualEquiv e c hc _ = TensorProduct.lid k V ((e.dualBasis a).rTensor V (cupVector e c))
    rw [dualEquiv_dualBasis, cupVector, map_sum, map_sum, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  exact LinearMap.congr_fun h f

end Duality

section Invariance

open Canon.LusztigSpecialisation (IsVectorBasis IsCup)

variable [CharZero k] [Fintype I] (hζ : Function.Injective (Canon.evalLaurent ζ)) {V : Type*}
  [AddCommGroup V] [Module k V] [Module (Canon.LusztigSpecialisation C.toOther ζ) V]
  [IsScalarTower k (Canon.LusztigSpecialisation C.toOther ζ) V] {s q A ε : kˣ} {m : ℕ}
  {e : Module.Basis (Fin (m + 2)) k V} {μ : Fin (m + 2) → I → ℤ} {c : Fin (m + 2) → k}
  (h : IsVectorBasis (D := C.toOther) (ζ := ζ) s q A ε e μ) (hc : IsCup C.toOther hζ e ε c)

include h in
/-- **The isomorphism with the dual is one of representations**, for the coefficients of an
invariant vector. -/
theorem isRepHom_dualEquiv :
    Hopf.IsRepHom (Hopf.dualRep (rep C hζ V)) (rep C hζ V)
      (dualEquiv e c hc.ne_zero).toLinearMap := by
  -- an operator moves from one factor of the invariant vector to the other
  have move {A B : Module.End k V}
      (hAB : A.rTensor V (cupVector e c) = B.lTensor V (cupVector e c)) (f : Module.Dual k V) :
      dualEquiv e c hc.ne_zero (f ∘ₗ A) = B (dualEquiv e c hc.ne_zero f) := by
    rw [dualEquiv_apply, dualEquiv_apply, LinearMap.rTensor_comp, LinearMap.comp_apply, hAB]
    have hB : (TensorProduct.lid k V).toLinearMap ∘ₗ f.rTensor V ∘ₗ B.lTensor V =
        B ∘ₗ (TensorProduct.lid k V).toLinearMap ∘ₗ f.rTensor V :=
      TensorProduct.ext' fun v w => by simp
    exact LinearMap.congr_fun hB _
  obtain ⟨rE, rF, rK⟩ := rep_generators C hζ V
  have hK (γ : I →₀ ℤ) : (rep C hζ V (Uq.K k ζ _ (-γ))).rTensor V (cupVector e c) =
      (rep C hζ V (Uq.K k ζ _ γ)).lTensor V (cupVector e c) := by
    rw [rK, rK, cupVector, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h.K_basis hζ,
      h.K_basis hζ, h.weight_rev, ← smul_tmul', tmul_smul, map_neg,
      show -μ a = (-1 : ℤ) • μ a by simp, C.toOther.weightPairing_smul, neg_one_mul]
  have hE (i : I) : (rep C hζ V (-(Uq.E k ζ _ i * Uq.K k ζ _ (-(RootDatum.rootLattice C).root i)))
      ).rTensor V (cupVector e c) = (rep C hζ V (Uq.E k ζ _ i)).lTensor V (cupVector e c) := by
    have h0 : (rep C hζ V (Uq.E k ζ _ i)).rTensor V ((rep C hζ V (Uq.K k ζ _
        ((RootDatum.rootLattice C).root i))).lTensor V (cupVector e c)) +
          (rep C hζ V (Uq.E k ζ _ i)).lTensor V (cupVector e c) = 0 := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, rE, rK]
      exact hc.E_eq_zero i
    rw [← hK, add_comm] at h0
    rw [eq_neg_of_add_eq_zero_left h0, map_neg, map_mul, LinearMap.rTensor_neg,
      LinearMap.rTensor_mul]
    rfl
  have hF (i : I) : (rep C hζ V (-(Uq.K k ζ _ ((RootDatum.rootLattice C).root i) * Uq.F k ζ _ i))
      ).rTensor V (cupVector e c) = (rep C hζ V (Uq.F k ζ _ i)).lTensor V (cupVector e c) := by
    have h0 : (rep C hζ V (Uq.F k ζ _ i)).rTensor V (cupVector e c) +
        (rep C hζ V (Uq.K k ζ _ (-(RootDatum.rootLattice C).root i))).rTensor V
          ((rep C hζ V (Uq.F k ζ _ i)).lTensor V (cupVector e c)) = 0 := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, rF, rK]
      exact hc.F_eq_zero i
    rw [map_neg, map_mul, LinearMap.rTensor_neg, LinearMap.rTensor_mul, LinearMap.neg_apply,
      Module.End.mul_apply, eq_neg_of_add_eq_zero_left h0, map_neg, neg_neg, ← Module.End.mul_apply,
      ← LinearMap.rTensor_mul, ← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one]
    exact LinearMap.congr_fun (LinearMap.rTensor_id V V) _
  refine fun u => LinearMap.ext fun f => ?_
  induction u using Uq.induction_on generalizing f with
  | algebraMap r => simp
  | E i => exact (congrArg (dualEquiv e c _) (congrArg (fun a => f ∘ₗ rep C hζ V a)
      (congrArg MulOpposite.unop (Uq.antipode_E i)))).trans (move (hE i) f)
  | F i => exact (congrArg (dualEquiv e c _) (congrArg (fun a => f ∘ₗ rep C hζ V a)
      (congrArg MulOpposite.unop (Uq.antipode_F i)))).trans (move (hF i) f)
  | K γ => exact (congrArg (dualEquiv e c _) (congrArg (fun a => f ∘ₗ rep C hζ V a)
      (congrArg MulOpposite.unop (Uq.antipode_K γ)))).trans (move (hK γ) f)
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_apply, ha, hb]
    rfl
  | mul a b ha hb =>
    rw [map_mul, map_mul]
    exact (ha _).trans (congrArg (rep C hζ V a) (hb f))

end Invariance

end Published3.Links.TensorSquare
