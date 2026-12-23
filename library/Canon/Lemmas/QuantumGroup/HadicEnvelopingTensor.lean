/-
The comultiplication of the quantized enveloping algebra and tensor products.
-/
import Canon.Lemmas.QuantumGroup.HadicEnvelopingAction
import Canon.QuantumGroup.HadicWeightRepTensor

/-!
# The comultiplication of the quantized enveloping algebra and tensor products

The quantized enveloping algebra `U_h(𝔤)` acts on the tensor product of two weight representations
of the h-adic quantum group through its comultiplication.

## Main definitions

* `QuantumGroup.HadicWeightRep.tensorEnvelopingAction`: the action of `U_h(𝔤) ⊗̂ U_h(𝔤)`.

## Main results

* `QuantumGroup.HadicWeightRep.envelopingAction_tensorObj`: the action on a tensor product.
-/

open PowerSeries TensorProduct QuantumGroup.quantizedEnveloping

noncomputable section

namespace QuantumGroup.HadicWeightRep

attribute [local instance] FurtherNotions.AdicTwist.isAdicComplete_of_free

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {b : LinearMap.BilinForm ℂ 𝔥} {h : ι → 𝔥} {A : Matrix ι ι ℤ}

variable (M N : HadicWeightRep Λ B α)

/-- The action of the completed tensor square of `U_h(𝔤)` on a tensor product. -/
def tensorEnvelopingAction (hb : IsEnvelopingDatum B α b h A) :
    Hadic.completedTensor ℂ (Carrier b h A) (Carrier b h A) →ₐ[ℂ⟦X⟧]
      Module.End ℂ⟦X⟧ (tensorObj M N).M :=
  Hadic.completionLift ℂ ((Module.endTensorEndAlgHom (R := ℂ⟦X⟧) (S := ℂ⟦X⟧) (A := ℂ⟦X⟧)).comp
    (Algebra.TensorProduct.map (envelopingAction hb M) (envelopingAction hb N)))

theorem tensorEnvelopingAction_tmul (hb : IsEnvelopingDatum B α b h A) (u v : Carrier b h A) :
    tensorEnvelopingAction M N hb (Hadic.tmul ℂ u v) =
      (TensorProduct.map (envelopingAction hb M u) (envelopingAction hb N v) :
        Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)) :=
  Hadic.completionLift_toCompletion ℂ _ _

/-- **The quantum group acts on a tensor product through its comultiplication.** -/
theorem envelopingAction_tensorObj (hb : IsEnvelopingDatum B α b h A) (hs : b.IsSymm) :
    envelopingAction hb (tensorObj M N) =
      (tensorEnvelopingAction M N hb).comp (comul b h A hs hb.cartan_mul) := by
  set φ := (tensorEnvelopingAction M N hb).comp (comul b h A hs hb.cartan_mul) with hφ
  have hH (x : 𝔥) : φ (cartan b h A x) = (tensorObj M N).H x := by
    rw [hφ, AlgHom.comp_apply, comul_cartan, comulCartan, map_add,
      tensorEnvelopingAction_tmul, tensorEnvelopingAction_tmul, map_one, map_one,
      envelopingAction_cartan, envelopingAction_cartan]
    rfl
  have hexp (s : ℂ) (x : 𝔥) : φ (expCartan b h A s x) = expEval s ((tensorObj M N).H x) := by
    rw [expCartan_eq_expEval, map_expEval, hH]
  have hz : -(1 / 4 : ℂ) + 1 / 4 = 0 := neg_add_cancel _
  have hz' : (1 / 4 : ℂ) + -(1 / 4) = 0 := add_neg_cancel _
  have hp : (1 / 4 : ℂ) + 1 / 4 = 1 / 2 := by norm_num
  have hm : -(1 / 4 : ℂ) + -(1 / 4) = -(1 / 2) := by norm_num
  refine hom_ext (fun x => ?_) (fun i => ?_) fun i => ?_
  · rw [envelopingAction_cartan, hH]
  · have h1 : φ (pos b h A i * expCartan b h A (1 / 4) (h i)) = (tensorObj M N).E i := by
      rw [hφ, AlgHom.comp_apply, map_mul, comul_pos, comul_expCartan, comulRoot, add_mul,
        Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, expCartan_mul_expCartan, expCartan_mul_expCartan,
        map_add, tensorEnvelopingAction_tmul, tensorEnvelopingAction_tmul, envelopingAction_E,
        envelopingAction_E, envelopingAction_expCartan, envelopingAction_expCartan, hp, hz,
        expEval_zero, ← K_root_eq_expEval hb]
      rfl
    rw [envelopingAction_pos, posOperator, ← h1, map_mul, hexp, mul_assoc, expEval_mul_neg, mul_one]
  · have h1 : φ (neg b h A i * expCartan b h A (-(1 / 4)) (h i)) =
        rootScalar (B (α i) (α i) / 2) • (tensorObj M N).F i := by
      rw [hφ, AlgHom.comp_apply, map_mul, comul_neg, comul_expCartan, comulRoot, add_mul,
        Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, expCartan_mul_expCartan, expCartan_mul_expCartan,
        map_add, tensorEnvelopingAction_tmul, tensorEnvelopingAction_tmul, envelopingAction_F,
        envelopingAction_F, envelopingAction_expCartan, envelopingAction_expCartan, hm, hz',
        expEval_zero, ← K_neg_root_eq_expEval hb, TensorProduct.map_smul_left,
        TensorProduct.map_smul_right]
      exact (smul_add _ _ _).symm
    rw [envelopingAction_neg, negOperator, ← smul_mul_assoc, ← h1, map_mul, hexp, mul_assoc,
      expEval_neg_mul, mul_one]

end QuantumGroup.HadicWeightRep

end
