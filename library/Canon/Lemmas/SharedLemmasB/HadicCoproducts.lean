/-
The two conventions for the coproduct of the h-adic quantum group are isomorphic.
-/
import Canon.QuantumGroup.UhComulInv
import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Lemmas.QuantumGroup.UhCoproductInv
import Canon.Lemmas.QuantumGroup.UhMirror

/-!
# Two coproducts of the h-adic quantum group

The library has the coproduct with `Δ E_i = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i` of Lyubashenko and the
coproduct with `Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i` of Drinfeld's universal R-matrix on one algebra.  An
automorphism of the algebra carries the first to the second.  They are also exchanged by the flip
of the tensor factors together with the change of the parameter `t` to `-t`.

## Main results

* `SharedLemmasB.exists_algEquiv_comulInv`: the automorphism.
* `SharedLemmasB.completedTensorMap_negHom_comulInv`: the flip.
-/

open PowerSeries QuantumGroup QuantumGroup.UhB

namespace SharedLemmasB

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧)

/-- Lyubashenko's coproduct of `E_i`. -/
theorem comulInv_E (i : I) : comulInv k C t (E k C t i) = Hadic.tmul k (E k C t i) 1 +
    Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t i) :=
  lift_E _ _ _ _ i

/-- Lyubashenko's coproduct of `F_i`. -/
theorem comulInv_F (i : I) : comulInv k C t (F k C t i) =
    Hadic.tmul k (F k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (F k C t i) :=
  lift_F _ _ _ _ i

/-- Lyubashenko's coproduct of `H_i`. -/
theorem comulInv_H (i : I) : comulInv k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  lift_H _ _ _ _ i

/-- The coproduct of the universal R-matrix, at `E_i`. -/
theorem drinfeldJimboComul_E (i : I) : drinfeldJimboComul k C t (E k C t i) =
    Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i) :=
  lift_E _ _ _ _ i

/-- The coproduct of the universal R-matrix, at `F_i`. -/
theorem drinfeldJimboComul_F (i : I) : drinfeldJimboComul k C t (F k C t i) =
    Hadic.tmul k (F k C t i) 1 +
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i) :=
  lift_F _ _ _ _ i

/-- The coproduct of the universal R-matrix, at `H_i`. -/
theorem drinfeldJimboComul_H (i : I) : drinfeldJimboComul k C t (H k C t i) =
    Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) :=
  lift_H _ _ _ _ i

/-- Reversing products twice is the identity. -/
theorem unop_tauHom_unop_tauHom (x : UhB k C t) :
    (tauHom k C t (tauHom k C t x).unop).unop = x := by
  let φ : UhB k C t →ₐ[k⟦X⟧] UhB k C t :=
    ((AlgEquiv.opOp k⟦X⟧ (UhB k C t)).symm.toAlgHom.comp (AlgHom.op (tauHom k C t))).comp
      (tauHom k C t)
  have h : φ = AlgHom.id k⟦X⟧ (UhB k C t) :=
    hom_ext (fun i => by simp [φ]) (fun i => by simp [φ]) (fun i => by simp [φ])
  exact AlgHom.congr_fun h x

/-- The antipode after the anti-automorphism that fixes the `E_i` and the `F_i` and sends `H_i` to
`-H_i`. -/
theorem mirrorLin_omegaHom (x : UhB k C t) :
    mirrorLin k C t (omegaHom k C t x) = antipode k C t (tauHom k C t x).unop := by
  rw [mirrorLin_apply, ← AlgHom.comp_apply (omegaHom k C t), omegaHom_comp_omegaHom,
    AlgHom.id_apply]

/-- **The two coproducts are isomorphic.**  The automorphism of the algebra with
`φ E_i = -K_i⁻¹ E_i`, `φ F_i = -F_i K_i` and `φ H_i = H_i` carries the coproduct with
`Δ E_i = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i` to the coproduct with `Δ E_i = E_i ⊗̂ K_i + 1 ⊗̂ E_i`. -/
theorem exists_algEquiv_comulInv : ∃ φ : UhB k C t ≃ₐ[k⟦X⟧] UhB k C t,
    (∀ i, φ (E k C t i) = -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i)) ∧
    (∀ i, φ (F k C t i) = -(F k C t i * (K k C t i : UhB k C t))) ∧
    (∀ i, φ (H k C t i) = H k C t i) ∧
    ∀ x, Hadic.completedTensorMap k φ.toAlgHom φ.toAlgHom (comulInv k C t x) =
      drinfeldJimboComul k C t (φ x) := by
  have hb : Function.Bijective ((mirrorLin k C t).comp (omegaHom k C t)) := by
    have h : ⇑((mirrorLin k C t).comp (omegaHom k C t)) =
        antipode k C t ∘ fun x => (tauHom k C t x).unop :=
      funext fun x => mirrorLin_omegaHom k C t x
    rw [h]
    exact (antipode_bijective k C t).comp
      (Function.Involutive.bijective (unop_tauHom_unop_tauHom k C t))
  have hE (i : I) : AlgEquiv.ofBijective _ hb (E k C t i) =
      -((((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) * E k C t i) := by
    rw [AlgEquiv.ofBijective_apply, AlgHom.comp_apply, omegaHom_E, mirrorLin_F]
  have hF (i : I) : AlgEquiv.ofBijective _ hb (F k C t i) =
      -(F k C t i * (K k C t i : UhB k C t)) := by
    rw [AlgEquiv.ofBijective_apply, AlgHom.comp_apply, omegaHom_F, mirrorLin_E]
  have hH (i : I) : AlgEquiv.ofBijective _ hb (H k C t i) = H k C t i := by
    rw [AlgEquiv.ofBijective_apply, AlgHom.comp_apply, omegaHom_H, map_neg, mirrorLin_H, neg_neg]
  generalize AlgEquiv.ofBijective _ hb = φ at hE hF hH
  refine ⟨φ, hE, hF, hH, fun x => ?_⟩
  have hK (i : I) : φ (K k C t i : UhB k C t) = K k C t i := by
    rw [K_eq_cartanEval, ← AlgEquiv.coe_toAlgHom, map_cartanEval, AlgEquiv.coe_toAlgHom, hH]
  have hK' (i : I) : φ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
    rw [K_inv_eq_cartanEval, ← AlgEquiv.coe_toAlgHom, map_cartanEval, AlgEquiv.coe_toAlgHom, hH]
  have key : (Hadic.completedTensorMap k φ.toAlgHom φ.toAlgHom).comp (comulInv k C t) =
      (drinfeldJimboComul k C t).comp φ.toAlgHom := by
    refine hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · simp only [AlgHom.comp_apply, comulInv_E, map_add, Hadic.completedTensorMap_tmul,
        AlgEquiv.coe_toAlgHom, hE, hK', map_one, map_neg, map_mul,
        drinfeldJimboComul_E, map_K_inv_of_H _ (drinfeldJimboComul_H k C t), mul_add,
        Hadic.tmul_mul_tmul, Units.inv_mul, mul_one]
      simp only [Hadic.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, neg_add]
    · simp only [AlgHom.comp_apply, comulInv_F, map_add, Hadic.completedTensorMap_tmul,
        AlgEquiv.coe_toAlgHom, hF, hK, map_one, map_neg, map_mul,
        drinfeldJimboComul_F, map_K_of_H _ (drinfeldJimboComul_H k C t), add_mul,
        Hadic.tmul_mul_tmul, Units.inv_mul, one_mul]
      simp only [Hadic.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg, neg_add]
    · simp only [AlgHom.comp_apply, comulInv_H, map_add, Hadic.completedTensorMap_tmul,
        AlgEquiv.coe_toAlgHom, hH, map_one, drinfeldJimboComul_H]
  exact AlgHom.congr_fun key x

/-- **The two coproducts are opposite at opposite parameters.** -/
theorem completedTensorMap_negHom_comulInv (x : UhB k C t) :
    Hadic.completedTensorMap k (negHom k C t) (negHom k C t) (comulInv k C t x) =
      Hadic.completedTensorComm k _ _ (drinfeldJimboComul k C (-t) (negHom k C t x)) := by
  rw [completedTensorMap_negHom_apply _ (comulInv_E k C t) (comulInv_F k C t) (comulInv_H k C t),
    drinfeldJimboComul_eq, AlgHom.comp_apply, Hadic.completedTensorComm_completedTensorComm]

end SharedLemmasB
