/-
The commutator of functions and translations on `ℤ/3` in the other order.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeFunctions
import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement
import Canon.Lemmas.Hopf.Ribbon

/-!
# The other order of the commutator on `ℤ/3`

For the bicharacter completion of `ℤ/3` the matrices `A` of functions and `B` of pushed monodromy
have `ν² B A⁻¹ B⁻¹ A = 1`. Hence their commutator in the order `A B⁻¹ A⁻¹ B` is `ν²`, and
`ν² A B⁻¹ A⁻¹ B` is `ν⁴`, which is not `1` on the regular module: the value `1` tells the two
orders apart.

* `Hopf.RibbonCompletion.CyclicThree.swapped_commutator_functions`
* `Hopf.RibbonCompletion.CyclicThree.ribbon_sq_mul_swapped_commutator_ne_one`
-/

noncomputable section

open TensorProduct

namespace Hopf.RibbonCompletion.CyclicThree

open Hopf.CyclicThree OfRibbonElement

variable {k : Type*} [Field k] [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- If `N (b a⁻¹ b⁻¹ a) = 1` and `N` commutes with the units `a`, `b`, then `a b⁻¹ a⁻¹ b = N`. -/
theorem swapped_commutator_eq {X : Type*} [Monoid X] (a b : Xˣ) {N : X}
    (ha : Commute N a) (hb : Commute N b) (h : N * (b * (a⁻¹ : Xˣ) * (b⁻¹ : Xˣ) * a) = 1) :
    (a : X) * (b⁻¹ : Xˣ) * (a⁻¹ : Xˣ) * b = N := by
  have hN : N = ↑(b * a⁻¹ * b⁻¹ * a)⁻¹ := Units.eq_inv_of_mul_eq_one_right (by simpa using h)
  have hN' : N = ↑(a⁻¹ * b * a * b⁻¹) := by
    rw [hN]
    simp [mul_inv_rev, mul_assoc]
  calc (a : X) * (b⁻¹ : Xˣ) * (a⁻¹ : Xˣ) * b
      = ((a * b⁻¹ : Xˣ) : X) * ↑(a⁻¹ * b * a * b⁻¹) * ((a * b⁻¹ : Xˣ)⁻¹ : Xˣ) := by
        rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
        congr 1
        group
    _ = N := by
        rw [← hN', Units.val_mul, ((ha.mul_right hb.units_inv_right).symm).eq, mul_assoc,
          ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- On every module `A B⁻¹ A⁻¹ B = ν²`. -/
theorem swapped_commutator_functions
    (W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) :
    let a := functionMatrix W
    let b := Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (translation k (Multiplicative (ZMod 3))) ((completion hζ).monodromy W trivial)
    let ν : Module.End k W.V := ((completion hζ).ribbon W trivial : Module.End k W.V)
    a * Ring.inverse b * Ring.inverse a * b = (ν * ν) ⊗ₜ[k] 1 := by
  intro a b ν
  obtain ⟨u, hu⟩ := (isFusionFamily_functionMatrix
    ((isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen k)
      (gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k)))).isUnit
    W trivial
  have hu' : (u : Module.End k W.V ⊗[k] _) = a := hu
  let φ := Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
    (translation k (Multiplicative (ZMod 3)))
  let w := Units.map φ.toMonoidHom
    ((completion hζ).lMinus W trivial * (completion hζ).lPlus W trivial)
  have hw : (w : Module.End k W.V ⊗[k] _) = b := rfl
  have hν : ν = W.ρ (drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k))) := rfl
  have key : ∀ (x : MonoidAlgebra k (Multiplicative (ZMod 3))) e,
      Commute ((ν * ν) ⊗ₜ[k] (1 : Module.End k (Multiplicative (ZMod 3) → k)))
        (W.ρ x ⊗ₜ[k] e) := fun x e => by
    rw [hν, ← map_mul]
    simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← map_mul, mul_comm x]
  have hb : Commute ((ν * ν) ⊗ₜ[k] (1 : Module.End k (Multiplicative (ZMod 3) → k))) b := by
    have e : (completion hζ).monodromy W trivial = leg W (TensorProduct.comm k _ _
        (Hopf.CyclicThree.rMatrix k ζ (gen k)) * Hopf.CyclicThree.rMatrix k ζ (gen k)) :=
      (map_mul (leg W) _ _).symm
    simp only [b, e]
    generalize TensorProduct.comm k _ _ (Hopf.CyclicThree.rMatrix k ζ (gen k)) *
      Hopf.CyclicThree.rMatrix k ζ (gen k) = r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add] using hx.add_right hy
    | tmul x y => exact key x _
  have ha : Commute ((ν * ν) ⊗ₜ[k] (1 : Module.End k (Multiplicative (ZMod 3) → k))) a := by
    simp only [a, functionMatrix]
    exact Commute.sum_right _ _ _ fun i _ => key _ _
  have h : (ν * ν) ⊗ₜ[k] 1 * (b * Ring.inverse a * Ring.inverse b * a) = 1 :=
    commutator_functions hζ W
  rw [← hu', ← hw, Ring.inverse_unit, Ring.inverse_unit] at h ⊢
  exact swapped_commutator_eq u w (hu' ▸ ha) (hw ▸ hb) h

/-- On the regular module `ν² A B⁻¹ A⁻¹ B = ν⁴` is not `1`. -/
theorem ribbon_sq_mul_swapped_commutator_ne_one :
    let W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3))) :=
      ⟨MonoidAlgebra k (Multiplicative (ZMod 3)), Algebra.lmul k _⟩
    let a := functionMatrix W
    let b := Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (translation k (Multiplicative (ZMod 3))) ((completion hζ).monodromy W trivial)
    let ν : Module.End k W.V := ((completion hζ).ribbon W trivial : Module.End k W.V)
    (ν * ν) ⊗ₜ[k] 1 * (a * Ring.inverse b * Ring.inverse a * b) ≠ 1 := by
  intro W a b ν h
  have he : a * Ring.inverse b * Ring.inverse a * b = (ν * ν) ⊗ₜ[k] 1 :=
    swapped_commutator_functions hζ W
  rw [he, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h
  set A := MonoidAlgebra k (Multiplicative (ZMod 3))
  have hv := (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen k)
    (gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k))
  set v := drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k))
  let φ : Module.End k (Multiplicative (ZMod 3) → k) →ₗ[k] k :=
    (LinearMap.proj 1).comp (LinearMap.applyₗ (1 : Multiplicative (ZMod 3) → k))
  have hv4 : v * v * (v * v) = 1 := by
    have e := congrArg (fun s => TensorProduct.rid k (Module.End k W.V)
      (φ.lTensor (Module.End k W.V) s) (1 : A)) h
    have hφ : φ 1 = 1 := rfl
    simp only [Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      hφ, one_smul] at e
    change v * (v * (v * (v * 1))) = (1 : A) at e
    rwa [mul_one, ← mul_assoc] at e
  set R := Hopf.CyclicThree.rMatrix k ζ (gen k)
  set Q := TensorProduct.comm k A A R * R
  have hRR : Q * Q = R := comm_rMatrix_mul_rMatrix_mul_self hζ (gen_pow_three k)
  have hQ : (Coalgebra.comul v * Q) * (Coalgebra.comul v * Q) *
      ((Coalgebra.comul v * Q) * (Coalgebra.comul v * Q)) = (1 : A ⊗[k] A) := by
    rw [hv.comul_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      hv4, Algebra.TensorProduct.one_def]
  have hd : (Coalgebra.comul v * Coalgebra.comul v) * (Coalgebra.comul v * Coalgebra.comul v) =
      (1 : A ⊗[k] A) := by
    rw [← Bialgebra.comul_mul, ← Bialgebra.comul_mul, hv4, Bialgebra.comul_one]
  rw [mul_mul_mul_comm _ Q _ Q, mul_mul_mul_comm _ (Q * Q) _ (Q * Q), hd, one_mul, hRR] at hQ
  have hQR : Q = R * R := by
    rw [show Q = TensorProduct.comm k A A R * R from rfl,
      show TensorProduct.comm k A A R = R from comm_rMatrix _ _]
  refine comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ ?_
  show Q * Q = 1
  rw [hQR, hQ, one_mul]

end Hopf.RibbonCompletion.CyclicThree

end
