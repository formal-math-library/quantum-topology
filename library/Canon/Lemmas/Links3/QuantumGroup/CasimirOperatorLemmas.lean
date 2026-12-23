/-
Properties of the Casimir operator of a weight representation.
-/
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Links3.QuantumGroup.CasimirHighestWeight
import Canon.Lemmas.Links3.QuantumGroup.WeightRepLieAction
import Canon.Published3.QuantumGroup.CasimirOperator

/-!
# The Casimir operator of a weight representation

The Casimir operator of a representation of the Lie algebra `𝔤` of a root datum commutes with `𝔤`,
keeps the weights and multiplies the highest weight vectors of weight `μ` by `(μ, μ + 2ρ)`.  On a
tensor product it is `Ω ⊗ 1 + 1 ⊗ Ω + 2 t`, where `t` is the action of the Casimir tensor.

## Main results

* `Published3.QuantumGroup.IsCasimirOperator.commute`: it commutes with `𝔤`.
* `Published3.QuantumGroup.IsCasimirOperator.mem_weight`: it keeps the weights.
* `Published3.QuantumGroup.IsCasimirOperator.apply_highest`: its values on highest weight vectors.
* `Published3.QuantumGroup.IsCasimirOperator.tensorObj`: the Casimir operator on a tensor product.
* `Published3.QuantumGroup.eq_casimirTensor_iff`: it determines the action of the Casimir tensor.
-/

universe u

namespace Published3.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum TensorProduct

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type*} [Field k] [CharZero k] {S : Type u} [CommRing S]
  [Algebra k S] {κ : LinearMap.BilinForm k (G.lieAlgebra k)} {M N : WeightRep G.coroot_root S 1}

namespace IsCasimirOperator

variable {T : Module.End S M.V} (hT : IsCasimirOperator κ M T)
include hT

/-- **The Casimir operator commutes with the Lie algebra.** -/
theorem commute (x : G.lieAlgebra k) : Commute T (M.lieAction k x) := by
  rw [hT.eq_casimir]
  exact ReductiveLie.commute_casimirTensor M.lieAction_lie hT.lieInvariant
    (AddMonoidHom.mk' (fun t => LinearMap.mul' S (Module.End S M.V)
      (TensorProduct.map (M.lieAction k) (M.lieAction k) t)) fun s t => by rw [map_add, map_add])
    (fun x y => rfl) x

/-- The Casimir operator commutes with the operators `E_i`. -/
theorem mul_E (i : I) : T * M.E i = M.E i * T := by
  rw [← M.lieAction_e (k := k)]
  exact hT.commute _

/-- The Casimir operator commutes with the operators `F_i`. -/
theorem mul_F (i : I) : T * M.F i = M.F i * T := by
  rw [← M.lieAction_f (k := k)]
  exact hT.commute _

/-- **The Casimir operator keeps the weights.** -/
theorem mem_weight {x : Λ} {v : M.V} (hv : v ∈ M.weight x) : T v ∈ M.weight x :=
  (M.mem_weight_iff k).2 fun μ => by
    have h1 := LinearMap.congr_fun (hT.commute (lieAlgebra.h G k μ)) v
    rw [M.lieAction_h, Module.End.mul_apply, Module.End.mul_apply, M.coweight_apply μ hv,
      map_smul] at h1
    exact h1.symm

/-- **The Casimir operator on a highest weight vector** of weight `μ` is the multiplication by
`(μ, μ + 2ρ)`, where `(x, y)` is the form on the weights that the form on the Lie algebra gives. -/
theorem apply_highest {w : Λ →+ G.lieAlgebra k}
    (hw : ∀ x, w x ∈ Submodule.span k (Set.range (lieAlgebra.h G k)))
    (hwμ : ∀ (x : Λ) (μ : Λ →+ ℤ), κ (w x) (lieAlgebra.h G k μ) = (μ x : k)) {B : Λ →+ Λ →+ S}
    (hB : ∀ x y, B x y = algebraMap k S (κ (w x) (w y))) {x : Λ} {v : M.V} (hv : v ∈ M.weight x)
    (h0 : ∀ i, M.E i v = 0) : T v = casimirValue G.cartan G.root B x • v := by
  rw [hT.eq_casimir, casimirValue, hB]
  exact ReductiveLie.casimirTensor_apply_highest M.lieAction_lie
    (fun i => by rw [M.lieAction_e, h0]) hT.nondegenerate hT.lieInvariant hT.isSymm hw hwμ
    (fun ν => by rw [M.lieAction_h, M.coweight_apply ν hv])
    (AddMonoidHom.mk' (fun t => LinearMap.mul' S (Module.End S M.V)
      (TensorProduct.map (M.lieAction k) (M.lieAction k) t) v) fun s t => by
        rw [map_add, map_add, LinearMap.add_apply])
    fun x y => rfl

end IsCasimirOperator

section Tensor

/-- The action of a tensor on a tensor product of representations. -/
theorem WeightRep.mul_map_eq_add
    {ρ : G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S (M.V ⊗[S] N.V)}
    (hρ : ∀ x, ρ x = TensorProduct.map (M.lieAction k x) 1 + TensorProduct.map 1 (N.lieAction k x))
    (s : G.lieAlgebra k ⊗[k] G.lieAlgebra k) :
    LinearMap.mul' S (Module.End S (M.V ⊗[S] N.V)) (TensorProduct.map ρ ρ s) =
      (LinearMap.mul' S (Module.End S M.V)
        (TensorProduct.map (M.lieAction k) (M.lieAction k) s)).rTensor N.V +
      (LinearMap.mul' S (Module.End S N.V)
        (TensorProduct.map (N.lieAction k) (N.lieAction k) s)).lTensor M.V +
      (TensorProduct.homTensorHomMap (RingHom.id S) M.V N.V M.V N.V
        (TensorProduct.map (M.lieAction k) (N.lieAction k) s) +
      TensorProduct.homTensorHomMap (RingHom.id S) M.V N.V M.V N.V
        (TensorProduct.map (M.lieAction k) (N.lieAction k) (TensorProduct.comm k _ _ s))) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    refine TensorProduct.ext' fun v w => ?_
    simp [hρ]
    abel
  | add s t hs ht =>
    simp only [map_add, hs, ht, LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel

/-- **The Casimir operator on a tensor product** is `Ω ⊗ 1 + 1 ⊗ Ω + 2 t`, where `t` is the action
of the Casimir tensor. -/
theorem IsCasimirOperator.tensorObj {A : Module.End S M.V} (hA : IsCasimirOperator κ M A)
    {B : Module.End S N.V} (hB : IsCasimirOperator κ N B) :
    IsCasimirOperator κ (WeightRep.tensorObj M N) (A.rTensor N.V + B.lTensor M.V +
      (2 : S) • TensorProduct.homTensorHomMap (RingHom.id S) M.V N.V M.V N.V
        (TensorProduct.map (M.lieAction k) (N.lieAction k) (LieAlgebra.casimirTensor κ))) where
  isSymm := hA.isSymm
  nondegenerate := hA.nondegenerate
  lieInvariant := hA.lieInvariant
  eq_casimir := by
    refine Eq.trans ?_ (WeightRep.mul_map_eq_add (M.lieAction_tensorObj N) _).symm
    rw [hA.eq_casimir, hB.eq_casimir, ← LieAlgebra.casimirTensor_flip_eq_comm,
      show κ.flip = κ from LinearMap.ext₂ fun x y => hA.isSymm.eq y x, two_smul]

/-- The action of the Casimir tensor is determined by the Casimir operators on the two factors and
on their tensor product. -/
theorem eq_casimirTensor_iff {T : Module.End S (M.V ⊗[S] N.V)} {A : Module.End S M.V}
    (hA : IsCasimirOperator κ M A) {B : Module.End S N.V} (hB : IsCasimirOperator κ N B) :
    T = TensorProduct.homTensorHomMap (RingHom.id S) M.V N.V M.V N.V
        (TensorProduct.map (M.lieAction k) (N.lieAction k) (LieAlgebra.casimirTensor κ)) ↔
      IsCasimirOperator κ (WeightRep.tensorObj M N)
        (A.rTensor N.V + B.lTensor M.V + (2 : S) • T) := by
  refine ⟨fun hT => hT ▸ hA.tensorObj hB, fun hT => ?_⟩
  have h2 : IsUnit (2 : S) := by
    rw [← map_ofNat (algebraMap k S)]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map _
  exact h2.smul_left_cancel.1 (add_left_cancel
    (hT.eq_casimir.trans (hA.tensorObj hB).eq_casimir.symm))

end Tensor

end Published3.QuantumGroup
