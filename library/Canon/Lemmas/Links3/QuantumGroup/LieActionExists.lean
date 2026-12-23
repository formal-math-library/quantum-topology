/-
The action of the Lie algebra of a root datum on a weight representation at the parameter one
exists.
-/
import Canon.Lemmas.QuantumGroup.Classical.Braid
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.Published3.QuantumGroup.WeightRep

/-!
# The relations of the Lie algebra on a weight representation

At the parameter `1` the operators of a weight representation satisfy the relations of the Lie
algebra of the root datum.

* `Published3.QuantumGroup.WeightRep.coweight`: the operator of a coweight.
* `Published3.QuantumGroup.WeightRep.existsUnique_lieAction`: the action of the Lie algebra.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum
open _root_.QuantumGroup.ReductiveDatum.lieAlgebra (e f h mem_of_generators)

attribute [local instance 100] LieRing.ofAssociativeRing

section Relations

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {S : Type u} [CommRing S]

open Classical in
/-- The operator of a coweight `μ` on a weight representation: it multiplies the vectors of weight
`x` by the integer `⟨μ, x⟩`. -/
def coweight {q : Sˣ} (M : WeightRep D S q) (μ : X →+ ℤ) : Module.End S M.V :=
  DirectSum.toModule S X M.V (fun x => (μ x : S) • (M.weight x).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm.toLinearMap

/-- The operator of the coweight `μ` multiplies the vectors of weight `x` by `⟨μ, x⟩`. -/
theorem coweight_apply {q : Sˣ} (M : WeightRep D S q) (μ : X →+ ℤ) {x : X} {v : M.V}
    (hv : v ∈ M.weight x) : M.coweight μ v = (μ x : S) • v := by
  classical
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weight) M.isInternal).symm v =
      DirectSum.lof S X (fun x => M.weight x) x ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of M.weight x ⟨v, hv⟩).symm
  rw [coweight, LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

variable (M : WeightRep D S 1)

/-- The operators of the coweights add as the coweights do. -/
theorem coweight_add (μ ν : X →+ ℤ) : M.coweight (μ + ν) = M.coweight μ + M.coweight ν :=
  M.linearMap_ext fun x v hv => by
    rw [LinearMap.add_apply, M.coweight_apply _ hv, M.coweight_apply _ hv, M.coweight_apply _ hv,
      AddMonoidHom.add_apply, Int.cast_add, add_smul]

/-- The operators of the coweights commute. -/
theorem lie_coweight (μ ν : X →+ ℤ) : ⁅M.coweight μ, M.coweight ν⁆ = 0 :=
  M.linearMap_ext fun x v hv => by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      M.coweight_apply _ hv, M.coweight_apply _ hv, map_smul, map_smul, M.coweight_apply _ hv,
      M.coweight_apply _ hv, smul_comm, sub_self, LinearMap.zero_apply]

/-- The commutator of the operators of a coweight and of `E_i`. -/
theorem lie_coweight_E (μ : X →+ ℤ) (i : I) : ⁅M.coweight μ, M.E i⁆ = (μ (α i) : S) • M.E i :=
  M.linearMap_ext fun x v hv => by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      M.coweight_apply _ hv, M.coweight_apply _ (M.E_mem i x v hv), map_smul, ← sub_smul, map_add,
      Int.cast_add, add_sub_cancel_left, LinearMap.smul_apply]

/-- The commutator of the operators of a coweight and of `F_i`. -/
theorem lie_coweight_F (μ : X →+ ℤ) (i : I) : ⁅M.coweight μ, M.F i⁆ = -((μ (α i) : S) • M.F i) :=
  M.linearMap_ext fun x v hv => by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      M.coweight_apply _ hv, M.coweight_apply _ (M.F_mem i x v hv), map_smul, ← sub_smul, map_sub,
      Int.cast_sub, sub_sub_cancel_left, neg_smul, LinearMap.neg_apply, LinearMap.smul_apply]

/-- The commutator of `E_i` and `F_i` is the operator of the coroot. -/
theorem lie_E_F (i : I) : ⁅M.E i, M.F i⁆ = M.coweight (h i) :=
  M.linearMap_ext fun x v hv => by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      M.lie_self i x v hv, M.coweight_apply _ hv, one_pow, qInt_one_unit]

/-- The operators `E_i` and `F_j` commute for `i ≠ j`. -/
theorem lie_E_F_of_ne (i j : I) (hij : i ≠ j) : ⁅M.E i, M.F j⁆ = 0 := by
  rw [Ring.lie_def, M.lie_of_ne i j hij, sub_self]

/-- At the parameter `1` the elements `K_μ` act as the identity. -/
theorem K_eq_one (μ : X →+ ℤ) : M.K μ = 1 :=
  M.linearMap_ext fun x v hv => by
    rw [M.K_apply μ hv, one_zpow, Units.val_one, one_smul, Module.End.one_apply]

/-- At the parameter `1` the operator `E_i` acts on a tensor product as `E_i ⊗ 1 + 1 ⊗ E_i`. -/
theorem tensorE_eq (N : WeightRep D S 1) (i : I) :
    tensorE M N i = TensorProduct.map (M.E i) 1 + TensorProduct.map 1 (N.E i) := by
  rw [tensorE, K_eq_one]

/-- At the parameter `1` the operator `F_i` acts on a tensor product as `F_i ⊗ 1 + 1 ⊗ F_i`. -/
theorem tensorF_eq (N : WeightRep D S 1) (i : I) :
    tensorF M N i = TensorProduct.map (M.F i) 1 + TensorProduct.map 1 (N.F i) := by
  rw [tensorF, K_eq_one]

/-- The quantum Serre relations at the parameter `1` are those of Serre. -/
theorem ad_pow_eq_zero (k : Type*) [CommRing k] [Algebra k (Module.End S M.V)] {i j : I}
    {x : I → Module.End S M.V}
    (hx : qSerre S ((1 : Sˣ) ^ C.d i) (C.serreExp i j) (x i) (x j) = 0) :
    (LieAlgebra.ad k (Module.End S M.V) (x i) ^ C.serreExp i j) (x j) = 0 := by
  have h (n : ℕ) : (LieAlgebra.ad k (Module.End S M.V) (x i) ^ n) (x j) =
      (LieAlgebra.ad S (Module.End S M.V) (x i) ^ n) (x j) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, ih]
  rw [h, LieAlgebra.ad_eq_lmul_left_sub_lmul_right]
  rwa [one_pow, Classical.qSerre_one_eq_ad_pow] at hx

end Relations

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- A property of the members of the Lie algebra may be checked on the generators. -/
theorem lieAlgebra_induction {k : Type*} [Field k] [CharZero k] {p : G.lieAlgebra k → Prop}
    (hh : ∀ μ, p (h G k μ)) (he : ∀ i, p (e G k i)) (hf : ∀ i, p (f G k i))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : k) x, p x → p (c • x))
    (hlie : ∀ x y, p x → p y → p ⁅x, y⁆) (x : G.lieAlgebra k) : p x :=
  mem_of_generators G k
    { carrier := {x | p x}
      add_mem' := fun {x y} => hadd x y
      zero_mem' := lieAlgebra.h_zero G k ▸ hh 0
      smul_mem' := hsmul
      lie_mem' := fun {x y} => hlie x y } hh he hf x

/-- The Lie algebra acts on a weight representation at the parameter `1`, in only one way for given
actions of the generators. -/
theorem existsUnique_lieAction (k : Type*) [Field k] [CharZero k] {S : Type u} [CommRing S]
    [Algebra k S] (M : WeightRep G.coroot_root S 1) :
    ∃! ρ : G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S M.V,
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ i, ρ (e G k i) = M.E i ∧ ρ (f G k i) = M.F i) ∧
      ∀ (μ : Λ →+ ℤ) (x : Λ), ∀ v ∈ M.weight x, ρ (h G k μ) v = ((μ x : ℤ) : S) • v := by
  let _ : Algebra k (Module.End S M.V) := Algebra.compHom _ (algebraMap k S)
  let ρ : G.lieAlgebra k →ₗ⁅k⁆ Module.End S M.V :=
    lieAlgebra.lift G (AddMonoidHom.mk' M.coweight M.coweight_add) M.E M.F M.lie_coweight
      (fun μ i => (M.lie_coweight_E μ i).trans (by rw [Algebra.compHom_smul_def, map_intCast]))
      (fun μ i => (M.lie_coweight_F μ i).trans (by rw [Algebra.compHom_smul_def, map_intCast]))
      M.lie_E_F M.lie_E_F_of_ne (fun i j hij => M.ad_pow_eq_zero k (M.serre_E i j hij))
      fun i j hij => M.ad_pow_eq_zero k (M.serre_F i j hij)
  have he (i : I) : ρ (e G k i) = M.E i :=
    freeLift_freeE (AddMonoidHom.mk' M.coweight M.coweight_add) M.E M.F i
  have hf (i : I) : ρ (f G k i) = M.F i :=
    freeLift_freeF (AddMonoidHom.mk' M.coweight M.coweight_add) M.E M.F i
  have hh (μ : Λ →+ ℤ) : ρ (h G k μ) = M.coweight μ :=
    freeLift_freeH (AddMonoidHom.mk' M.coweight M.coweight_add) M.E M.F μ
  refine ⟨{ toFun := ρ, map_add' := map_add ρ, map_smul' := map_smul ρ },
    ⟨fun x y => ρ.map_lie x y, fun i => ⟨he i, hf i⟩, fun μ x v hv =>
      (LinearMap.congr_fun (hh μ) v).trans (M.coweight_apply μ hv)⟩, fun σ hσ => ?_⟩
  refine LinearMap.ext fun x => ?_
  induction x using lieAlgebra_induction with
  | hh μ =>
    exact M.linearMap_ext fun x v hv => (hσ.2.2 μ x v hv).trans
      ((LinearMap.congr_fun (hh μ) v).trans (M.coweight_apply μ hv)).symm
  | he i => exact (hσ.2.1 i).1.trans (he i).symm
  | hf i => exact (hσ.2.1 i).2.trans (hf i).symm
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]
  | hlie x y hx hy => rw [hσ.1, hx, hy]; exact (ρ.map_lie x y).symm

end Published3.QuantumGroup.WeightRep

end
