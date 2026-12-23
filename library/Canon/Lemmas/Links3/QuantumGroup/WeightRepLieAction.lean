/-
Weight representations at the parameter one and representations of a Lie algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.LieWeightRep
import Canon.Published3.QuantumGroup.WeightRepLieAction
import Canon.Published3.QuantumGroup.WeightRepTensorObj

/-!
# The action of the Lie algebra on a weight representation

* `Published3.QuantumGroup.WeightRep.lieAction_lie`: brackets act as commutators.
* `Published3.QuantumGroup.WeightRep.lieAction_tensorObj`: the action on a tensor product.
* `Published3.QuantumGroup.WeightRep.mem_homSubmodule_iff`: the morphisms of weight representations
  are the linear maps that commute with the Lie algebra.
* `Published3.QuantumGroup.WeightRep.lieAction_ofLieHom`: the action on the weight representation of
  a representation of the Lie algebra.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup
open _root_.QuantumGroup.ReductiveDatum.lieAlgebra (e f h)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

section Values

variable {k : Type*} [Field k] [CharZero k] {S : Type u} [CommRing S] [Algebra k S]
  (M N : WeightRep G.coroot_root S 1)

/-- The generator `e_i` acts as `E_i`. -/
theorem lieAction_e (i : I) : M.lieAction k (e G k i) = M.E i :=
  ((Exists.choose_spec (M.existsUnique_lieAction k).exists).2.1 i).1

/-- The generator `f_i` acts as `F_i`. -/
theorem lieAction_f (i : I) : M.lieAction k (f G k i) = M.F i :=
  ((Exists.choose_spec (M.existsUnique_lieAction k).exists).2.1 i).2

/-- The element `h_μ` acts as the operator of the coweight `μ`. -/
theorem lieAction_h (μ : Λ →+ ℤ) : M.lieAction k (h G k μ) = M.coweight μ :=
  M.linearMap_ext fun x v hv =>
    ((Exists.choose_spec (M.existsUnique_lieAction k).exists).2.2 μ x v hv).trans
      (M.coweight_apply μ hv).symm

/-- Brackets act as commutators. -/
theorem lieAction_lie (x y : G.lieAlgebra k) :
    M.lieAction k ⁅x, y⁆ = M.lieAction k x * M.lieAction k y - M.lieAction k y * M.lieAction k x :=
  (Exists.choose_spec (M.existsUnique_lieAction k).exists).1 x y

open TensorProduct in
/-- The operator of a coweight on a tensor product. -/
theorem coweight_tensorObj (μ : Λ →+ ℤ) : (tensorObj M N).coweight μ =
    (TensorProduct.map (M.coweight μ) 1 + TensorProduct.map 1 (N.coweight μ) :
      Module.End S (M.V ⊗[S] N.V)) :=
  (tensorObj M N).linearMap_ext fun x t ht => by
    refine ((tensorObj M N).coweight_apply μ ht).trans ?_
    refine Submodule.tensorGrading_induction (p := fun t => ((μ x : ℤ) : S) • t =
      (TensorProduct.map (M.coweight μ) 1 + TensorProduct.map 1 (N.coweight μ) :
        Module.End S (M.V ⊗[S] N.V)) t) ?_ ?_ ?_ ?_ ht
    · rw [map_zero, smul_zero]
    · rintro a b rfl v hv w hw
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        M.coweight_apply μ hv, N.coweight_apply μ hw, Module.End.one_apply, Module.End.one_apply,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, map_add, Int.cast_add]
    · intro s t hs ht
      rw [smul_add, hs, ht, map_add]
    · intro c t ht
      rw [smul_comm, ht, map_smul]

open TensorProduct in
/-- The Lie algebra acts on a tensor product through `x ⊗ 1 + 1 ⊗ x`. -/
theorem lieAction_tensorObj (x : G.lieAlgebra k) :
    (tensorObj M N).lieAction k x =
      (TensorProduct.map (M.lieAction k x) 1 + TensorProduct.map 1 (N.lieAction k x) :
        Module.End S (M.V ⊗[S] N.V)) := by
  let T : G.lieAlgebra k →ₛₗ[algebraMap k S] Module.End S (M.V ⊗[S] N.V) :=
    (tensorObj M N).lieAction k
  change T x = _
  induction x using lieAlgebra_induction with
  | hh μ => rw [lieAction_h, lieAction_h, ← coweight_tensorObj]; exact (tensorObj M N).lieAction_h μ
  | he i =>
    rw [lieAction_e, lieAction_e]
    exact ((tensorObj M N).lieAction_e i).trans (M.tensorE_eq N i)
  | hf i =>
    rw [lieAction_f, lieAction_f]
    exact ((tensorObj M N).lieAction_f i).trans (M.tensorF_eq N i)
  | hadd x y hx hy =>
    rw [map_add, hx, hy, map_add, map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]
    abel
  | hsmul c x hx =>
    rw [map_smulₛₗ, hx, map_smulₛₗ, map_smulₛₗ, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_add]
  | hlie x y hx hy =>
    have h1 : T ⁅x, y⁆ = T x * T y - T y * T x := (tensorObj M N).lieAction_lie x y
    rw [h1, hx, hy, lieAction_lie, lieAction_lie]
    refine TensorProduct.ext' fun v w => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      TensorProduct.map_tmul, Module.End.one_apply, map_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]
    abel

variable (k) in
include k in
/-- The vectors of weight `x` are those that each `h_μ` multiplies by `⟨μ, x⟩`. -/
theorem mem_weight_iff {x : Λ} {v : M.V} :
    v ∈ M.weight x ↔ ∀ μ : Λ →+ ℤ, M.coweight μ v = ((μ x : ℤ) : S) • v := by
  classical
  refine ⟨fun hv μ => M.coweight_apply μ hv, fun hv => ?_⟩
  let _ : DirectSum.Decomposition M.weight := M.isInternal.chooseDecomposition
  have h0 (y : Λ) (hy : y ≠ x) : (DirectSum.decompose M.weight v y : M.V) = 0 := by
    obtain ⟨μ, hμ⟩ : ∃ μ : Λ →+ ℤ, μ (y - x) ≠ 0 := by
      by_contra! h
      refine hy (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℤ (y - x)).1 fun φ => ?_))
      exact h φ.toAddMonoidHom
    let P : Module.End S M.V := (M.weight y).subtype ∘ₗ DirectSum.component S Λ _ y ∘ₗ
      (DirectSum.decomposeLinearEquiv M.weight).toLinearMap
    have hP : P ∘ₗ M.coweight μ = ((μ y : ℤ) : S) • P := M.linearMap_ext fun z w hw => by
      rw [LinearMap.comp_apply, M.coweight_apply μ hw, map_smul, LinearMap.smul_apply]
      by_cases hz : z = y
      · rw [hz]
      · have h1 : P w = 0 := DirectSum.decompose_of_mem_ne M.weight hw hz
        rw [h1, smul_zero, smul_zero]
    have h1 := LinearMap.congr_fun hP v
    rw [LinearMap.comp_apply, hv, map_smul, LinearMap.smul_apply, eq_comm, ← sub_eq_zero,
      ← sub_smul, ← Int.cast_sub, ← map_sub] at h1
    have hu : IsUnit ((μ (y - x) : ℤ) : S) := by
      rw [← map_intCast (algebraMap k S)]
      exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hμ)).map _
    exact hu.smul_eq_zero.1 h1
  rw [← DirectSum.sum_support_decompose M.weight v]
  refine Submodule.sum_mem _ fun y _ => ?_
  by_cases hy : y = x
  · exact hy ▸ SetLike.coe_mem _
  · rw [h0 y hy]
    exact zero_mem _

variable {M N} in
/-- The morphisms of weight representations are the linear maps that commute with the Lie algebra.
-/
theorem mem_homSubmodule_iff {φ : M.V →ₗ[S] N.V} : φ ∈ homSubmodule M N ↔
    ∀ x : G.lieAlgebra k, φ ∘ₗ M.lieAction k x = N.lieAction k x ∘ₗ φ := by
  refine ⟨fun hφ x => ?_, fun hφ => ⟨fun i => ?_, fun i => ?_, fun x v hv => ?_⟩⟩
  · induction x using lieAlgebra_induction with
    | hh μ =>
      refine M.linearMap_ext fun x v hv => ?_
      rw [lieAction_h, lieAction_h, LinearMap.comp_apply, LinearMap.comp_apply,
        M.coweight_apply μ hv, N.coweight_apply μ (hφ.2.2 x v hv), map_smul]
    | he i => rw [lieAction_e, lieAction_e, hφ.1]
    | hf i => rw [lieAction_f, lieAction_f, hφ.2.1]
    | hadd x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | hsmul c x hx => rw [map_smulₛₗ, map_smulₛₗ, LinearMap.comp_smul, LinearMap.smul_comp, hx]
    | hlie x y hx hy =>
      have h1 (v : M.V) : φ (M.lieAction k x v) = N.lieAction k x (φ v) := LinearMap.congr_fun hx v
      have h2 (v : M.V) : φ (M.lieAction k y v) = N.lieAction k y (φ v) := LinearMap.congr_fun hy v
      refine LinearMap.ext fun v => ?_
      simp only [lieAction_lie, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply,
        map_sub, h1, h2]
  · rw [← lieAction_e (k := k), hφ, lieAction_e]
  · rw [← lieAction_f (k := k), hφ, lieAction_f]
  · refine (mem_weight_iff k N).2 fun μ => ?_
    have h1 := LinearMap.congr_fun (hφ (h G k μ)) v
    rw [lieAction_h, lieAction_h, LinearMap.comp_apply, LinearMap.comp_apply,
      M.coweight_apply μ hv, map_smul] at h1
    exact h1.symm

end Values

section OfLieHom

variable {k : Type u} [Field k] [CharZero k] {V : Type u} [AddCommGroup V] [Module k V]
  (ρ : G.lieAlgebra k →ₗ⁅k⁆ Module.End k V)

/-- The Lie algebra acts on the weight representation of a representation as it does on the latter.
-/
theorem lieAction_ofLieHom (hρ : ⨆ x, lieWeightSpace ρ x = ⊤) (x : G.lieAlgebra k) :
    (ofLieHom ρ hρ).lieAction k x = ρ x := by
  induction x using lieAlgebra_induction with
  | hh μ =>
    refine (lieAction_h _ μ).trans ((ofLieHom ρ hρ).linearMap_ext fun x v hv => ?_)
    rw [coweight_apply _ μ hv]
    exact ((mem_lieWeightSpace (ρ := ρ)).1 hv μ).symm
  | he i => exact lieAction_e _ i
  | hf i => exact lieAction_f _ i
  | hadd x y hx hy => rw [map_add, hx, hy]; exact (map_add ρ x y).symm
  | hsmul c x hx => rw [map_smulₛₗ, hx]; exact (map_smul ρ c x).symm
  | hlie x y hx hy => rw [lieAction_lie, hx, hy]; exact (LieHom.map_lie ρ x y).symm

end OfLieHom

end Published3.QuantumGroup.WeightRep

end
