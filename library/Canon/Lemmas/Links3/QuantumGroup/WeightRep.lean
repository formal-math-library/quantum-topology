/-
The relations of the quantum group for the operators on a tensor product of weight
representations.
-/
import Canon.Published3.QuantumGroup.WeightRep
import Canon.Lemmas.LinearAlgebra.TensorGrading
import Canon.Lemmas.QuantumGroup.HopfRelations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Lemmas on weight representations of a quantum group

* `WeightRep.K_mul_E`, `WeightRep.K_mul_F`: the elements `K_μ` commute with the `E_i` and the `F_i`
  up to powers of `q`.
* `WeightRep.tensor_lie_self`, `WeightRep.tensor_lie_of_ne`, `WeightRep.tensor_serre_E`,
  `WeightRep.tensor_serre_F`: the operators `WeightRep.tensorE` and `WeightRep.tensorF` on a tensor
  product satisfy the relations of the quantum group.
-/

universe u

open TensorProduct

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  (M N : WeightRep D k q)

/-- The element `K_0` acts as the identity. -/
theorem K_zero : M.K 0 = 1 :=
  M.linearMap_ext fun x v hv => by
    rw [M.K_apply 0 hv, AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul,
      Module.End.one_apply]

/-- The elements `K_μ` multiply as the coweights `μ` add. -/
theorem K_mul_K (μ ν : X →+ ℤ) : M.K μ * M.K ν = M.K (μ + ν) :=
  M.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, M.K_apply ν hv, map_smul, M.K_apply μ hv, M.K_apply (μ + ν) hv,
      smul_smul, ← Units.val_mul, ← zpow_add, AddMonoidHom.add_apply, add_comm]

/-- The elements `K_μ` commute with each other. -/
theorem K_comm (μ ν : X →+ ℤ) : M.K μ * M.K ν = M.K ν * M.K μ := by
  rw [K_mul_K, K_mul_K, add_comm]

/-- The relation `K_μ E_i = q ^ ⟨μ, α i⟩ E_i K_μ`. -/
theorem K_mul_E (μ : X →+ ℤ) (i : I) :
    M.K μ * M.E i = ((q ^ μ (α i) : kˣ) : k) • (M.E i * M.K μ) :=
  M.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, M.K_apply μ (M.E_mem i x v hv), LinearMap.smul_apply,
      Module.End.mul_apply, M.K_apply μ hv, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      map_add, add_comm]

/-- The relation `K_μ F_i = q ^ (-⟨μ, α i⟩) F_i K_μ`. -/
theorem K_mul_F (μ : X →+ ℤ) (i : I) :
    M.K μ * M.F i = ((q ^ (-μ (α i)) : kˣ) : k) • (M.F i * M.K μ) :=
  M.linearMap_ext fun x v hv => by
    rw [Module.End.mul_apply, M.K_apply μ (M.F_mem i x v hv), LinearMap.smul_apply,
      Module.End.mul_apply, M.K_apply μ hv, map_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      map_sub, sub_eq_neg_add]

include D in
/-- The pairing `⟨d i • h i, α j⟩ = d i * a i j` is symmetric. -/
theorem coweight_root_comm (i j : I) : (C.d i • h i) (α j) = (C.d j • h j) (α i) := by
  rw [AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, D, D, nsmul_eq_mul, nsmul_eq_mul]
  exact C.symm i j

/-- The operator of `E_i` on a tensor product raises the weight by `α i`. -/
theorem tensor_E_mem (i : I) {x : X} {t : M.V ⊗[k] N.V}
    (ht : t ∈ Submodule.tensorGrading M.weight N.weight x) :
    tensorE M N i t ∈ Submodule.tensorGrading M.weight N.weight (x + α i) := by
  refine Submodule.tensorGrading_induction (p := fun t =>
    tensorE M N i t ∈ Submodule.tensorGrading M.weight N.weight (x + α i)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [tensorE, LinearMap.add_apply, map_tmul, map_tmul, Module.End.one_apply, N.K_apply _ hw,
      tmul_smul]
    refine add_mem (Submodule.smul_mem _ _ ?_) ?_
    · rw [add_right_comm]
      exact Submodule.tmul_mem_tensorGrading (M.E_mem i a v hv) hw
    · rw [add_assoc]
      exact Submodule.tmul_mem_tensorGrading hv (N.E_mem i b w hw)
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact Submodule.smul_mem _ c ht

/-- The operator of `F_i` on a tensor product lowers the weight by `α i`. -/
theorem tensor_F_mem (i : I) {x : X} {t : M.V ⊗[k] N.V}
    (ht : t ∈ Submodule.tensorGrading M.weight N.weight x) :
    tensorF M N i t ∈ Submodule.tensorGrading M.weight N.weight (x - α i) := by
  refine Submodule.tensorGrading_induction (p := fun t =>
    tensorF M N i t ∈ Submodule.tensorGrading M.weight N.weight (x - α i)) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [tensorF, LinearMap.add_apply, map_tmul, map_tmul, Module.End.one_apply, M.K_apply _ hv,
      ← smul_tmul']
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rw [add_sub_right_comm]
      exact Submodule.tmul_mem_tensorGrading (M.F_mem i a v hv) hw
    · rw [add_sub_assoc]
      exact Submodule.tmul_mem_tensorGrading hv (N.F_mem i b w hw)
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact Submodule.smul_mem _ c ht

/-- The commutator of the operators of `E_i` and `F_j` on a tensor product is
`[E_i, F_j] ⊗ K_i + K_j⁻¹ ⊗ [E_i, F_j]`. -/
theorem tensor_lie (i j : I) :
    tensorE M N i * tensorF M N j - tensorF M N j * tensorE M N i =
      (map (M.E i * M.F j) (N.K (C.d i • h i)) - map (M.F j * M.E i) (N.K (C.d i • h i))) +
        (map (M.K (-(C.d j • h j))) (N.E i * N.F j) -
          map (M.K (-(C.d j • h j))) (N.F j * N.E i)) := by
  have h1 : M.K (-(C.d j • h j)) * M.E i =
      ((q ^ (-(C.d j • h j) (α i)) : kˣ) : k) • (M.E i * M.K (-(C.d j • h j))) := by
    rw [K_mul_E, AddMonoidHom.neg_apply]
  have h2 : N.K (C.d i • h i) * N.F j =
      ((q ^ (-(C.d j • h j) (α i)) : kˣ) : k) • (N.F j * N.K (C.d i • h i)) := by
    rw [K_mul_F, coweight_root_comm (D := D) i j]
  simp only [tensorE, tensorF, mul_add, add_mul, ← TensorProduct.map_mul, one_mul, mul_one]
  rw [h1, h2, TensorProduct.map_smul_left, TensorProduct.map_smul_right]
  abel

/-- A power of `q` with exponent `d i • z` is a power of `q_i = q ^ d i`. -/
theorem zpow_d_smul (i : I) (z : ℤ) : (q ^ (C.d i • z) : kˣ) = (q ^ C.d i) ^ z := by
  rw [nsmul_eq_mul, zpow_mul, zpow_natCast]

/-- The commutator of the operators of `E_i` and `F_i` on a tensor product multiplies the tensors of
weight `x` by the quantum integer `[⟨h i, x⟩]`. -/
theorem tensor_lie_self (i : I) {x : X} {t : M.V ⊗[k] N.V}
    (ht : t ∈ Submodule.tensorGrading M.weight N.weight x) :
    tensorE M N i (tensorF M N i t) - tensorF M N i (tensorE M N i t) =
      qInt (q ^ C.d i) (h i x) • t := by
  have e := LinearMap.congr_fun (tensor_lie M N i i) t
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at e
  rw [e]
  refine Submodule.tensorGrading_induction (p := fun t =>
    ((map (M.E i * M.F i) (N.K (C.d i • h i)) - map (M.F i * M.E i) (N.K (C.d i • h i))) +
        (map (M.K (-(C.d i • h i))) (N.E i * N.F i) -
          map (M.K (-(C.d i • h i))) (N.F i * N.E i))) t = qInt (q ^ C.d i) (h i x) • t)
    ?_ ?_ ?_ ?_ ht
  · rw [map_zero, smul_zero]
  · rintro a b rfl v hv w hw
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, map_tmul, map_tmul,
      map_tmul, map_tmul, ← sub_tmul, ← tmul_sub, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.mul_apply, M.lie_self i a v hv, N.lie_self i b w hw,
      M.K_apply _ hv, N.K_apply _ hw, smul_tmul_smul, smul_tmul_smul, ← add_smul, map_add,
      qInt_add, AddMonoidHom.neg_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply,
      zpow_d_smul, ← smul_neg, zpow_d_smul, mul_comm (qInt _ _)]
  · intro s t hs ht
    rw [map_add, hs, ht, smul_add]
  · intro c t ht
    rw [map_smul, ht, smul_comm]

/-- The operators of `E_i` and `F_j` on a tensor product commute for `i ≠ j`. -/
theorem tensor_lie_of_ne (i j : I) (hij : i ≠ j) :
    tensorE M N i * tensorF M N j = tensorF M N j * tensorE M N i := by
  rw [← sub_eq_zero, tensor_lie, M.lie_of_ne i j hij, N.lie_of_ne i j hij, sub_self, sub_self,
    add_zero]

/-- The operators of the `E_i` on a tensor product satisfy the quantum Serre relations. -/
theorem tensor_serre_E (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (tensorE M N i) (tensorE M N j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := Uq.serreExp_eq (C := C) hij
  have hM := M.serre_E i j hij
  have hN := N.serre_E i j hij
  rw [hm] at hM hN ⊢
  have hxy : map (M.E i) (N.K (C.d i • h i)) * map 1 (N.E i) =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        (map 1 (N.E i) * map (M.E i) (N.K (C.d i • h i))) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_E,
      AddMonoidHom.nsmul_apply, D, C.cartan_diag, zpow_d_smul, TensorProduct.map_smul_right]
  have hxw : map (M.E i) (N.K (C.d i • h i)) * map 1 (N.E j) =
      (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) •
        (map 1 (N.E j) * map (M.E i) (N.K (C.d i • h i))) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_E,
      AddMonoidHom.nsmul_apply, D, zpow_d_smul, hm', neg_neg, TensorProduct.map_smul_right]
  have hyz : map 1 (N.E i) * map (M.E j) (N.K (C.d j • h j)) =
      (((q ^ C.d i) ^ (m : ℤ) : kˣ) : k) •
        (map (M.E j) (N.K (C.d j • h j)) * map 1 (N.E i)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_E,
      ← coweight_root_comm (D := D), AddMonoidHom.nsmul_apply, D, zpow_d_smul, hm',
      TensorProduct.map_smul_right, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul]
  have t1 : qSerre k (q ^ C.d i) (m + 1) (map (M.E i) (N.K (C.d i • h i)))
      (map (M.E j) (N.K (C.d j • h j))) = 0 := by
    have e : ∀ l, map (M.E l) (N.K (C.d l • h l)) = map (M.E l) 1 * map 1 (N.K (C.d l • h l)) :=
      fun l => by rw [← TensorProduct.map_mul, mul_one, one_mul]
    rw [e i, e j]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ (m + 1) ?_ ?_ ?_ ?_ ?_
    · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
        one_mul]
    · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
        one_mul]
    · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
        one_mul]
    · rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, K_comm]
    · have e := map_qSerre (Module.End.rTensorAlgHom k M.V N.V) (q ^ C.d i) (m + 1) (M.E i) (M.E j)
      rw [hM, map_zero] at e
      exact e.symm
  have t2 : qSerre k (q ^ C.d i) (m + 1) (map (1 : Module.End k M.V) (N.E i))
      (map (1 : Module.End k M.V) (N.E j)) = 0 := by
    have e := map_qSerre (Module.End.lTensorAlgHom k N.V M.V) (q ^ C.d i) (m + 1) (N.E i) (N.E j)
    rw [hN, map_zero] at e
    exact e.symm
  rw [tensorE, tensorE, qSerre_add_add _ m hxy hxw hyz, t1, t2, add_zero]

/-- The operators of the `F_i` on a tensor product satisfy the quantum Serre relations. -/
theorem tensor_serre_F (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (tensorF M N i) (tensorF M N j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := Uq.serreExp_eq (C := C) hij
  have hM := M.serre_F i j hij
  have hN := N.serre_F i j hij
  rw [hm] at hM hN ⊢
  have hxy : map (M.K (-(C.d i • h i))) (N.F i) * map (M.F i) 1 =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        (map (M.F i) 1 * map (M.K (-(C.d i • h i))) (N.F i)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_F,
      AddMonoidHom.neg_apply, neg_neg, AddMonoidHom.nsmul_apply, D, C.cartan_diag, zpow_d_smul,
      TensorProduct.map_smul_left]
  have hxw : map (M.K (-(C.d i • h i))) (N.F i) * map (M.F j) 1 =
      (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) •
        (map (M.F j) 1 * map (M.K (-(C.d i • h i))) (N.F i)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_F,
      AddMonoidHom.neg_apply, neg_neg, AddMonoidHom.nsmul_apply, D, zpow_d_smul, hm', neg_neg,
      TensorProduct.map_smul_left]
  have hyz : map (M.F i) 1 * map (M.K (-(C.d j • h j))) (N.F j) =
      (((q ^ C.d i) ^ (m : ℤ) : kˣ) : k) •
        (map (M.K (-(C.d j • h j))) (N.F j) * map (M.F i) 1) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, K_mul_F,
      AddMonoidHom.neg_apply, neg_neg, ← coweight_root_comm (D := D), AddMonoidHom.nsmul_apply, D,
      zpow_d_smul, hm', TensorProduct.map_smul_left, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have t1 : qSerre k (q ^ C.d i) (m + 1) (map (M.K (-(C.d i • h i))) (N.F i))
      (map (M.K (-(C.d j • h j))) (N.F j)) = 0 := by
    have e : ∀ l, map (M.K (-(C.d l • h l))) (N.F l) =
        map 1 (N.F l) * map (M.K (-(C.d l • h l))) 1 :=
      fun l => by rw [← TensorProduct.map_mul, mul_one, one_mul]
    rw [e i, e j]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ (m + 1) ?_ ?_ ?_ ?_ ?_
    · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
        one_mul]
    · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
        one_mul]
    · rw [one_smul, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one, mul_one,
        one_mul]
    · rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, K_comm]
    · have e := map_qSerre (Module.End.lTensorAlgHom k N.V M.V) (q ^ C.d i) (m + 1) (N.F i) (N.F j)
      rw [hN, map_zero] at e
      exact e.symm
  have t2 : qSerre k (q ^ C.d i) (m + 1) (map (M.F i) (1 : Module.End k N.V))
      (map (M.F j) (1 : Module.End k N.V)) = 0 := by
    have e := map_qSerre (Module.End.rTensorAlgHom k M.V N.V) (q ^ C.d i) (m + 1) (M.F i) (M.F j)
    rw [hM, map_zero] at e
    exact e.symm
  rw [tensorF, tensorF, add_comm (map (M.F i) 1), add_comm (map (M.F j) 1),
    qSerre_add_add _ m hxy hxw hyz, t1, t2, add_zero]

end Published3.QuantumGroup.WeightRep

end
