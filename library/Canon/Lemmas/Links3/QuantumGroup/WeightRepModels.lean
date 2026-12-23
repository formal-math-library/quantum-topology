/-
Models of weight representations: modules over the quantum group, and weight modules of quantum
`sl₂`.
-/
import Canon.Lemmas.Links3.QuantumGroup.RootDatumExamples
import Canon.Lemmas.Links3.QuantumGroup.WeightRep
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Canon.Lemmas.QuantumSl2.WeightModule

/-!
# Models of weight representations

* `WeightRep.toUq M`: a weight representation over a field, as a module over the quantum group
  `QuantumGroup.Uq`.
* `WeightRep.ofUq`: a module over the quantum group with a decomposition into weight spaces, as a
  weight representation.
* `WeightRep.ofMatrix M`: a weight module of quantum `sl₂` given by matrices, as a weight
  representation of the root datum of `SL₂`.
* `WeightRep.tensorE_apply_tmul`, `WeightRep.tensorF_apply_tmul`: the operators of the generators on
  tensors of weight vectors.
* `WeightRep.exists_basis_vectorRep`: the weight basis of the vector representation of `SL₂`.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- For a unit `v` of a field with `v ^ 2 ≠ 1`, the difference `v - v⁻¹` is not zero. -/
theorem sub_inv_ne_zero {v : kˣ} (hv : v ^ 2 ≠ 1) : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := fun e =>
  hv (by rw [pow_two, ← eq_inv_iff_mul_eq_one]; exact Units.ext (sub_eq_zero.1 e))

/-- The commutator of `E_i` and `F_i` on a weight representation over a field is
`(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`. -/
theorem lie_eq_smul_K (M : WeightRep D k q) (i : I) (hq : (q ^ C.d i) ^ 2 ≠ 1) :
    M.E i * M.F i - M.F i * M.E i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (M.K (C.d i • h i) - M.K (-(C.d i • h i))) :=
  M.linearMap_ext fun x v hv => by
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, M.lie_self i x v hv,
      LinearMap.smul_apply, LinearMap.sub_apply, M.K_apply _ hv, M.K_apply _ hv, ← sub_smul,
      smul_smul, AddMonoidHom.neg_apply, AddMonoidHom.nsmul_apply, zpow_d_smul, ← smul_neg,
      zpow_d_smul, ← sub_inv_mul_qInt, inv_mul_cancel_left₀ (sub_inv_ne_zero hq)]

/-- A weight representation over a field with `q_i ^ 2 ≠ 1` for all `i`, as a module over the
quantum group: `E_i`, `F_i` and `K_μ` act by the operators of the same name. -/
def toUq (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) :
    Uq k q (coweightLattice D) →ₐ[k] Module.End k M.V :=
  Uq.lift M.E M.F M.K M.K_zero M.K_mul_K M.K_mul_E M.K_mul_F
    (fun i => M.lie_eq_smul_K i (hq i)) M.lie_of_ne M.serre_E M.serre_F

/-- The generator `E_i` of the quantum group acts on a weight representation by `E_i`. -/
theorem toUq_E (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (i : I) :
    M.toUq hq (Uq.E k q (coweightLattice D) i) = M.E i :=
  Uq.lift_E ..

/-- The generator `F_i` of the quantum group acts on a weight representation by `F_i`. -/
theorem toUq_F (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (i : I) :
    M.toUq hq (Uq.F k q (coweightLattice D) i) = M.F i :=
  Uq.lift_F ..

/-- The generator `K_μ` of the quantum group acts on a weight representation by `K_μ`. -/
theorem toUq_K (M : WeightRep D k q) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1) (μ : X →+ ℤ) :
    M.toUq hq (Uq.K k q (coweightLattice D) μ) = M.K μ :=
  Uq.lift_K ..

/-- A module over the quantum group with a decomposition into weight spaces, on which `K_i` acts by
`q_i ^ ⟨h i, x⟩` and which `E_i`, `F_i` shift by `α i` and `-α i`, as a weight representation. -/
def ofUq {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (hq : ∀ i, (q ^ C.d i) ^ 2 ≠ 1)
    {V : Type u} [AddCommGroup V] [Module k V] (ρ : Uq k q R →ₐ[k] Module.End k V)
    (W : X → Submodule k V) (hW : iSupIndep W) (hW' : ⨆ x, W x = ⊤)
    (hK : ∀ i x, ∀ v ∈ W x,
      ρ (Uq.K k q R (R.root i)) v = (((q ^ C.d i) ^ h i x : kˣ) : k) • v)
    (hE : ∀ i x, ∀ v ∈ W x, ρ (Uq.E k q R i) v ∈ W (x + α i))
    (hF : ∀ i x, ∀ v ∈ W x, ρ (Uq.F k q R i) v ∈ W (x - α i)) : WeightRep D k q where
  V := V
  weight := W
  iSupIndep_weight := hW
  iSup_weight := hW'
  E i := ρ (Uq.E k q R i)
  F i := ρ (Uq.F k q R i)
  E_mem := hE
  F_mem := hF
  lie_self i x v hv := by
    have e := LinearMap.congr_fun (congrArg ρ (Uq.E_mul_F_sub (k := k) (q := q) (R := R) i)) v
    have e1 : ρ (Uq.K k q R (-R.root i)) v = (((q ^ C.d i) ^ (-h i x) : kˣ) : k) • v := by
      have e2 := LinearMap.congr_fun
        (congrArg ρ (Uq.K_neg_mul_K (k := k) (q := q) (R := R) (R.root i))) v
      rw [map_mul, map_one, Module.End.mul_apply, Module.End.one_apply, hK i x v hv, map_smul] at e2
      nth_rewrite 2 [← e2]
      rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    simp only [map_sub, map_mul, map_smul] at e
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, hK i x v hv, e1, ← sub_smul, smul_smul, ← sub_inv_mul_qInt,
      inv_mul_cancel_left₀ (sub_inv_ne_zero (hq i))] at e
    exact e
  lie_of_ne i j hij := by
    rw [← map_mul, ← map_mul, Uq.E_mul_F_comm hij]
  serre_E i j hij := by
    rw [← map_qSerre, Uq.qSerre_E hij, map_zero]
  serre_F i j hij := by
    rw [← map_qSerre, Uq.qSerre_F hij, map_zero]

/-- A weight module of quantum `sl₂` at the parameter `q ^ d`, given in a weight basis by matrices,
as a weight representation of the root datum of `SL₂` with the symmetrizer `d`. -/
def ofMatrix {d : ℕ} (hd : 0 < d) (M : QuantumSl2.WeightModuleB (q ^ d)) :
    WeightRep (rankOne_pairing d hd) k q where
  V := M.ι → k
  weight := coordDegree k M.wt
  iSupIndep_weight := iSupIndep_coordDegree k M.wt
  iSup_weight := iSup_coordDegree k M.wt
  E _ := Matrix.toLin' M.E
  F _ := Matrix.toLin' M.F
  E_mem _ x v hv i hi := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hE : M.E i j = 0
    · exact mul_eq_zero_of_left hE _
    · exact mul_eq_zero_of_right _ (hv j fun hj => hi (by rw [M.E_wt i j hE, hj]))
  F_mem _ x v hv i hi := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hF : M.F i j = 0
    · exact mul_eq_zero_of_left hF _
    · exact mul_eq_zero_of_right _ (hv j fun hj => hi (by rw [M.F_wt i j hF, hj]))
  lie_self i x v hv := by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, M.comm]
    ext j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hj : M.wt j = x
    · rw [hj]
      rfl
    · rw [hv j hj, mul_zero, mul_zero]
  lie_of_ne i j hij := absurd (Subsingleton.elim i j) hij
  serre_E i j hij := absurd (Subsingleton.elim i j) hij
  serre_F i j hij := absurd (Subsingleton.elim i j) hij

section Tensor

open TensorProduct

variable {k : Type u} [CommRing k] {q : kˣ} (M N : WeightRep D k q) (i : I)

/-- The operator of `E_i` on a tensor `v ⊗ w`, for `w` of weight `y`. -/
theorem tensorE_apply_tmul {y : X} (v : M.V) {w : N.V} (hw : w ∈ N.weight y) :
    tensorE M N i (v ⊗ₜ w) =
      (((q ^ C.d i) ^ h i y : kˣ) : k) • (M.E i v ⊗ₜ[k] w) + v ⊗ₜ[k] N.E i w := by
  rw [tensorE, LinearMap.add_apply, map_tmul, map_tmul, N.K_apply _ hw, tmul_smul,
    AddMonoidHom.nsmul_apply, zpow_d_smul, Module.End.one_apply]

/-- The operator of `F_i` on a tensor `v ⊗ w`, for `v` of weight `x`. -/
theorem tensorF_apply_tmul {x : X} {v : M.V} (hv : v ∈ M.weight x) (w : N.V) :
    tensorF M N i (v ⊗ₜ w) =
      M.F i v ⊗ₜ[k] w + (((q ^ C.d i) ^ (-h i x) : kˣ) : k) • (v ⊗ₜ[k] N.F i w) := by
  rw [tensorF, LinearMap.add_apply, map_tmul, map_tmul, M.K_apply _ hv, ← smul_tmul',
    AddMonoidHom.neg_apply, AddMonoidHom.nsmul_apply, ← smul_neg, zpow_d_smul,
    Module.End.one_apply]

end Tensor

/-- The vector representation of `SL₂` has a basis `e₀`, `e₁` of vectors of weights `1`, `-1` with
`E e₀ = 0`, `E e₁ = e₀`, `F e₀ = e₁` and `F e₁ = 0`. -/
theorem exists_basis_vectorRep (k : Type u) [CommRing k] (q : kˣ) :
    ∃ e : Module.Basis (Fin 2) k (vectorRep k q).V,
      (e 0 ∈ (vectorRep k q).weight 1 ∧ e 1 ∈ (vectorRep k q).weight (-1)) ∧
        (vectorRep k q).E () (e 0) = 0 ∧ (vectorRep k q).E () (e 1) = e 0 ∧
          (vectorRep k q).F () (e 0) = e 1 ∧ (vectorRep k q).F () (e 1) = 0 := by
  obtain ⟨e, he0, he1⟩ : ∃ e : Module.Basis (Fin 2) k (Fin 2 → k), e 0 = ![1, 0] ∧ e 1 = ![0, 1] :=
    ⟨Pi.basisFun k (Fin 2), by ext j; fin_cases j <;> simp, by ext j; fin_cases j <;> simp⟩
  have h0 : ![0, 0] = (0 : Fin 2 → k) := by simp
  refine ⟨e, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact he0.symm ▸ (mem_vectorRep_weight k q (v := ![1, 0])).2
      ⟨fun h => absurd rfl h, fun _ => rfl⟩
  · exact he1.symm ▸ (mem_vectorRep_weight k q (v := ![0, 1])).2
      ⟨fun _ => rfl, fun h => absurd rfl h⟩
  · exact (vectorRep_E k q () (e 0)).trans (by rw [he0]; exact h0)
  · exact (vectorRep_E k q () (e 1)).trans
      ((by rw [he1]; rfl : ![e 1 1, 0] = ![1, 0]).trans he0.symm)
  · exact (vectorRep_F k q () (e 0)).trans
      ((by rw [he0]; rfl : ![0, e 0 0] = ![0, 1]).trans he1.symm)
  · exact (vectorRep_F k q () (e 1)).trans (by rw [he1]; exact h0)

end Published3.QuantumGroup.WeightRep

end
