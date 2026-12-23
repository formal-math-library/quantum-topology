/-
The relations of the quantum group for the transposes of the antipode of its generators.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRep
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.ReductiveModels
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The quantum group on the dual of a weight representation

The antipode of a quantum group sends `E_i` to `-E_i K_i⁻¹` and `F_i` to `-K_i F_i`. The transposes
of these operators of a weight representation satisfy the relations of the quantum group.

* `WeightRep.antipode_comm`: the products of the two kinds of operators.
* `WeightRep.antipode_serre_E`, `WeightRep.antipode_serre_F`: the quantum Serre relations.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup

/-- A quantum Serre relation between two endomorphisms holds for their transposes. -/
theorem qSerre_dualMap_eq_zero {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (v : kˣ)
    (n : ℕ) {x y : Module.End k V} (h : qSerre k v n x y = 0) :
    qSerre k v n (x.dualMap : Module.End k (Module.Dual k V)) y.dualMap = 0 := by
  let T : (Module.End k V)ᵐᵒᵖ →ₐ[k] Module.End k (Module.Dual k V) :=
    AlgHom.ofLinearMap (Module.Dual.transpose ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap)
      rfl fun _ _ => rfl
  have e := map_qSerre (A := (Module.End k V)ᵐᵒᵖ) (B := Module.End k (Module.Dual k V)) T v n
    (MulOpposite.op x) (MulOpposite.op y)
  rw [qSerre_op_eq_zero v n h, map_zero] at e
  exact e.symm

/-- A scalar has degree `x`, for the grading of the ring concentrated in `0`, when it vanishes
unless `x = 0`. -/
theorem mem_singleDegree_zero {k X : Type*} [CommRing k] [AddCommGroup X] {x : X} {z : k}
    (h : x ≠ 0 → z = 0) : z ∈ singleDegree k k (0 : X) x := by
  by_cases hx : x = 0
  · rw [hx, singleDegree_self]
    exact Submodule.mem_top
  · rw [h hx]
    exact zero_mem _

/-- The linear map `k ⟶ V` given by a vector of degree `0` preserves the degree. -/
theorem toSpanSingleton_mem {k X V : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup V]
    [Module k V] {W : X → Submodule k V} {v : V} (hv : v ∈ W 0) {x : X} {z : k}
    (hz : z ∈ singleDegree k k (0 : X) x) : LinearMap.toSpanSingleton k V v z ∈ W x := by
  by_cases hx : x = 0
  · rw [hx]
    exact Submodule.smul_mem _ z hv
  · rw [eq_zero_of_mem_singleDegree k k hx hz, map_zero]
    exact zero_mem _

namespace WeightRep

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ}
  (M : WeightRep D k q)

/-- The elements `K_μ` and `K_(-μ)` act by inverse maps. -/
theorem K_neg_K_apply (μ : X →+ ℤ) (v : M.V) : M.K (-μ) (M.K μ v) = v := by
  rw [← Module.End.mul_apply, K_mul_K, neg_add_cancel, K_zero, Module.End.one_apply]

/-- The elements `K_μ` and `K_(-μ)` act by inverse maps. -/
theorem K_K_neg_apply (μ : X →+ ℤ) (v : M.V) : M.K μ (M.K (-μ) v) = v := by
  rw [← Module.End.mul_apply, K_mul_K, add_neg_cancel, K_zero, Module.End.one_apply]

/-- The products `(K_j F_j) (E_i K_i⁻¹)` and `(E_i K_i⁻¹) (K_j F_j)` are the products `F_j E_i` and
`E_i F_j` multiplied by the same power of `q` and the same group-like element. -/
theorem antipode_comm (i j : I) : ∃ c : k, (i = j → c = 1) ∧
    M.K (C.d j • h j) * M.F j * (M.E i * M.K (-(C.d i • h i))) =
      c • (M.F j * M.E i * M.K (C.d j • h j - C.d i • h i)) ∧
    M.E i * M.K (-(C.d i • h i)) * (M.K (C.d j • h j) * M.F j) =
      c • (M.E i * M.F j * M.K (C.d j • h j - C.d i • h i)) := by
  have hK : M.K (-(C.d i • h i)) * M.K (C.d j • h j) = M.K (C.d j • h j - C.d i • h i) := by
    rw [K_mul_K, neg_add_eq_sub]
  refine ⟨((q ^ ((C.d j • h j) (α i) - (C.d j • h j) (α j)) : kˣ) : k), ?_, ?_, ?_⟩
  · rintro rfl
    rw [sub_self, zpow_zero, Units.val_one]
  · rw [K_mul_F, smul_mul_assoc, mul_assoc, ← mul_assoc (M.K _) (M.E i), K_mul_E, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_eq_sub, mul_assoc (M.E i),
      K_comm, hK, mul_assoc]
  · rw [mul_assoc, ← mul_assoc (M.K _) (M.K _), hK, K_mul_F, mul_smul_comm, mul_assoc,
      AddMonoidHom.sub_apply, neg_sub, coweight_root_comm (D := D) i j]

/-- The operators `E_i K_i⁻¹` satisfy the quantum Serre relations. -/
theorem antipode_serre_E (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (M.E i * M.K (-(C.d i • h i)))
      (M.E j * M.K (-(C.d j • h j))) = 0 :=
  qSerre_mul_right_eq_zero _ _ (M.K_mul_E _ i) (M.K_mul_E _ j)
    ((M.K_mul_E _ i).trans (by
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, coweight_root_comm (D := D) i j]))
    (M.K_comm _ _) (M.serre_E i j hij)

/-- The operators `K_i F_i` satisfy the quantum Serre relations. -/
theorem antipode_serre_F (i j : I) (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (M.K (C.d i • h i) * M.F i)
      (M.K (C.d j • h j) * M.F j) = 0 := by
  rw [K_mul_F, K_mul_F, qSerre_smul_smul, qSerre_mul_right_eq_zero _ _ (M.K_mul_F _ i)
    (M.K_mul_F _ j) ((M.K_mul_F _ i).trans (by rw [coweight_root_comm (D := D) i j]))
    (M.K_comm _ _) (M.serre_F i j hij), smul_zero]

end WeightRep

end Published3.QuantumGroup

end
