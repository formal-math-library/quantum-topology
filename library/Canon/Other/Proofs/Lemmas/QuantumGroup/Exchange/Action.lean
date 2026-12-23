import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation

/-!
# Weight representations as modules of the quantum group

Over a field, for a parameter that is not a root of unity, a weight representation of the weight
lattice is a module of type 1 of the quantum group with the same weight spaces, and a
finite-dimensional module of type 1 is a weight representation.

## Main definitions

* `Canon.WeightRepresentation.actionHom`: the action of the quantum group.
* `Canon.WeightRepresentation.ofTypeOne`: the weight representation of a module of type 1.
-/

noncomputable section

open Finsupp
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type*} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup

variable (V : WeightRepresentation D.weightLattice q) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

/-- The operator of `K γ`: the scalar `q ^ (μ, γ)` on the weight `μ`. -/
def KOp (γ : I →₀ ℤ) : Module.End k V.space :=
  V.weightScalar fun μ => ((q ^ D.weightPairing μ γ : kˣ) : k)

/-- The value of `K γ` on a weight vector. -/
theorem KOp_apply (γ : I →₀ ℤ) {μ : I → ℤ} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.KOp γ v = ((q ^ D.weightPairing μ γ : kˣ) : k) • v :=
  V.weightScalar_apply _ hv

omit hq in
/-- A simple root pairs with `γ` through the coroots of the root lattice. -/
theorem weightPairing_add_root (μ : I → ℤ) (i : I) (γ : I →₀ ℤ) :
    D.weightPairing (μ + D.weightLattice.root i) γ =
      D.weightPairing μ γ + (D.d i : ℤ) * D.rootLattice.coroot i γ := by
  have h := D.weightPairing_rootHom (single i 1) γ
  rw [RootDatum.rootHom_single, one_smul] at h
  rw [CartanDatum.weightPairing_add_left, h, rootLattice_exponent, D.form_comm]

include hq in
/-- The operators of a weight representation satisfy the relations of the quantum group. -/
theorem quantumGroupRel {a b : Module.End k V.space}
    (h : D.rootLattice.QuantumGroupRel q V.E V.F V.KOp a b) : a = b := by
  cases h with
  | K_zero => exact V.ext_weight fun μ v hv => by simp [V.KOp_apply 0 hv]
  | K_add γ δ =>
    exact V.ext_weight fun μ v hv => by
      simp [Module.End.mul_apply, V.KOp_apply _ hv, smul_smul, zpow_add, mul_comm]
  | K_mul_E γ i =>
    refine V.ext_weight fun μ v hv => ?_
    simp only [Module.End.mul_apply, LinearMap.smul_apply, V.KOp_apply _ hv, map_smul,
      V.KOp_apply γ (V.E_mem i μ v hv), smul_smul, weightPairing_add_root, zpow_add,
      Units.val_mul]
    rw [mul_comm]
  | K_mul_F γ i =>
    refine V.ext_weight fun μ v hv => ?_
    have e := weightPairing_add_root (D := D) (μ - D.weightLattice.root i) i γ
    rw [sub_add_cancel] at e
    simp only [Module.End.mul_apply, LinearMap.smul_apply, V.KOp_apply _ hv, map_smul,
      V.KOp_apply γ (V.F_mem i μ v hv), smul_smul, ← Units.val_mul, ← zpow_add]
    rw [e]
    congr 3
    ring
  | E_mul_F_self i =>
    refine V.ext_weight fun μ v hv => ?_
    have hK : (q ^ D.d i) ^ μ i = q ^ ((D.d i : ℤ) * μ i) := by rw [zpow_mul, zpow_natCast]
    have hK' : (q ^ D.d i) ^ (-μ i) = q ^ (-((D.d i : ℤ) * μ i)) := by
      rw [← mul_neg, zpow_mul, zpow_natCast]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      V.E_F_self i μ v hv, show D.rootLattice.root i = single i 1 from rfl,
      V.KOp_apply _ hv, map_neg, D.weightPairing_single, one_mul]
    rw [← sub_smul, smul_smul, ← hK, ← hK', ← sub_inv_mul_qInt, ← mul_assoc,
      inv_mul_cancel₀ (qi_sub_inv_ne_zero D hq i), one_mul]
    rfl
  | E_mul_F_ne i j h => exact V.E_F_ne i j h
  | serre_E i j h => exact V.serre_E i j h
  | serre_F i j h => exact V.serre_F i j h

/-- The action of the quantum group on a weight representation. -/
def actionHom : QuantumGroup D.rootLattice q →ₐ[k] Module.End k V.space :=
  QuantumGroup.lift V.E V.F V.KOp fun _ _ h => V.quantumGroupRel hq h

/-- The generator `E i` acts by the operator `E i`. -/
theorem actionHom_E (i : I) : V.actionHom hq (QuantumGroup.E i) = V.E i := lift_E _ _ _ _ i

/-- The generator `F i` acts by the operator `F i`. -/
theorem actionHom_F (i : I) : V.actionHom hq (QuantumGroup.F i) = V.F i := lift_F _ _ _ _ i

/-- The generator `K γ` acts by the operator `K γ`. -/
theorem actionHom_K (γ : I →₀ ℤ) : V.actionHom hq (QuantumGroup.K γ) = V.KOp γ :=
  lift_K _ _ _ _ γ

/-- The structure of a module of the quantum group. -/
@[reducible]
def toModule : Module (QuantumGroup D.rootLattice q) V.space :=
  Module.compHom V.space (V.actionHom hq).toRingHom

/-- The module structure given by the action extends that over the field. -/
theorem isScalarTower :
    letI := V.toModule hq
    IsScalarTower k (QuantumGroup D.rootLattice q) V.space :=
  letI := V.toModule hq
  ⟨fun c u v => LinearMap.congr_fun (map_smul (V.actionHom hq) c u) v⟩

/-- The weight spaces are those of the module. -/
theorem le_weightSpace (μ : I → ℤ) :
    letI := V.toModule hq
    haveI := V.isScalarTower hq
    V.weightSpace μ ≤ QuantumGroup.weightSpace D q V.space μ := by
  let := V.toModule hq
  have := V.isScalarTower hq
  intro v hv
  rw [mem_weightSpace_iff]
  intro i
  change V.actionHom hq (QuantumGroup.K _) v = _
  rw [actionHom_K, V.KOp_apply _ hv, D.weightPairing_single, one_mul]

/-- The weight spaces are those of the module. -/
theorem weightSpace_eq (μ : I → ℤ) :
    letI := V.toModule hq
    haveI := V.isScalarTower hq
    V.weightSpace μ = QuantumGroup.weightSpace D q V.space μ := by
  let := V.toModule hq
  have := V.isScalarTower hq
  classical
  refine le_antisymm (V.le_weightSpace hq μ) fun v hv => ?_
  obtain ⟨s, hs⟩ := V.exists_weights
  have hsum := LinearMap.congr_fun (V.sum_weightProj (s := insert μ s)
    fun ν hν => hs ν fun h => hν (Finset.mem_insert_of_mem h)) v
  simp only [LinearMap.sum_apply, Module.End.one_apply] at hsum
  have hzero : ∀ ν, ν ≠ μ → V.weightProj ν v = 0 := fun ν hν => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
    have key : V.weightProj ν (V.K i v) = (((q ^ D.d i) ^ μ i : kˣ) : k) • V.weightProj ν v := by
      rw [show V.K i v = (((q ^ D.d i) ^ μ i : kˣ) : k) • v from ?_, map_smul]
      have h := (mem_weightSpace_iff.1 hv) i
      change V.actionHom hq (QuantumGroup.K _) v = _ at h
      rw [actionHom_K, zpow_mul, zpow_natCast] at h
      refine Eq.trans ?_ h
      refine LinearMap.congr_fun (V.ext_weight fun ρ x hx => ?_) v
      rw [V.K_apply i hx, V.KOp_apply _ hx, D.weightPairing_single, one_mul, zpow_mul,
        zpow_natCast]
      rfl
    have hc : V.weightProj ν * V.K i = V.K i * V.weightProj ν := V.ext_weight fun ρ x hx => by
      rcases eq_or_ne ρ ν with rfl | hρ
      · simp [V.K_apply i hx, V.weightProj_self hx]
      · simp [V.K_apply i hx, V.weightProj_ne hρ hx]
    have h := LinearMap.congr_fun hc v
    rw [Module.End.mul_apply, Module.End.mul_apply, key,
      V.K_apply i (V.weightProj_mem ν v), ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    refine h.resolve_left fun e => ?_
    rw [sub_eq_zero, KValue] at e
    exact hi (zpow_qi_injective D hq i e).symm
  rw [← hsum]
  exact Submodule.sum_mem _ fun ν _ => by
    rcases eq_or_ne ν μ with rfl | h
    · exact V.weightProj_mem ν v
    · simp [hzero ν h]

/-- A weight representation is a module of type 1. -/
theorem isTypeOne :
    letI := V.toModule hq
    haveI := V.isScalarTower hq
    IsTypeOne D q V.space := by
  let := V.toModule hq
  have := V.isScalarTower hq
  exact top_le_iff.1 (V.iSup_weightSpace.ge.trans (iSup_mono (V.le_weightSpace hq)))

end WeightRepresentation

namespace WeightRepresentation

open QuantumGroup

variable (M : Type u) [AddCommGroup M] [Module k M] [Module (QuantumGroup D.rootLattice q) M]
  [IsScalarTower k (QuantumGroup D.rootLattice q) M] [FiniteDimensional k M]

/-- The weight representation of a finite-dimensional module of type 1. -/
@[reducible]
def ofTypeOne (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hM : IsTypeOne D q M) :
    WeightRepresentation D.weightLattice q where
  space := M
  weightSpace := QuantumGroup.weightSpace D q M
  weightSpace_indep := iSupIndep_weightSpace hq
  iSup_weightSpace := hM
  E i := actBy D q M (QuantumGroup.E i)
  F i := actBy D q M (QuantumGroup.F i)
  E_mem i μ v hv := E_smul_mem_weightSpace hv i
  F_mem i μ v hv := F_smul_mem_weightSpace hv i
  E_F_self i μ v hv := by
    simp only [actBy_apply, smul_smul, ← sub_smul]
    rw [E_mul_F_self, smul_assoc, sub_smul, Ki_eq, K_smul_of_mem_weightSpace hv,
      K_smul_of_mem_weightSpace hv, ← sub_smul, smul_smul, map_neg,
      show D.rootLattice.root i = single i 1 from rfl, D.weightPairing_single, one_mul,
      ← mul_neg, zpow_mul, zpow_mul, zpow_natCast, ← sub_inv_mul_qInt, ← mul_assoc,
      inv_mul_cancel₀ (qi_sub_inv_ne_zero D hq i), one_mul]
    rfl
  E_F_ne i j h := by
    simp only [actBy, ← map_mul, E_mul_F_of_ne h]
  serre_E i j h := by
    exact (D.map_quantumSerre q (Algebra.lsmul k k M) QuantumGroup.E i j).symm.trans
      (by rw [quantumSerre_E h, map_zero])
  serre_F i j h := by
    exact (D.map_quantumSerre q (Algebra.lsmul k k M) QuantumGroup.F i j).symm.trans
      (by rw [quantumSerre_F h, map_zero])

end WeightRepresentation

end Canon
