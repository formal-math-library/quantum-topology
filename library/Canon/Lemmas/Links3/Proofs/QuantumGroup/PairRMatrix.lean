import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.QuantumGroup.KMatrix.LegExchange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Hexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.RootNilpotent
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.TwistedComultiplication

/-!
# The R-matrix of two representations on one space

For two representations of a quantum group on one space with commuting images,
`Canon.QuantumGroup.pairR` is the truncated quasi-R-matrix times a given Cartan operator.  The
official `QuantumGroup.OIntRep.universalRMatrix` gives an operator on `M ⊗ N` for any two objects of
`O_int`.  The two agree on `M ⊗ N` when the Cartan operator is `q ^ (-(x, y))` on vectors of weights
`x` and `y`.  The comultiplications differ by the inversion of the `K_μ`, so the proofs work at the
parameter `q⁻¹`.

## Main definitions and results

* `Published3.Links.PairRMatrix.inverseAction`: an object of `O_int` as a representation at `q⁻¹`.
* `Published3.Links.PairRMatrix.pairR_eq_universalRMatrix`: the two R-matrices agree.
-/

noncomputable section

open QuantumGroup OIntRep
open scoped TensorProduct

universe u

namespace Published3.Links.PairRMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Fact C.IsFiniteType]

section Action

variable {q : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (M N : OIntRep C q)

/-- The action of the quantum group at the parameter `q⁻¹` on an object of `O_int`, with
`K_μ` acting as `K_(-μ)` does at `q`. -/
def inverseAction : Canon.QuantumGroup C.toOther.rootLattice q⁻¹ →ₐ[k] Module.End k M.V :=
  (M.ρ.comp (Uq.otherEquiv C q).symm.toAlgHom).comp
    (Canon.QuantumGroup.invParameter C.toOther.rootLattice q⁻¹ q (inv_inv q).symm)

omit [DecidableEq I]

@[simp]
theorem inverseAction_E (i : I) :
    inverseAction M (Canon.QuantumGroup.E i) = M.ρ (Uq.E k q (RootDatum.rootLattice C) i) := by
  simp [inverseAction, (AlgEquiv.symm_apply_eq _).2 (Uq.otherEquiv_E C q i).symm]

@[simp]
theorem inverseAction_F (i : I) :
    inverseAction M (Canon.QuantumGroup.F i) = M.ρ (Uq.F k q (RootDatum.rootLattice C) i) := by
  simp [inverseAction, (AlgEquiv.symm_apply_eq _).2 (Uq.otherEquiv_F C q i).symm]

@[simp]
theorem inverseAction_K (μ : I →₀ ℤ) :
    inverseAction M (Canon.QuantumGroup.K μ) = M.ρ (Uq.K k q (RootDatum.rootLattice C) (-μ)) := by
  simp [inverseAction, (AlgEquiv.symm_apply_eq _).2 (Uq.otherEquiv_K C q (-μ)).symm]

/-- The action on the first factor of a tensor product. -/
def leftAction : Canon.QuantumGroup C.toOther.rootLattice q⁻¹ →ₐ[k] Module.End k (M.V ⊗[k] N.V) :=
  (Module.End.rTensorAlgHom k M.V N.V).comp (inverseAction M)

/-- The action on the second factor of a tensor product. -/
def rightAction : Canon.QuantumGroup C.toOther.rootLattice q⁻¹ →ₐ[k] Module.End k (M.V ⊗[k] N.V) :=
  (Module.End.lTensorAlgHom k N.V M.V).comp (inverseAction N)

@[simp]
theorem leftAction_tmul (a : Canon.QuantumGroup C.toOther.rootLattice q⁻¹) (v : M.V) (w : N.V) :
    leftAction M N a (v ⊗ₜ w) = inverseAction M a v ⊗ₜ w :=
  rfl

@[simp]
theorem rightAction_tmul (a : Canon.QuantumGroup C.toOther.rootLattice q⁻¹) (v : M.V) (w : N.V) :
    rightAction M N a (v ⊗ₜ w) = v ⊗ₜ inverseAction N a w :=
  rfl

/-- The two actions commute. -/
theorem commute_rightAction_leftAction (x y : Canon.QuantumGroup C.toOther.rootLattice q⁻¹) :
    Commute (rightAction M N x) (leftAction M N y) :=
  (LinearMap.lTensor_comp_rTensor ..).trans (LinearMap.rTensor_comp_lTensor ..).symm

end Action

variable {s : kˣ} [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)] {M N : OIntRep C (s ^ C.index)}

omit [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)] in
/-- The scalar at a weight moved by a simple root. -/
theorem zpow_neg_scaledWeightForm_add (x y : I → ℤ) (i : I) :
    s ^ (-C.scaledWeightForm x (y + C.simpleRoot i)) = s ^ (-C.scaledWeightForm x y) *
      (s ^ C.index) ^ C.weight x (-Finsupp.single i 1) := by
  rw [map_neg, ← LatticeDatum.rootLattice_root, weight_root, CartanDatum.scaledWeightForm_add_right,
    CartanDatum.scaledWeightForm_simpleRoot_right, neg_add, zpow_add, ← mul_neg, zpow_mul]

omit [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)] in
/-- The scalar at a weight moved by a negative simple root. -/
theorem zpow_neg_scaledWeightForm_sub (x y : I → ℤ) (i : I) :
    s ^ (-C.scaledWeightForm x (y - C.simpleRoot i)) = s ^ (-C.scaledWeightForm x y) *
      (s ^ C.index) ^ C.weight x (- -Finsupp.single i 1) := by
  have h := zpow_neg_scaledWeightForm_add (C := C) (s := s) x (y - C.simpleRoot i) i
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, ← zpow_add, map_neg _ (-_), add_neg_cancel, zpow_zero, mul_one]

/-- The operator `q ^ (-(x, y))` is a Cartan factor. -/
theorem isCartanFactor {κ : Module.End k (M.V ⊗[k] N.V)}
    (hκ : ∀ x y, ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
      κ (v ⊗ₜ w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w)) :
    Canon.QuantumGroup.IsCartanFactor (rightAction M N) (leftAction M N) κ := by
  have hE (P : OIntRep C (s ^ C.index)) {x : I → ℤ} {v : P.V} (hv : v ∈ P.weightPiece x) (i : I) :
      P.ρ (Uq.E k _ (RootDatum.rootLattice C) i) v ∈ P.weightPiece (x + C.simpleRoot i) := by
    have h := rho_mem_weightPiece P (Uq.E_mem_gradedPart _ _ _ i) hv
    rwa [toWeight_root] at h
  have hF (P : OIntRep C (s ^ C.index)) {x : I → ℤ} {v : P.V} (hv : v ∈ P.weightPiece x) (i : I) :
      P.ρ (Uq.F k _ (RootDatum.rootLattice C) i) v ∈ P.weightPiece (x - C.simpleRoot i) := by
    have h := rho_mem_weightPiece P (Uq.F_mem_gradedPart _ _ _ i) hv
    rwa [Finsupp.coe_neg, CartanDatum.toWeight_neg, toWeight_root, ← sub_eq_add_neg] at h
  have hroot (j : I) : C.toOther.rootLattice.root j = Finsupp.single j 1 := rfl
  constructor
  · refine fun j => ext_tmul fun x y v hv w hw => ?_
    simp only [Module.End.mul_apply, rightAction_tmul, leftAction_tmul, inverseAction_E,
      inverseAction_K, hκ _ _ _ hv _ hw, hκ _ _ _ hv _ (hE N hw j), Canon.QuantumGroup.Ki_eq,
      map_smul, hroot, zpow_neg_scaledWeightForm_add, mem_weightPiece.1 hv,
      ← TensorProduct.smul_tmul', smul_smul, Units.val_mul]
  · refine fun j => ext_tmul fun x y v hv w hw => ?_
    simp only [Module.End.mul_apply, rightAction_tmul, leftAction_tmul, inverseAction_F,
      inverseAction_K, hκ _ _ _ hv _ hw, hκ _ _ _ hv _ (hF N hw j), map_smul, hroot,
      zpow_neg_scaledWeightForm_sub, mem_weightPiece.1 hv, ← TensorProduct.smul_tmul', smul_smul,
      Units.val_mul]
  · refine fun j => ext_tmul fun x y v hv w hw => ?_
    simp only [Module.End.mul_apply, rightAction_tmul, leftAction_tmul, inverseAction_E,
      inverseAction_K, hκ _ _ _ hv _ hw, hκ _ _ _ (hE M hv j) _ hw, Canon.QuantumGroup.Ki_eq,
      map_smul, hroot, C.scaledWeightForm_comm _ y, zpow_neg_scaledWeightForm_add,
      mem_weightPiece.1 hw, TensorProduct.tmul_smul, smul_smul, Units.val_mul]
  · refine fun j => ext_tmul fun x y v hv w hw => ?_
    simp only [Module.End.mul_apply, rightAction_tmul, leftAction_tmul, inverseAction_F,
      inverseAction_K, hκ _ _ _ hv _ hw, hκ _ _ _ (hF M hv j) _ hw, map_smul, hroot,
      C.scaledWeightForm_comm _ y, zpow_neg_scaledWeightForm_sub, mem_weightPiece.1 hw,
      TensorProduct.tmul_smul, smul_smul, Units.val_mul]
  · refine fun γ => ext_tmul fun x y v hv w hw => ?_
    simp only [Module.End.mul_apply, rightAction_tmul, inverseAction_K, hκ _ _ _ hv _ hw, map_smul,
      mem_weightPiece.1 hw, TensorProduct.tmul_smul]
    exact smul_comm ..
  · refine fun γ => ext_tmul fun x y v hv w hw => ?_
    simp only [Module.End.mul_apply, leftAction_tmul, inverseAction_K, hκ _ _ _ hv _ hw, map_smul,
      mem_weightPiece.1 hv, ← TensorProduct.smul_tmul']
    exact smul_comm ..

/-- **The R-matrix of two representations on one space.**  On the tensor product of two objects of
`O_int`, with the Cartan operator `q ^ (-(x, y))`, a reduced word `w` of the longest element and a
large `n`, it is the official universal R-matrix. -/
theorem pairR_eq_universalRMatrix [CharZero k] {w : List I} (hw : C.IsLongestWord w) {n : ℕ}
    (hn : Module.finrank k (Module.End k (M.V ⊗[k] N.V)) < n) {κ : Module.End k (M.V ⊗[k] N.V)}
    (hκ : ∀ x y, ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
      κ (v ⊗ₜ w) = ((s ^ (-C.scaledWeightForm x y) : kˣ) : k) • (v ⊗ₜ[k] w)) :
    Canon.QuantumGroup.pairR (rightAction M N) (leftAction M N) w n κ =
      (universalRMatrix C s).1 M N := by
  have hC : C.IsFiniteType := Fact.out
  have hq (m : ℕ) (hm : 0 < m) : ((s ^ C.index)⁻¹) ^ m ≠ 1 := by
    rw [inv_pow, ne_eq, inv_eq_one]
    exact Fact.out (p := ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) m hm.ne'
  have hD := C.isFiniteType_toOther hC
  have hw' := C.isLongestWord_toOther hw
  have hnil := Canon.QuantumGroup.isRootNilpotent_of_finiteDimensional (π := rightAction M N)
    (π' := leftAction M N) hq hD hw'.1 hn
  have hκ' := isCartanFactor hκ
  have hF (i : I) : tensorRho M.ρ N.ρ (Uq.F k _ (RootDatum.rootLattice C) i) =
      rightAction M N (Canon.QuantumGroup.Ki i) * leftAction M N (Canon.QuantumGroup.F i) +
        rightAction M N (Canon.QuantumGroup.F i) :=
    TensorProduct.ext' fun v w => (tensorRho_F_tmul M N i v w).trans (by
      rw [LinearMap.add_apply, Module.End.mul_apply, leftAction_tmul, rightAction_tmul,
        rightAction_tmul, Canon.QuantumGroup.Ki_eq, inverseAction_K, inverseAction_F,
        inverseAction_F, Finsupp.single_neg]
      rfl)
  suffices h : Canon.QuantumGroup.pairR (rightAction M N) (leftAction M N) w n κ ∘ₗ
      (TensorProduct.comm k N.V M.V).toLinearMap = braiding N M from
    (LinearMap.cancel_right (TensorProduct.comm k N.V M.V).surjective).1 h
  refine ext_highest_left hC (fun i => tensorRho M.ρ N.ρ (Uq.F k _ (RootDatum.rootLattice C) i))
    (fun i => ?_) (fun i => ?_) fun x v hv hE u => ?_
  · have h := hκ'.quasiRMatrix_mul_F hq hD hw' (commute_rightAction_leftAction M N) hnil i
    rw [← hF] at h
    refine TensorProduct.ext' fun v u => Eq.trans ?_ (LinearMap.congr_fun h (u ⊗ₜ v))
    refine congrArg (Canon.QuantumGroup.pairR (rightAction M N) (leftAction M N) w n κ)
      (Eq.trans (congrArg (TensorProduct.comm k N.V M.V) (tensorRho_F_tmul N M i v u)) ?_)
    simp only [map_add, Finsupp.single_neg, TensorProduct.comm_tmul, LinearMap.add_apply,
      Module.End.mul_apply, leftAction_tmul, rightAction_tmul, Canon.QuantumGroup.Ki_eq,
      inverseAction_F, inverseAction_K]
    rfl
  · rw [braiding_eq_exchange]
    exact (isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix.isRepHom_braiding N M _
  · rw [braiding_eq_exchange, exchange, LinearMap.comp_apply, LinearMap.comp_apply,
      (isKasselRMatrix_kasselRMatrix C s).isBasicRMatrix.apply_tmul_highest hv hE]
    have hu : κ (u ⊗ₜ v) = diag M (fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) u ⊗ₜ v :=
      LinearMap.congr_fun (f := κ ∘ₗ (TensorProduct.mk k M.V N.V).flip v)
        (g := (TensorProduct.mk k M.V N.V).flip v ∘ₗ diag M _) (ext_weightPiece fun y u hu => by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, diag_apply _ hu, map_smul,
            C.scaledWeightForm_comm]
          exact hκ y x u hu v hv) u
    have hE' := Canon.QuantumGroup.rootVectorE_apply_of_singular (π := rightAction M N) hq hD hw'.1
      (v := diag M (fun y => ((s ^ (-C.scaledWeightForm x y) : kˣ) : k)) u ⊗ₜ v) fun i => by
        rw [rightAction_tmul, inverseAction_E, hE, TensorProduct.tmul_zero]
    change Canon.QuantumGroup.quasiRMatrix (rightAction M N) (leftAction M N) n w (κ (u ⊗ₜ v)) = _
    rw [hu]
    exact Canon.QuantumGroup.quasiRMatrix_apply_of_highest _ _ w
      (commute_rightAction_leftAction M N) (Nat.zero_lt_of_lt hn) hE'

end Published3.Links.PairRMatrix
