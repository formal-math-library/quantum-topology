/-
The action of the quantum group on the integrable highest weight modules `V(λ)`.
-/
import Canon.Lemmas.QuantumGroup.TriangularDecomposition
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Canon.Lemmas.QuantumGroup.WeightGrading
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.QuantumGroup.RootLattice
import Mathlib.Algebra.DirectSum.Module

/-!
# `V(λ)` as a module over the quantum group

The space `QuantumGroup.IntegrableModule.Carrier C n` of the integrable module `V(λ)` is defined
as a quotient of the negative part `f`.  Here the operators `E_i`, `F_i` of `V(λ)` and the
operators `K_μ`, which multiply the vectors of weight `λ - ν` by `q ^ ((μ | λ) - (μ | ν))`, are
shown to satisfy the defining relations of the Drinfeld–Jimbo quantum group `QuantumGroup.Uq`
over `ℚ(q)`, for any lattice data `R` and any weight `wt : μ ↦ (μ | λ)` with
`wt (α_i) = d_i n_i`.  The Serre relations in the `E_i` hold because the Serre elements commute
with the `F_l` and kill the highest weight vector.

## Main definitions

* `QuantumGroup.IntegrableModule.diag`: the operator multiplying each weight space by a scalar.
* `QuantumGroup.IntegrableModule.opTorus`: the operator of `K_μ`.
* `QuantumGroup.IntegrableModule.rep`: the representation of `U_q(𝔤)` on `V(λ)`.
* `QuantumGroup.IntegrableModule.uqModule`: the corresponding module structure.

## Main results

* `QuantumGroup.IntegrableModule.opE_mul_opF_sub_opTorus`, `qSerre_opE`, `qSerre_opF`: the
  relations of the quantum group between the `E_i` and the `F_i`.

That `V(λ)` is a highest weight module, and simple for a Cartan datum of finite type, is shown in
`Canon.Lemmas.QuantumGroup.IntegrableRep`.
-/

noncomputable section

namespace QuantumGroup

namespace IntegrableModule

open Triangular

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The module `V(λ)` is the direct sum of its weight spaces. -/
theorem isInternal_weightSpace [DecidableEq (I →₀ ℕ)] :
    DirectSum.IsInternal (Carrier.weightSpace C n) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace C n)
    (iSup_weightSpace C n)

/-- The operator of `V(λ)` that multiplies the vectors of weight `λ - ν` by the scalar `c ν`. -/
def diag (c : (I →₀ ℕ) → RatFunc ℚ) : Module.End (RatFunc ℚ) (Carrier C n) := by
  classical exact
    DirectSum.coeLinearMap (Carrier.weightSpace C n) ∘ₗ
      DirectSum.lmap (fun ν => c ν • (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
        (isInternal_weightSpace C n)).symm.toLinearMap

/-- The operator `diag c` multiplies the vectors of weight `λ - ν` by `c ν`. -/
theorem diag_of_mem (c : (I →₀ ℕ) → RatFunc ℚ) {ν : I →₀ ℕ} {x : Carrier C n}
    (hx : x ∈ Carrier.weightSpace C n ν) : diag C n c x = c ν • x := by
  classical
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
      (isInternal_weightSpace C n)).symm x =
      DirectSum.lof (RatFunc ℚ) _ (fun ν => Carrier.weightSpace C n ν) ν ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (Carrier.weightSpace C n) ν ⟨x, hx⟩).symm
  show DirectSum.coeLinearMap (Carrier.weightSpace C n)
    (DirectSum.lmap _ ((LinearEquiv.ofBijective _ _).symm x)) = _
  rw [h1, DirectSum.lmap_lof]
  exact DirectSum.coeLinearMap_of (Carrier.weightSpace C n) ν _

/-- Two operators of `V(λ)` that agree on weight vectors are equal. -/
theorem ext_weightSpace {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    {f g : Carrier C n →ₗ[RatFunc ℚ] M}
    (h : ∀ ν, ∀ x ∈ Carrier.weightSpace C n ν, f x = g x) : f = g := by
  ext x
  have hx : x ∈ ⨆ ν, Carrier.weightSpace C n ν := by
    rw [iSup_weightSpace]
    trivial
  refine Submodule.iSup_induction _ (motive := fun x => f x = g x) hx h ?_ ?_
  · rw [map_zero, map_zero]
  · intro y z hy hz
    rw [map_add, map_add, hy, hz]

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)

/-- The exponent of `q` in the action of `K_μ` on the vectors of weight `λ - ν`:
`(μ | λ) - (μ | ν)`, where `wt μ = (μ | λ)`. -/
def torusExp (μ : Λ) (ν : I →₀ ℕ) : ℤ :=
  wt μ - ν.sum fun j k => (k : ℤ) * R.pairing j μ

/-- The exponent of `K_0` is zero. -/
theorem torusExp_zero (ν : I →₀ ℕ) : torusExp C R wt 0 ν = 0 := by
  simp [torusExp]

/-- The exponent is additive in `μ`. -/
theorem torusExp_add (μ μ' : Λ) (ν : I →₀ ℕ) :
    torusExp C R wt (μ + μ') ν = torusExp C R wt μ ν + torusExp C R wt μ' ν := by
  simp only [torusExp, map_add, mul_add, Finsupp.sum_add]
  ring

/-- Passing from the weight `λ - ν` to `λ - ν - α_i` lowers the exponent by `(μ | α_i)`. -/
theorem torusExp_add_single (μ : Λ) (ν : I →₀ ℕ) (i : I) :
    torusExp C R wt μ (ν + Finsupp.single i 1) = torusExp C R wt μ ν - R.pairing i μ := by
  unfold torusExp
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  push_cast
  ring

/-- The action of the generator `K_μ` of the quantum group on `V(λ)`: the vectors of weight
`λ - ν` are multiplied by `q ^ ((μ | λ) - (μ | ν))`. -/
def opTorus (μ : Λ) : Module.End (RatFunc ℚ) (Carrier C n) :=
  diag C n fun ν => (RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν

/-- `K_μ` multiplies the vectors of weight `λ - ν` by `q ^ ((μ | λ) - (μ | ν))`. -/
theorem opTorus_of_mem (μ : Λ) {ν : I →₀ ℕ} {x : Carrier C n}
    (hx : x ∈ Carrier.weightSpace C n ν) :
    opTorus C n R wt μ x = ((RatFunc.X : RatFunc ℚ) ^ torusExp C R wt μ ν) • x :=
  diag_of_mem C n _ hx

/-- `K_0 = 1` on `V(λ)`. -/
theorem opTorus_zero : opTorus C n R wt 0 = 1 := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [opTorus_of_mem C n R wt 0 hx, torusExp_zero, zpow_zero, one_smul, Module.End.one_apply]

/-- `K_(μ + μ') = K_μ K_μ'` on `V(λ)`. -/
theorem opTorus_add (μ μ' : Λ) :
    opTorus C n R wt (μ + μ') = opTorus C n R wt μ * opTorus C n R wt μ' := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [Module.End.mul_apply, opTorus_of_mem C n R wt _ hx, opTorus_of_mem C n R wt μ' hx, map_smul,
    opTorus_of_mem C n R wt μ hx, smul_smul, torusExp_add, zpow_add₀ RatFunc.X_ne_zero, mul_comm]

/-- `K_μ E_i = q ^ (μ | α_i) E_i K_μ` on `V(λ)`. -/
theorem opTorus_opE (μ : Λ) (i : I) :
    opTorus C n R wt μ * opE C n i =
      ((RatFunc.X : RatFunc ℚ) ^ R.pairing i μ) • (opE C n i * opTorus C n R wt μ) := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    opTorus_of_mem C n R wt μ hx, map_smul]
  by_cases hν : ν i = 0
  · rw [opE_eq_zero_of_mem_weightSpace C n i hx hν, map_zero, smul_zero, smul_zero]
  · obtain ⟨ν', rfl⟩ : ∃ ν', ν = ν' + Finsupp.single i 1 :=
      ⟨_, LusztigAlgebraB.eq_tsub_add_single hν⟩
    rw [opTorus_of_mem C n R wt μ (opE_mem_weightSpace C n i hx), smul_smul, torusExp_add_single,
      ← zpow_add₀ RatFunc.X_ne_zero]
    congr 2
    ring

/-- `K_μ F_i = q ^ (-(μ | α_i)) F_i K_μ` on `V(λ)`. -/
theorem opTorus_opF (μ : Λ) (i : I) :
    opTorus C n R wt μ * opF C n i =
      ((RatFunc.X : RatFunc ℚ) ^ R.pairing i (-μ)) • (opF C n i * opTorus C n R wt μ) := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply,
    opTorus_of_mem C n R wt μ hx, map_smul,
    opTorus_of_mem C n R wt μ (opF_mem_weightSpace C n i hx), smul_smul, torusExp_add_single,
    ← zpow_add₀ RatFunc.X_ne_zero]
  congr 2
  rw [map_neg]
  ring

variable {wt}

/-- For a weight with `(α_i | λ) = d_i n_i`, the operator of `K_(α_i)` is the operator `K_i`. -/
theorem opTorus_root (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    opTorus C n R wt (R.root i) = opK C n i := by
  refine ext_weightSpace C n fun ν x hx => ?_
  rw [opTorus_of_mem C n R wt _ hx, opK_of_mem_weightSpace C n i hx]
  congr 2
  unfold torusExp
  rw [hwt]
  congr 1
  refine Finsupp.sum_congr fun j _ => ?_
  rw [R.pairing_root, CartanDatum.pairing]

/-- For a weight with `(α_i | λ) = d_i n_i`, the operator of `K_(-α_i)` is the inverse of the
operator `K_i`. -/
theorem opTorus_neg_root (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    opTorus C n R wt (-R.root i) = opKInv C n i := by
  ext x
  have h : opTorus C n R wt (R.root i) (opTorus C n R wt (-R.root i) x) = x := by
    rw [← Module.End.mul_apply, ← opTorus_add, add_neg_cancel, opTorus_zero, Module.End.one_apply]
  rw [opTorus_root C n R hwt] at h
  conv_rhs => rw [← h]
  rw [opKInv_opK]

/-- The datum of the relations of the quantum group over `ℚ(q)`, at the parameter `q`. -/
abbrev uqDatum : SerreDatum (RatFunc ℚ) I Λ :=
  Uq.serreDatum (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R

/-- The integral powers of the unit `q` of `ℚ(q)`. -/
theorem val_mk0_X_zpow (a : ℤ) :
    (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ a := by
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- The operators `E_i`, `F_i`, `K_μ` of `V(λ)` satisfy the relations of the quantum group other
than the Serre relations. -/
theorem isPreRep (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    IsPreRep (uqDatum C R).toDatum (opE C n) (opF C n) (opTorus C n R wt) where
  g_zero := opTorus_zero C n R wt
  g_add := opTorus_add C n R wt
  g_e μ i := by
    rw [opTorus_opE]
    show _ = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ R.pairing i μ :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) • _
    rw [val_mk0_X_zpow]
  g_f μ i := by
    rw [opTorus_opF]
    show _ = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ R.pairing i (-μ) :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) • _
    rw [val_mk0_X_zpow]
  e_f i := by
    ext x
    have h := opE_opF_sub_eq C n i x
    rw [sub_eq_iff_eq_add'] at h
    rw [Module.End.mul_apply, h, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.sub_apply]
    show _ = _ + ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) - (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^
        C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ • (opTorus C n R wt (R.root i) x -
          opTorus C n R wt (-R.root i) x)
    rw [opTorus_root C n R hwt, opTorus_neg_root C n R hwt, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.val_mk0]
  e_f_ne i j hij := by
    ext x
    exact opE_opF_of_ne C n (Ne.symm hij) x

/-- The action of the negative part on `V(λ)`, as a map of algebras into the operators. -/
def actionHom : LusztigAlgebraB C →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Carrier C n) :=
  Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (Carrier C n)

/-- The operator of `P` is the scalar multiplication by `P`. -/
theorem actionHom_apply (P : LusztigAlgebraB C) (x : Carrier C n) :
    actionHom C n P x = P • x :=
  rfl

/-- The operator of `θ_i` is `F_i`. -/
theorem actionHom_theta (i : I) : actionHom C n (LusztigAlgebraB.theta C i) = opF C n i :=
  rfl

/-- An iterated twisted commutator of two operators that kill a vector kills that vector. -/
theorem twAd_apply_eq_zero {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    {x z : Module.End (RatFunc ℚ) M} {v : M} (hx : x v = 0) (hz : z v = 0)
    (ts : List (RatFunc ℚ)) : twAd x ts z v = 0 := by
  induction ts with
  | nil => exact hz
  | cons t ts ih =>
    rw [twAd_cons, LinearMap.sub_apply, Module.End.mul_apply, ih, map_zero, LinearMap.smul_apply,
      Module.End.mul_apply, hx, map_zero, smul_zero, sub_zero]

/-- The operators `E_i` of `V(λ)` satisfy the quantum Serre relations: the Serre element
commutes with the operators `F_l` and kills the highest weight vector, which generates. -/
theorem serre_opE (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) {i j : I} (hij : i ≠ j) :
    (uqDatum C R).serre i j (opE C n i) (opE C n j) = 0 := by
  have hcomm := fun l => (isPreRep C n R hwt).serre_e_mul_f (D := uqDatum C R) hij l
  have hv : (uqDatum C R).serre i j (opE C n i) (opE C n j) (Carrier.vector C n) = 0 :=
    twAd_apply_eq_zero (opE_vector C n i) (opE_vector C n j) _
  ext x
  obtain ⟨P, rfl⟩ := exists_smul_vector C n x
  rw [LinearMap.zero_apply]
  induction P using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil => rw [LusztigFree.word_nil, map_one, one_smul, hv]
      | cons l w ih =>
        rw [LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι, mul_smul, ← opF_apply,
          ← Module.End.mul_apply, hcomm l, Module.End.mul_apply, ih, map_zero]
    | hadd a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_zero]
    | hsmul c a ha =>
      have h1 : LusztigAlgebraB.mk C (c • a) = c • LusztigAlgebraB.mk C a := map_smul _ c a
      rw [h1, smul_assoc, LinearMap.map_smul, ha, smul_zero]

variable (wt) in
/-- `K_μ K_μ' = K_(μ + μ')` on `V(λ)`. -/
theorem opTorus_mul_opTorus (μ μ' : Λ) :
    opTorus C n R wt μ * opTorus C n R wt μ' = opTorus C n R wt (μ + μ') :=
  (opTorus_add C n R wt μ μ').symm

variable (wt) in
/-- `K_μ E_i = q ^ (μ | α_i) E_i K_μ` on `V(λ)`, with the power of the unit `q`. -/
theorem opTorus_mul_opE (μ : Λ) (i : I) :
    opTorus C n R wt μ * opE C n i =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ R.pairing i μ : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • (opE C n i * opTorus C n R wt μ) := by
  rw [opTorus_opE, val_mk0_X_zpow]

variable (wt) in
/-- `K_μ F_i = q ^ (-(μ | α_i)) F_i K_μ` on `V(λ)`, with the power of the unit `q`. -/
theorem opTorus_mul_opF (μ : Λ) (i : I) :
    opTorus C n R wt μ * opF C n i =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ (-R.pairing i μ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • (opF C n i * opTorus C n R wt μ) := by
  rw [opTorus_opF, val_mk0_X_zpow, map_neg]

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` on `V(λ)`, where `K_i = K_(α_i)` and
`q_i = q ^ (d i)`. -/
theorem opE_mul_opF_sub_opTorus (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    opE C n i * opF C n i - opF C n i * opE C n i =
      ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) - (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)⁻¹ :
          (RatFunc ℚ)ˣ))⁻¹ • (opTorus C n R wt (R.root i) - opTorus C n R wt (-R.root i)) := by
  rw [(isPreRep C n R hwt).e_f i, add_sub_cancel_left]
  rfl

/-- `E_i F_j = F_j E_i` on `V(λ)` for `i ≠ j`. -/
theorem opE_mul_opF_of_ne (i j : I) (hij : i ≠ j) :
    opE C n i * opF C n j = opF C n j * opE C n i := by
  ext x
  exact opE_opF_of_ne C n (Ne.symm hij) x

/-- The quantum Serre relations in the operators `E_i` of `V(λ)`. -/
theorem qSerre_opE (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i j : I) (hij : i ≠ j) :
    qSerre (RatFunc ℚ) ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
      (C.serreExp i j) (opE C n i) (opE C n j) = 0 := by
  rw [← Uq.serreDatum_serre (R := R) hij]
  exact serre_opE C n R hwt hij

/-- The quantum Serre relations in the operators `F_i` of `V(λ)`. -/
theorem qSerre_opF (i j : I) (hij : i ≠ j) :
    qSerre (RatFunc ℚ) ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i)
      (C.serreExp i j) (opF C n i) (opF C n j) = 0 := by
  rw [← actionHom_theta, ← actionHom_theta, ← map_qSerre, LusztigAlgebraB.qSerre_theta C hij,
    map_zero]

/-- The representation of the quantum group `U_q(𝔤)` over `ℚ(q)` on the integrable module
`V(λ)`, for lattice data `R` and a weight `wt : μ ↦ (μ | λ)` with `(α_i | λ) = d_i n_i`: the
algebra map that sends the generators `E_i`, `F_i`, `K_μ` to the operators `opE`, `opF`,
`opTorus`, which satisfy the defining relations. -/
def rep (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (Carrier C n) :=
  Uq.lift (opE C n) (opF C n) (opTorus C n R wt) (opTorus_zero C n R wt)
    (opTorus_mul_opTorus C n R wt) (opTorus_mul_opE C n R wt) (opTorus_mul_opF C n R wt)
    (opE_mul_opF_sub_opTorus C n R hwt) (opE_mul_opF_of_ne C n) (qSerre_opE C n R hwt)
    (qSerre_opF C n)

/-- The representation sends `E_i` to the operator `E_i` of `V(λ)`. -/
@[simp] theorem rep_E (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    rep C n R hwt (Uq.E _ _ R i) = opE C n i :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- The representation sends `F_i` to the operator `F_i` of `V(λ)`: the action of `θ_i`. -/
@[simp] theorem rep_F (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    rep C n R hwt (Uq.F _ _ R i) = opF C n i :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- The representation sends `K_μ` to the operator `K_μ` of `V(λ)`. -/
@[simp] theorem rep_K (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (μ : Λ) :
    rep C n R hwt (Uq.K _ _ R μ) = opTorus C n R wt μ :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- The representation sends `K_(α_i)` to the operator `K_i` of `V(λ)`. -/
theorem rep_K_root (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) (i : I) :
    rep C n R hwt (Uq.K _ _ R (R.root i)) = opK C n i := by
  rw [rep_K, opTorus_root C n R hwt]

section Module

/-- A module structure given by a map of algebras into the operators is compatible with the
scalars. -/
theorem isScalarTower_compHom {k A V : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    [AddCommMonoid V] [Module k V] (φ : A →ₐ[k] Module.End k V) :
    letI := Module.compHom V φ.toRingHom
    IsScalarTower k A V :=
  letI := Module.compHom V φ.toRingHom
  ⟨fun a u x => by
    change φ (a • u) x = a • φ u x
    rw [map_smul, LinearMap.smul_apply]⟩

/-- The structure of a module over the quantum group `U_q(𝔤)` on `V(λ)`, through the
representation `rep`. -/
@[reducible] def uqModule (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
      (Carrier C n) :=
  Module.compHom (Carrier C n) (rep C n R hwt).toRingHom

/-- The scalar multiplication by an element of the quantum group is its operator. -/
theorem uqModule_smul (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i)
    (u : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
    (x : Carrier C n) :
    letI := uqModule C n R hwt
    u • x = rep C n R hwt u x :=
  rfl

/-- The module structure over the quantum group is compatible with the scalars of `ℚ(q)`. -/
theorem uqModule_isScalarTower (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
      (Carrier C n) := by
  let _ := uqModule C n R hwt
  refine ⟨fun a u x => ?_⟩
  rw [uqModule_smul, uqModule_smul, map_smul, LinearMap.smul_apply]

end Module

end IntegrableModule

end QuantumGroup
