/-
The open Hopf links of the modules `V_α` of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.QuantumGroup.UnrolledBraiding
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.ModifiedTrace.HopfLink
import Canon.Lemmas.CGP.ModifiedDim

/-!
# Open Hopf links of the modules `V_α` of `U_q^H sl(2)`

Let `θ` be the twist of the weight modules of the unrolled quantum group at `q = exp (π i / r)`
(any natural automorphism of the identity functor whose components are inverse to the ribbon
operator).  The right partial trace of a morphism `f : V ⊗ W ⟶ V' ⊗ W` is computed in a basis of
`W` with the pivot `K ^ (1 - r)`.  For the double braiding of `V_α ⊗ V_β` this gives the open
Hopf link of `V_β` around `V_α`, the scalar

`∑_{j < r} q ^ (α (β + r - 1 - 2 j)) = q ^ (α β) ∑_{j < r} q ^ (α (r - 1 - 2 j))`,

and `(∑_{j < r} q ^ (α (r - 1 - 2 j))) {α} = {r α}`.  The scalar does not vanish when `α` is not
an integer or is an integer multiple of `r`.  For such `α` the module `V_α` is ambidextrous,
because the endomorphisms of `V_α ⊗ V_α` commute.

The file begins with the braiding `c_{V,W} : V ⊗ W → W ⊗ V` of
`QuantumGroup.UnrolledSl2.WeightModuleB.instBraidedCategory`, the R-matrix followed by the flip,
on tensors of weight vectors.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.braiding_apply_tmul`: the braiding on weight vectors.
* `QuantumGroup.UnrolledSl2.WeightModuleB.braiding_apply_tmul_of_E_apply_eq_zero`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.braiding_apply_tmul_of_F_apply_eq_zero`: on a highest
  weight vector in the first factor, or a lowest weight vector in the second, the braiding is
  `q ^ (μ ν / 2)` times the flip.
* `QuantumGroup.UnrolledSl2.WeightModuleB.rightPartialTrace_hom_val_apply_of_ribbonSum`: the right
  partial trace in a basis.
* `QuantumGroup.UnrolledSl2.WeightModuleB.rightPartialTrace_monodromy_typicalModule`: the open
  Hopf link of `V_β` around `V_α`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.sum_qPow_mul_qBrace`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.sum_qPow_ne_zero`: the value of the scalar.
* `QuantumGroup.UnrolledSl2.WeightModuleB.modifiedDim_mul_sum_qPow`: the scalar times the modified
  dimension of `V_α` is `(-1) ^ (r - 1) r`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isAmbidextrous_typicalModule`: `V_α` is ambidextrous.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace LinearMap

/-- The coevaluation element of a finite-dimensional vector space is `∑ bᵢ ⊗ bᵢ*` for every
basis `b`. -/
theorem coevaluation_apply_one_eq_sum_basis {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Fintype ι] (b : Module.Basis ι k V) :
    coevaluation k V 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  apply tensorDualToEnd_injective
  rw [tensorDualToEnd_coevaluation]
  apply LinearMap.ext
  intro x
  simp only [map_sum, LinearMap.sum_apply, tensorDualToEnd_tmul, Module.Basis.coord_apply,
    LinearMap.id_apply]
  exact (b.sum_repr x).symm

end LinearMap

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

section Braiding

variable {r : ℕ} [NeZero r] (V W : WeightModuleB r)

/-- The linear map under the braiding is the R-matrix followed by the flip. -/
theorem braiding_hom_hom_val :
    (β_ V W).hom.hom.1 = (TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix V W :=
  rfl

/-- The linear map under the inverse of the braiding is the flip followed by the inverse of the
R-matrix. -/
theorem braiding_inv_hom_val :
    (β_ V W).inv.hom.1 =
      (rMatrixEquiv V W).symm.toLinearMap ∘ₗ (TensorProduct.comm ℂ V.obj.V W.obj.V).symm :=
  rfl

variable {V W}

/-- The braiding on the tensor product of two weight vectors of weights `μ` and `ν`:
`c (v ⊗ w) = ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) q ^ ((μ + 2 n) (ν - 2 n) / 2)
  F ^ n w ⊗ E ^ n v`. -/
theorem braiding_apply_tmul {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (rCoeff r n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((W.obj.ρ F ^ n) w ⊗ₜ[ℂ] (V.obj.ρ E ^ n) v) := by
  change (TensorProduct.comm ℂ V.obj.V W.obj.V) (rMatrix V W (v ⊗ₜ[ℂ] w)) = _
  rw [rMatrix_apply_tmul hv hw, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, TensorProduct.comm_tmul]

/-- On a highest weight vector `v` of weight `μ` and a vector `w` of weight `ν` the braiding is
`c (v ⊗ w) = q ^ (μ ν / 2) w ⊗ v`. -/
theorem braiding_apply_tmul_of_E_apply_eq_zero {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hE : V.obj.ρ E v = 0) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (w ⊗ₜ[ℂ] v) := by
  change (TensorProduct.comm ℂ V.obj.V W.obj.V) (rOperator V W (v ⊗ₜ[ℂ] w)) = _
  rw [rOperator_apply_tmul_of_E_apply_eq_zero hv hw hE, map_smul, TensorProduct.comm_tmul]

/-- On a vector `v` of weight `μ` and a lowest weight vector `w` of weight `ν` the braiding is
`c (v ⊗ w) = q ^ (μ ν / 2) w ⊗ v`. -/
theorem braiding_apply_tmul_of_F_apply_eq_zero {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) (hF : W.obj.ρ F w = 0) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = CGP.qPow r (μ * ν / 2) • (w ⊗ₜ[ℂ] v) := by
  change (TensorProduct.comm ℂ V.obj.V W.obj.V) (rOperator V W (v ⊗ₜ[ℂ] w)) = _
  rw [rOperator_apply_tmul_of_F_apply_eq_zero hv hw hF, map_smul, TensorProduct.comm_tmul]

end Braiding

section PartialTrace

variable {r : ℕ} [NeZero r]

/-- The right partial trace of a morphism of weight modules, for a natural automorphism `θ` of
the identity functor whose components are inverse to the ribbon operator (the twist of the
category), in a basis `b` of the module that is closed off:
`x ↦ ∑ⱼ (id ⊗ bⱼ* ∘ K ^ (1 - r)) (f (x ⊗ bⱼ))`. -/
theorem rightPartialTrace_hom_val_apply_of_ribbonSum
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    {V V' : WeightModuleB r} (W : WeightModuleB r)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W.obj.V) (f : V ⊗ W ⟶ V' ⊗ W) (x : V.obj.V) :
    (ModifiedTrace.rightPartialTrace θ W f).hom.1 x =
      ∑ j, TensorProduct.rid ℂ V'.obj.V
        (TensorProduct.map LinearMap.id (b.coord j ∘ₗ (W.obj.ρ Kinv ^ (r - 1)))
          (f.hom.1 (x ⊗ₜ[ℂ] b j))) := by
  have hH : ∀ (y : (V' ⊗ W).obj.V) (φ : Module.Dual ℂ W.obj.V),
      ((α_ V' W (Wᘁ : WeightModuleB r)).hom ≫
        V' ◁ ModifiedTrace.twistedEvaluation θ W ≫ (ρ_ V').hom).hom.1 (y ⊗ₜ[ℂ] φ) =
        TensorProduct.rid ℂ V'.obj.V
          (TensorProduct.map LinearMap.id (φ ∘ₗ (W.obj.ρ Kinv ^ (r - 1))) y) := by
    intro y φ
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a w =>
      have h1 : ((α_ V' W (Wᘁ : WeightModuleB r)).hom ≫
          V' ◁ ModifiedTrace.twistedEvaluation θ W ≫ (ρ_ V').hom).hom.1
            ((a ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] φ) =
          (show ℂ from (ModifiedTrace.twistedEvaluation θ W).hom.1 (w ⊗ₜ[ℂ] φ)) • a :=
        rfl
      rw [h1, show (ModifiedTrace.twistedEvaluation θ W).hom.1 (w ⊗ₜ[ℂ] φ) = _ from
        twistedEvaluation_apply_of_ribbonSum W θ hθ w φ]
      rfl
  have h1 : (ModifiedTrace.rightPartialTrace θ W f).hom.1 x =
      ((α_ V W (Wᘁ : WeightModuleB r)).inv ≫ f ▷ (Wᘁ : WeightModuleB r) ≫
        (α_ V' W (Wᘁ : WeightModuleB r)).hom ≫
        V' ◁ ModifiedTrace.twistedEvaluation θ W ≫ (ρ_ V').hom).hom.1
        (x ⊗ₜ[ℂ] coevaluation ℂ W.obj.V 1) := rfl
  rw [h1, LinearMap.coevaluation_apply_one_eq_sum_basis b, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hH (f.hom.1 (x ⊗ₜ[ℂ] b j)) (b.coord j)

end PartialTrace

section HopfLink

variable {r : ℕ} [NeZero r]

/-- In `V_β`, the `j`-th coordinate of `K ^ (-m) E ^ n v_j` is `q ^ (-(β + r - 1 - 2 j) m)` for
`n = 0` and vanishes for `n > 0`. -/
theorem typicalModule_Kinv_pow_E_pow_single_apply (β : ℂ) (j : Fin r) (m n : ℕ) :
    (((typicalModule r β).obj.ρ Kinv ^ m)
        (((typicalModule r β).obj.ρ E ^ n) (Pi.single j 1))) j =
      if n = 0 then CGP.qPow r (-((β + r - 1 - 2 * (j : ℕ)) * m)) else 0 := by
  have hc := hwCoeff_cast_self r (β + r - 1)
  have hw : (typicalModule r β).obj.ρ H (Pi.single j 1) =
      (β + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) := highestWeightRep_H_single hc j
  have hE := H_apply_E_pow hw n
  rw [Kinv_pow_apply hE m, Pi.smul_apply, smul_eq_mul]
  split_ifs with hn
  · subst hn
    rw [pow_zero, Module.End.one_apply, Pi.single_eq_same, mul_one]
    congr 2
    push_cast
    ring
  · have h0 : (LinearMap.proj j : Module.Dual ℂ (Fin r → ℂ))
        (((typicalModule r β).obj.ρ E ^ n) (Pi.single j 1)) = 0 := by
      refine dual_apply_eq_zero_of_ne (typicalModule r β) hE
        (rightDual_typicalModule_H_proj β j) ?_
      intro h
      have h2 : (2 : ℂ) * n = 0 := by linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact two_ne_zero h3
      · exact hn (Nat.cast_eq_zero.1 h3)
    rw [LinearMap.proj_apply] at h0
    rw [h0, mul_zero]

/-- The open Hopf link of `V_β` around `V_α`, for a natural automorphism `θ` of the identity
functor whose components are inverse to the ribbon operator: the right partial trace over `V_β`
of the double braiding of `V_α ⊗ V_β` is the scalar `∑_{j < r} q ^ (α (β + r - 1 - 2 j))`. -/
theorem rightPartialTrace_monodromy_typicalModule
    (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (α β : ℂ) :
    ModifiedTrace.rightPartialTrace θ (typicalModule r β)
        ((β_ (typicalModule r α) (typicalModule r β)).hom ≫
          (β_ (typicalModule r β) (typicalModule r α)).hom) =
      (∑ j : Fin r, CGP.qPow r (α * (β + r - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r α) := by
  have hr : 0 < r := NeZero.pos r
  have hcα := hwCoeff_cast_self r (α + r - 1)
  have hcβ := hwCoeff_cast_self r (β + r - 1)
  rw [typicalModule_end_eq_smul_id hr α (ModifiedTrace.rightPartialTrace θ
    (typicalModule r β) ((β_ (typicalModule r α) (typicalModule r β)).hom ≫
      (β_ (typicalModule r β) (typicalModule r α)).hom))]
  congr 1
  rw [rightPartialTrace_hom_val_apply_of_ribbonSum θ hθ (typicalModule r β)
    (Pi.basisFun ℂ (Fin r)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hv : (typicalModule r α).obj.ρ H (Pi.single ⟨0, hr⟩ 1) =
      (α + r - 1) • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := by
    have h := highestWeightRep_H_single hcα (⟨0, hr⟩ : Fin r)
    simpa using h
  have hE : (typicalModule r α).obj.ρ E (Pi.single ⟨0, hr⟩ 1) = 0 :=
    highestWeightRep_E_single_zero hcα hr
  have hw : (typicalModule r β).obj.ρ H (Pi.single j 1) =
      (β + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) := highestWeightRep_H_single hcβ j
  have h1 : ((β_ (typicalModule r α) (typicalModule r β)).hom ≫
        (β_ (typicalModule r β) (typicalModule r α)).hom).hom.1
        ((Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin r)) j) =
      (β_ (typicalModule r β) (typicalModule r α)).hom.hom.1
        ((β_ (typicalModule r α) (typicalModule r β)).hom.hom.1
          ((Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ))) := by
    rw [Pi.basisFun_apply]
    rfl
  have hcoord : (Pi.basisFun ℂ (Fin r)).coord j = LinearMap.proj j := by
    refine LinearMap.ext fun w => ?_
    rw [Module.Basis.coord_apply, Pi.basisFun_repr, LinearMap.proj_apply]
  rw [h1, braiding_apply_tmul_of_E_apply_eq_zero hv hw hE, map_smul, braiding_apply_tmul hw hv,
    map_smul, map_smul, map_sum, map_sum, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_eq_single 0]
  · rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, hcoord, LinearMap.proj_apply,
      typicalModule_Kinv_pow_E_pow_single_apply, if_pos rfl, pow_zero, Module.End.one_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, rCoeff_zero, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one, one_mul, ← CGP.QPow.add, ← CGP.QPow.add]
    apply CGP.QPow.congr
    have h2 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
      rw [Nat.cast_sub hr]
      simp
    rw [h2]
    push_cast
    ring
  · intro n _ hn
    rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, hcoord, LinearMap.proj_apply,
      typicalModule_Kinv_pow_E_pow_single_apply, if_neg hn, zero_smul, smul_zero]
    rfl
  · intro h
    exact absurd (Finset.mem_range.2 hr) h

end HopfLink

section Scalars

variable {r : ℕ}

/-- The open Hopf link scalar `∑_j q ^ (α (β + r - 1 - 2 j))` is `q ^ (α β)` times the sum
`∑_j q ^ (α (r - 1 - 2 j))`. -/
theorem sum_qPow_mul_add_eq (α β : ℂ) :
    ∑ j : Fin r, CGP.qPow r (α * (β + r - 1 - 2 * (j : ℕ))) =
      CGP.qPow r (α * β) * ∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j)) := by
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun j => CGP.qPow r (α * β) * CGP.qPow r (α * (r - 1 - 2 * j))) r]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← CGP.QPow.add]
  apply CGP.QPow.congr
  ring

/-- `(∑_{j < r} q ^ (α (r - 1 - 2 j))) {α} = {r α}`. -/
theorem sum_qPow_mul_qBrace (α : ℂ) :
    (∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j))) * CGP.qBrace r α =
      CGP.qBrace r (r * α) := by
  have h : ∀ j : ℕ, CGP.qPow r (α * (r - 1 - 2 * j)) * CGP.qBrace r α =
      CGP.qPow r (α * (r - 2 * j)) - CGP.qPow r (α * (r - 2 * (j + 1 : ℕ))) := by
    intro j
    unfold CGP.qBrace
    rw [mul_sub, ← CGP.QPow.add, ← CGP.QPow.add]
    congr 2
    · ring
    · push_cast
      ring
  rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ => h j,
    Finset.sum_range_sub' fun j : ℕ => CGP.qPow r (α * (r - 2 * j))]
  unfold CGP.qBrace
  congr 2
  · push_cast
    ring
  · ring

/-- `∑_{j < r} q ^ (k r (r - 1 - 2 j)) = r (-1) ^ (k (r - 1))` for an integer `k`. -/
theorem sum_qPow_intCast_mul_self (hr : r ≠ 0) (k : ℤ) :
    ∑ j ∈ Finset.range r, CGP.qPow r ((k : ℂ) * r * (r - 1 - 2 * j)) =
      r * (-1) ^ (k * ((r : ℤ) - 1)) := by
  have h : ∀ j : ℕ, CGP.qPow r ((k : ℂ) * r * (r - 1 - 2 * j)) =
      (-1) ^ (k * ((r : ℤ) - 1)) := by
    intro j
    have h1 : (k : ℂ) * r * (r - 1 - 2 * j) = ((k * ((r : ℤ) - 1 - 2 * j) : ℤ) : ℂ) * r := by
      push_cast
      ring
    have h2 : k * ((r : ℤ) - 1 - 2 * j) = k * ((r : ℤ) - 1) + 2 * (-(k * j)) := by ring
    have h3 : (-1 : ℂ) ^ (2 * -(k * (j : ℤ))) = 1 := by
      rw [zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
    rw [h1, qPow_intCast_mul_cast_self hr, h2, zpow_add₀ (neg_ne_zero.2 one_ne_zero), h3,
      mul_one]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The sum `∑_{j < r} q ^ (α (r - 1 - 2 j))` does not vanish when `α` is not an integer or is
an integer multiple of `r`. -/
theorem sum_qPow_ne_zero (hr : r ≠ 0) {α : ℂ} (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) :
    ∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j)) ≠ 0 := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rcases hα with hα | ⟨a, rfl⟩
  · intro h0
    have h := sum_qPow_mul_qBrace (r := r) α
    rw [h0, zero_mul] at h
    obtain ⟨n, hn⟩ := (CGP.QBrace.eq_zero_iff hr _).1 h.symm
    exact hα n (mul_left_cancel₀ hr' (by rw [hn, mul_comm]))
  · rw [sum_qPow_intCast_mul_self hr]
    exact mul_ne_zero hr' (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- The product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` (the modified dimension
of `V_α`) times the sum `∑_{j < r} q ^ (α (r - 1 - 2 j))` is `(-1) ^ (r - 1) r` when `α` is not
an integer or is an integer multiple of `r`. -/
theorem modifiedDim_mul_sum_qPow (hr : r ≠ 0) {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) :
    ((-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), CGP.qBrace r j / CGP.qBrace r (α + r - j)) *
        ∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j)) =
      (-1) ^ (r - 1) * r := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  rcases hα with hα | ⟨a, rfl⟩
  · have h1 : CGP.qBrace r α ≠ 0 := by
      rw [Ne, CGP.QBrace.eq_zero_iff hr]
      rintro ⟨n, hn⟩
      exact hα (n * r) (by rw [hn]; push_cast; ring)
    have h2 : CGP.qBrace r (r * α) ≠ 0 := by
      rw [Ne, CGP.QBrace.eq_zero_iff hr]
      rintro ⟨n, hn⟩
      exact hα n (mul_left_cancel₀ hr' (by rw [hn, mul_comm]))
    have h3 := sum_qPow_mul_qBrace (r := r) α
    have h4 := sum_qPow_ne_zero hr (Or.inl hα)
    rw [CGP.ModifiedDim.eq_of_not_int hr hα, ← h3]
    field_simp
  · rw [sum_qPow_intCast_mul_self hr, CGP.ModifiedDim.intCast_mul_self hr]
    have h1 : ((-1 : ℂ)) ^ ((a.natAbs + 1) * (r - 1)) * (-1) ^ (a * ((r : ℤ) - 1)) =
        (-1) ^ (r - 1) := by
      have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hr)]
        simp
      rw [← zpow_natCast, ← zpow_natCast (-1 : ℂ) (r - 1),
        ← zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := ℂ)))]
      push_cast
      rw [hr1]
      obtain ⟨m, hm⟩ : ∃ m : ℤ, |a| + a = 2 * m := by
        rcases abs_choice a with h | h
        · exact ⟨a, by rw [h]; ring⟩
        · exact ⟨0, by rw [h]; ring⟩
      have h2 : (|a| + 1) * ((r : ℤ) - 1) + a * ((r : ℤ) - 1) =
          ((r : ℤ) - 1) + 2 * (m * ((r : ℤ) - 1)) := by
        linear_combination ((r : ℤ) - 1) * hm
      have h3 : (-1 : ℂ) ^ (2 * (m * ((r : ℤ) - 1))) = 1 := by
        rw [zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
      rw [h2, zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := ℂ))), h3, mul_one]
    linear_combination (r : ℂ) * h1

end Scalars

section Ambidextrous

variable {r : ℕ} [NeZero r]

/-- For `α` not an integer or an integer multiple of `r`, the module `V_α` is ambidextrous,
for every ribbon twist `θ` of the category of weight modules: the endomorphisms of `V_α ⊗ V_α`
commute with its braiding. -/
theorem isAmbidextrous_typicalModule (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : TensorCat.IsRibbon θ) {α : ℂ} (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) :
    ModifiedTrace.IsAmbidextrous ℂ θ (typicalModule r α) :=
  ModifiedTrace.isAmbidextrous_of_braiding_comm θ hθ _
    (typicalModule_smul_id_bijective (NeZero.pos r) α) fun f =>
    typicalModule_tensor_hom_comm α hα _ f

end Ambidextrous

end WeightModuleB

end UnrolledSl2

end QuantumGroup
