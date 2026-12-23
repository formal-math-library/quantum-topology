/-
The double braiding at the coevaluation for SL₂ at a root of unity.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Moment
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.TwistSum
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiActionRankOne
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho

/-!
# The double braiding at the coevaluation for `SL₂`

Let `q = s²` have finite order.  On weight `x` the Drinfeld operator `d` is the series in
`E^(n) F^(n)` and the contraction `u` of `R` with the coevaluation the series in `F^(n) E^(n)`,
so `u = q^(-2x) d`.  As `z = q^(-x) d` is an endomorphism in `Rep_q(SL₂)` it passes `R₂₁`, and
`R₂₁ R` sends the coevaluation to `z² η = θ⁻² η`.

* `ShortProofs.CharacterVariety.Vacuum.isDoubleBraidingTwist_sl2`: the supposition of the vacuum
  argument holds.
* `ShortProofs.CharacterVariety.Vacuum.nontrivial_quantumCharacterVariety_sl2`: the quantised
  character variety of `SL₂` is not zero.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization Finset
open QuantumGroup.ReductiveDatum (sl2)
open ShortProofs.CharacterVariety.Model (dualObj)

noncomputable section

-- the dual object carries the dual space up to unfolding
set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.CharacterVariety.Vacuum

variable {s : ℂˣ}

/-- The divided power of `E` on an object of `Rep_q(SL₂)`. -/
abbrev opE (V : LusztigRep sl2 ℂ (s ^ 2)) (n : ℕ) : Module.End ℂ V.V :=
  V.ρ (RestrictedUq.E sl2.latticeDatum ℂ (s ^ 2) (default : Fin 1) n)

/-- The divided power of `F` on an object of `Rep_q(SL₂)`. -/
abbrev opF (V : LusztigRep sl2 ℂ (s ^ 2)) (n : ℕ) : Module.End ℂ V.V :=
  V.ρ (RestrictedUq.F sl2.latticeDatum ℂ (s ^ 2) (default : Fin 1) n)

/-- The coefficient of `F^(n) ⊗ E^(n)` in the R-matrix. -/
abbrev rCoeff (q : ℂˣ) (n : ℕ) : ℂ :=
  (-1) ^ n * (((q ^ (-(n.choose 2 : ℤ)) : ℂˣ) : ℂ)) * curlyQFactorial q n

theorem sq_zpow (e : ℤ) : (s ^ 2) ^ e = s ^ (2 * e) := by
  rw [← zpow_natCast, ← zpow_mul]
  rfl

theorem root_apply (x : ℤ) : sl2.latticeDatum.root (default : Fin 1) x = x := by
  change ((1 : ℕ) : ℤ) * x = x
  rw [Nat.cast_one, one_mul]

theorem cast_mul_pred (n : ℕ) : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * n - n := by
  cases n with
  | zero => simp
  | succ m => push_cast [Nat.add_sub_cancel]; ring

theorem opE_mem {V : LusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.V} (hv : v ∈ V.weight x) (n : ℕ) :
    opE V n v ∈ V.weight (x + 2 * n) := by
  have h := V.E_mem default n x v hv
  rwa [show x + n • sl2.root (default : Fin 1) = x + 2 * (n : ℤ) by
    rw [nsmul_eq_mul, mul_comm]; rfl] at h

theorem opF_mem {V : LusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.V} (hv : v ∈ V.weight x) (n : ℕ) :
    opF V n v ∈ V.weight (x - 2 * n) := by
  have h := V.F_mem default n x v hv
  rwa [show x - n • sl2.root (default : Fin 1) = x - 2 * (n : ℤ) by
    rw [nsmul_eq_mul, mul_comm]; rfl] at h

/-- `K` multiplies degree `x` by `q ^ x`. -/
theorem pow_K_apply {V : LusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.V} (hv : v ∈ V.weight x)
    (μ : ℤ →+ ℤ) (n : ℕ) :
    V.ρ (RestrictedUq.K sl2.latticeDatum ℂ (s ^ 2) μ ^ n) v =
      ((s ^ (2 * (n : ℤ) * μ x) : ℂˣ) : ℂ) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (RestrictedUq.K sl2.latticeDatum ℂ (s ^ 2) μ), map_mul, Module.End.mul_apply,
      V.K_apply μ x v hv, map_smul, ih, smul_smul,
      ← Units.val_mul, sq_zpow, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The action of `S E^(n)` on a weight vector. -/
theorem antipode_opE {V : LusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.V} (hv : v ∈ V.weight x)
    (n : ℕ) :
    V.ρ (RestrictedUq.antipodeHom sl2.latticeDatum ℂ (s ^ 2)
      (RestrictedUq.E sl2.latticeDatum ℂ (s ^ 2) (default : Fin 1) n)).unop v =
      ((-1) ^ n * ((s ^ (-2 * ((n : ℤ) * n - n + n * x)) : ℂˣ) : ℂ)) • opE V n v := by
  rw [RestrictedUq.antipodeHom_E, MulOpposite.unop_op, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, pow_K_apply hv, map_smul, smul_smul, mul_assoc,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 4
  rw [show sl2.cartan.d (default : Fin 1) = 1 from rfl, pow_one, ← zpow_natCast _ (n * (n - 1)),
    inv_zpow, sq_zpow, ← zpow_neg, ← zpow_add, cast_mul_pred, AddMonoidHom.neg_apply,
    root_apply]
  congr 1
  ring

/-- The action of `S F^(n)` on a weight vector. -/
theorem antipode_opF {V : LusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.V} (hv : v ∈ V.weight x)
    (n : ℕ) :
    V.ρ (RestrictedUq.antipodeHom sl2.latticeDatum ℂ (s ^ 2)
      (RestrictedUq.F sl2.latticeDatum ℂ (s ^ 2) (default : Fin 1) n)).unop v =
      ((-1) ^ n * ((s ^ (2 * ((n : ℤ) * x - n * n - n)) : ℂˣ) : ℂ)) • opF V n v := by
  rw [RestrictedUq.antipodeHom_F, MulOpposite.unop_op, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, pow_K_apply (opF_mem hv n), smul_smul, mul_assoc,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 4
  rw [show sl2.cartan.d (default : Fin 1) = 1 from rfl, pow_one, ← zpow_natCast _ (n * (n - 1)),
    sq_zpow, ← zpow_add, cast_mul_pred, root_apply]
  congr 1
  ring

/-- `E^(n) F^(n)` on a weight vector. -/
theorem opE_opF {V : LusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.V} (hv : v ∈ V.weight x) (n : ℕ) :
    opE V n (opF V n v) = ∑ t ∈ range (n + 1),
      qBinomialInt (s ^ 2) x t • opF V (n - t) (opE V (n - t) v) := by
  rw [← Module.End.mul_apply, ← map_mul, RestrictedUq.E_mul_F, min_self, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun t ht => ?_
  have := mem_range.1 ht
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    V.kBinomial_apply default _ t _ _ (opE_mem hv (n - t)), map_smul]
  congr 2
  · exact pow_one _
  · change x + 2 * ((n - t : ℕ) : ℤ) + _ = x
    omega

/-- The scalar on weight `x` of `R` contracted with the dual. -/
theorem coeff_eq (x : ℤ) (n : ℕ) :
    rCoeff (s ^ 2) n *
        ((-1) ^ n * ((s ^ (x * x + 2 * ((n : ℤ) * (n + 1 - x))) : ℂˣ) : ℂ)) =
      ((s ^ (x * x) : ℂˣ) : ℂ) * drinfeldCoeff (s ^ 2) x n := by
  rw [drinfeldCoeff, rCoeff, sq_zpow, sq_zpow,
    show 2 * ((n : ℤ) * (n + 1 - x) - n.choose 2) =
      2 * ((n : ℤ) * (n + 1 - x)) + 2 * -(n.choose 2 : ℤ) by ring,
    zpow_add, zpow_add, Units.val_mul, Units.val_mul]
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (((s ^ (2 * -(n.choose 2 : ℤ)) : ℂˣ) : ℂ)) *
    curlyQFactorial (s ^ 2) n * ((s ^ (x * x) : ℂˣ) : ℂ) *
      ((s ^ (2 * ((n : ℤ) * (n + 1 - x))) : ℂˣ) : ℂ) *
        h1

variable {ℓ : ℕ} (hℓ : 0 < ℓ) (hq : (s ^ 2) ^ ℓ = 1)
include hℓ hq

/-- The R-matrix on homogeneous tensors. -/
theorem rMatrix_tmul {V W : FreeLusztigRep sl2 ℂ (s ^ 2)} {x y : ℤ} {v : V.obj.V} {w : W.obj.V}
    (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y) :
    rMatrix (LusztigRep.sl2RibbonDatum ℂ s) V W (v ⊗ₜ[ℂ] w) =
      ((s ^ (-(x * y)) : ℂˣ) : ℂ) •
        ∑ n ∈ range ℓ, rCoeff (s ^ 2) n • (opF V.obj n v ⊗ₜ[ℂ] opE W.obj n w) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, FreeLusztigRep.finsum_flipAction_eq_comm_quasiR W V
      isQuasiRMatrix_quasiFamily, LinearEquiv.conjAlgEquiv_apply_apply]
  simp only [TensorProduct.comm_symm, TensorProduct.comm_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.comm_comm, LusztigRep.sl2RibbonDatum_bicharacter, zpow_neg]
  congr 1
  rw [LusztigRep.quasiR_rankOne_apply_tmul]
  have hd : (s ^ 2) ^ sl2.cartan.d (default : Fin 1) = s ^ 2 := pow_one _
  simp only [hd]
  exact finsum_eq_sum_of_support_subset _ fun n hn => mem_range.2 (by
    by_contra h
    refine hn ?_
    simp only [curlyQFactorial_eq_zero _ hq hℓ (not_lt.1 h), mul_zero, zero_smul])

/-- The Drinfeld operator on a weight vector. -/
theorem drinfeldOperator_apply {V : FreeLusztigRep sl2 ℂ (s ^ 2)} {x : ℤ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) :
    drinfeldOperator (LusztigRep.sl2RibbonDatum ℂ s) V v = ((s ^ (x * x) : ℂˣ) : ℂ) •
      ∑ n ∈ range ℓ, drinfeldCoeff (s ^ 2) x n • opE V.obj n (opF V.obj n v) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine (Module.evalEquiv ℂ V.obj.V).injective
    (LusztigRep.linearMap_ext (V := (dualObj V).obj) fun y (f : Module.Dual ℂ V.obj.V) hf => ?_)
  rw [Module.evalEquiv_apply, Module.evalEquiv_apply]
  rw [drinfeldOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine (Module.apply_evalEquiv_symm_apply ℂ V.obj.V f _).trans ?_
  change contractLeft ℂ V.obj.V (TensorProduct.comm ℂ V.obj.V (Module.Dual ℂ V.obj.V)
    (rMatrix _ V (dualObj V) (v ⊗ₜ[ℂ] f))) = f (_ • _)
  rw [rMatrix_tmul hℓ hq hv hf]
  simp only [map_smul, map_sum, smul_sum, smul_eq_mul, smul_smul]
  refine sum_congr rfl fun n _ => ?_
  change _ * f (V.obj.ρ (RestrictedUq.antipodeHom sl2.latticeDatum ℂ (s ^ 2) _).unop
    (opF V.obj n v)) = _
  rw [antipode_opE (opF_mem hv n), map_smul, smul_eq_mul]
  by_cases hy : y = -x
  · subst hy
    rw [← coeff_eq x n]
    rw [show x * x + 2 * ((n : ℤ) * (n + 1 - x)) =
      -(x * -x) + -2 * ((n : ℤ) * n - n + n * (x - 2 * n)) by ring, zpow_add, Units.val_mul]
    ring
  · have h0 : f (opE V.obj n (opF V.obj n v)) = 0 := by
      have h := opE_mem (opF_mem hv n) n
      rw [show x - 2 * (n : ℤ) + 2 * n = x by ring] at h
      exact V.obj.apply_eq_zero_of_mem_dualWeight (fun e => hy (eq_neg_of_add_eq_zero_left e)) hf h
    rw [h0, mul_zero, mul_zero, mul_zero]

omit hℓ hq

/-- An operator on `V ⊗ V*` that lowers through `X n` and `Y n`, read at the coevaluation. -/
theorem coevContract_apply_of_tmul {V : FreeLusztigRep sl2 ℂ (s ^ 2)}
    (L : Module.End ℂ (V.obj.V ⊗[ℂ] Module.Dual ℂ V.obj.V)) (X Y : ℕ → Module.End ℂ V.obj.V)
    (κ : ℕ → ℤ → ℂ) (δ : ℕ → ℤ) {y : ℤ} {w : V.obj.V}
    (hY : ∀ n, Y n w ∈ V.obj.weight (y + δ n))
    (hL : ∀ a, ∀ v ∈ V.obj.weight a, ∀ f ∈ V.obj.dualWeight (-a), L (v ⊗ₜ[ℂ] f) =
      ∑ n ∈ range ℓ, κ n a • (X n v ⊗ₜ[ℂ] (f ∘ₗ Y n))) :
    QuantumDModule.coevContract ℂ V.obj.V L w =
      ∑ n ∈ range ℓ, κ n (y + δ n) • X n (Y n w) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let T := LinearMap.tensorDualToEnd ℂ V.obj.V
  let Φ₁ := LinearMap.applyₗ (R := ℂ) w ∘ₗ T ∘ₗ L
  let Φ₂ := ∑ n ∈ range ℓ, κ n (y + δ n) • (X n ∘ₗ LinearMap.applyₗ (R := ℂ) (Y n w) ∘ₗ T)
  have hP : Module.projectiveCoevaluationElement ℂ V.obj.V ∈ LinearMap.eqLocus Φ₁ Φ₂ := by
    refine V.obj.projectiveCoevaluationElement_mem fun a v hv f hf => ?_
    simp only [LinearMap.mem_eqLocus, Φ₁, Φ₂, T, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, hL a v hv f hf, map_sum, map_smul,
      LinearMap.tensorDualToEnd_tmul]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : a = y + δ n
    · rw [← h]
    · rw [V.obj.apply_eq_zero_of_mem_dualWeight (fun e => h (by omega)) hf (hY n)]
      simp
  have hη : Module.projectiveCoevaluationElement ℂ V.obj.V = coevaluation ℂ V.obj.V 1 :=
    (Module.projectiveCoevaluation_apply_one ℂ V.obj.V).symm.trans
      (LinearMap.congr_fun (Module.projectiveCoevaluation_eq_coevaluation ℂ V.obj.V) 1)
  rw [LinearMap.mem_eqLocus, hη] at hP
  refine hP.trans ?_
  simp [Φ₂, T, LinearMap.tensorDualToEnd_coevaluation]

/-- The inverse of `K_2ρ` on a weight vector. -/
theorem pivotInv_apply {V : FreeLusztigRep sl2 ℂ (s ^ 2)} {y : ℤ} {w : V.obj.V}
    (hw : w ∈ V.obj.weight y) :
    (∑ᶠ x : ℤ, ((((LusztigRep.sl2RibbonDatum ℂ s).bicharacter x sl2.twoRho)⁻¹ : ℂˣ) : ℂ) •
      V.obj.proj x) w = ((s ^ (-2 * y) : ℂˣ) : ℂ) • w := by
  classical
  have : Module.Finite ℂ V.obj.V := V.property.1
  obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
  rw [finsum_eq_sum_of_support_subset _ (s := insert y S) fun x hx => ?_, LinearMap.sum_apply,
    sum_eq_single y (fun x _ hx => by
      rw [LinearMap.smul_apply, V.obj.proj_of_mem_of_ne hw hx.symm, smul_zero])
      (fun h => absurd (mem_insert_self y S) h), LinearMap.smul_apply, V.obj.proj_of_mem hw,
    LusztigRep.sl2RibbonDatum_bicharacter, show sl2.twoRho = (2 : ℤ) from
      ReductiveDatum.sl2_sum_twoRho_smul_root, ← zpow_neg, show -(y * 2) = -2 * y by ring]
  by_contra hxS
  refine hx ?_
  dsimp only
  rw [V.obj.linearMap_ext_of_finset (f := V.obj.proj x) (g := 0) hS fun z hz u hu =>
    V.obj.proj_of_mem_of_ne hu fun e => hxS (mem_insert_of_mem (e ▸ hz)), smul_zero]

include hℓ hq

/-- The contraction of `R` with the coevaluation is `q^(-2x) d` on weight `x`. -/
theorem coevContract_rMatrix_apply {V : FreeLusztigRep sl2 ℂ (s ^ 2)} {y : ℤ} {w : V.obj.V}
    (hw : w ∈ V.obj.weight y) :
    QuantumDModule.coevContract ℂ V.obj.V
        (rMatrix (LusztigRep.sl2RibbonDatum ℂ s) V (dualObj V)) w =
      ((s ^ (-4 * y) : ℂˣ) : ℂ) • drinfeldOperator (LusztigRep.sl2RibbonDatum ℂ s) V w := by
  refine (coevContract_apply_of_tmul (ℓ := ℓ) _ (fun n => opF V.obj n) (fun n => V.obj.ρ
      (RestrictedUq.antipodeHom sl2.latticeDatum ℂ (s ^ 2)
        (RestrictedUq.E sl2.latticeDatum ℂ (s ^ 2) (default : Fin 1) n)).unop)
    (fun n a => ((s ^ (a * a) : ℂˣ) : ℂ) * rCoeff (s ^ 2) n) (fun n => 2 * (n : ℤ)) (y := y)
    (fun n => by rw [antipode_opE hw]; exact Submodule.smul_mem _ _ (opE_mem hw n))
    fun a v hv f hf => ?_).trans ?_
  · refine (rMatrix_tmul hℓ hq hv hf).trans ?_
    rw [smul_sum, show -(a * -a) = a * a by ring]
    simp only [smul_smul]
    rfl
  · rw [drinfeldOperator_apply hℓ hq hw]
    simp only [opE_opF hw]
    rw [sum_drinfeldCoeff_smul (s ^ 2) hq y fun m => opF V.obj m (opE V.obj m w), smul_smul,
      smul_smul, smul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [antipode_opE hw, map_smul, smul_smul, smul_smul,
      show ((s ^ (-4 * y) : ℂˣ) : ℂ) * ((s ^ (y * y) : ℂˣ) : ℂ) *
          (((s ^ 2) ^ (2 * y) : ℂˣ) : ℂ) = ((s ^ (-y * -y) : ℂˣ) : ℂ) by
        rw [sq_zpow, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
          ← zpow_add]
        congr 2; ring,
      ← coeff_eq (-y) n]
    congr 1
    rw [show -y * -y + 2 * ((n : ℤ) * (n + 1 - -y)) =
      (y + 2 * n) * (y + 2 * n) + -2 * ((n : ℤ) * n - n + n * y) by ring, zpow_add, Units.val_mul]
    ring

/-- The exchanged R-matrix after `q^(-x)` on the first factor contracts to `q^(-x) d`. -/
theorem coevContract_rMatrixOp_apply {V : FreeLusztigRep sl2 ℂ (s ^ 2)}
    (P : Module.End ℂ V.obj.V)
    (hP : ∀ a, ∀ v ∈ V.obj.weight a, P v = ((s ^ (-2 * a) : ℂˣ) : ℂ) • v) {y : ℤ} {w : V.obj.V}
    (hw : w ∈ V.obj.weight y) :
    QuantumDModule.coevContract ℂ V.obj.V
        (rMatrixOp (LusztigRep.sl2RibbonDatum ℂ s) V (dualObj V) *
          P.rTensor (dualObj V).obj.V) w =
      ((s ^ (-2 * y) : ℂˣ) : ℂ) • drinfeldOperator (LusztigRep.sl2RibbonDatum ℂ s) V w := by
  refine (coevContract_apply_of_tmul (ℓ := ℓ) _ (fun n => opE V.obj n) (fun n => V.obj.ρ
      (RestrictedUq.antipodeHom sl2.latticeDatum ℂ (s ^ 2)
        (RestrictedUq.F sl2.latticeDatum ℂ (s ^ 2) (default : Fin 1) n)).unop)
    (fun n a => ((s ^ (a * a - 2 * a) : ℂˣ) : ℂ) * rCoeff (s ^ 2) n) (fun n => -(2 * (n : ℤ)))
    (y := y) (fun n => by
      rw [antipode_opF hw, ← sub_eq_add_neg]; exact Submodule.smul_mem _ _ (opF_mem hw n))
    fun a v hv f hf => ?_).trans ?_
  · let g : (dualObj V).obj.V := f
    change rMatrixOp (LusztigRep.sl2RibbonDatum ℂ s) V (dualObj V) (P v ⊗ₜ[ℂ] g) = _
    rw [hP a v hv, ← TensorProduct.smul_tmul', map_smul]
    change _ • TensorProduct.comm ℂ (dualObj V).obj.V V.obj.V
      (rMatrix (LusztigRep.sl2RibbonDatum ℂ s) (dualObj V) V (g ⊗ₜ[ℂ] v)) = _
    rw [rMatrix_tmul hℓ hq hf hv, map_smul, map_sum, smul_smul, smul_sum, ← Units.val_mul,
      ← zpow_add, show -2 * a + -(-a * a) = a * a - 2 * a by ring]
    simp only [map_smul, TensorProduct.comm_tmul, smul_smul]
    rfl
  · rw [drinfeldOperator_apply hℓ hq hw, smul_smul, smul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [antipode_opF hw, map_smul, smul_smul, smul_smul, mul_assoc _ _ (drinfeldCoeff _ _ _),
      ← coeff_eq y n, mul_assoc, ← mul_assoc _ ((-1 : ℂ) ^ n), ← mul_assoc]
    congr 1
    rw [show y + -(2 * (n : ℤ)) = y - 2 * n by ring,
      mul_comm ((-1 : ℂ) ^ n) ((s ^ _ : ℂˣ) : ℂ)]
    have e : ((s ^ ((y - 2 * (n : ℤ)) * (y - 2 * n) - 2 * (y - 2 * n)) : ℂˣ) : ℂ) *
        ((s ^ (2 * ((n : ℤ) * y - n * n - n)) : ℂˣ) : ℂ) = ((s ^ (-2 * y) : ℂˣ) : ℂ) *
          ((s ^ (y * y + 2 * ((n : ℤ) * (n + 1 - y))) : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2; ring
    linear_combination rCoeff (s ^ 2) n * (-1 : ℂ) ^ n * e

/-- `q^(-x) d` is an endomorphism in `Rep_q(SL₂)`. -/
theorem exists_endo_pivotInv_drinfeld (V : FreeLusztigRep sl2 ℂ (s ^ 2)) :
    ∃ f : V ⟶ V, ∀ x, ∀ v ∈ V.obj.weight x, f.hom.1 v =
      ((s ^ (-2 * x) : ℂˣ) : ℂ) • drinfeldOperator (LusztigRep.sl2RibbonDatum ℂ s) V v := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  obtain ⟨c, hc⟩ := exists_braiding (LusztigRep.sl2RibbonDatum ℂ s) V (dualObj V)
  let Vd := dualObj V
  let Vdd := dualObj Vd
  let : ExactPairing Vd Vdd := Model.dualPairing Vd
  let ω : 𝟙_ (FreeLusztigRep sl2 ℂ (s ^ 2)) ⟶ Vd ⊗ V := η_ V (dualObj V) ≫ c
  let h : Vdd ⟶ V := (ρ_ Vdd).inv ≫ Vdd ◁ ω ≫ (α_ Vdd Vd V).inv ≫ ε_ Vd Vdd ▷ V ≫ (λ_ V).hom
  let p := FreeLusztigRep.pivotalIso (k := ℂ) (q := s ^ 2) (0 : ℤ →+ ZMod 2) (fun _ => rfl) V
  refine ⟨p.hom ≫ h, fun x v hv => ?_⟩
  have hp : p.hom.hom.1 v = ((s ^ (2 * x) : ℂˣ) : ℂ) •
      (show Vdd.obj.V from Module.Dual.eval ℂ V.obj.V v) := LinearMap.ext
    fun f : Module.Dual ℂ V.obj.V => by
    refine (FreeLusztigRep.pivotalIso_hom_apply (0 : ℤ →+ ZMod 2) (fun _ => rfl) V v f).trans ?_
    rw [V.obj.pivot_apply_of_mem _ hv, map_smul,
      show sl2.pivotUnit (s ^ 2) 0 x = s ^ (2 * x) by
        rw [ReductiveDatum.pivotUnit, ReductiveDatum.zpow_twoRhoCoweight
          (LusztigRep.sl2RibbonDatum ℂ s).qRoot_zpow
          (LusztigRep.sl2RibbonDatum ℂ s).form_root]
        simp only [ReductiveDatum.sl2_sum_twoRho_smul_root]
        simp [weightSign, LusztigRep.sl2RibbonDatum, mul_comm]]
    rfl
  have hh : ∀ u, h.hom.1 (Module.Dual.eval ℂ V.obj.V u) = QuantumDModule.coevContract ℂ V.obj.V
      (rMatrix (LusztigRep.sl2RibbonDatum ℂ s) V Vd) u := fun u => by
    have hω : ω.hom.1 (1 : ℂ) = TensorProduct.comm ℂ V.obj.V Vd.obj.V
        (rMatrix (LusztigRep.sl2RibbonDatum ℂ s) V Vd (coevaluation ℂ V.obj.V 1)) := by
      change c.hom.1 ((η_ V (dualObj V)).hom.1 (1 : ℂ)) = _
      rw [Model.coevaluation_one, hc]
      rfl
    change TensorProduct.lid ℂ V.obj.V ((contractLeft ℂ Vd.obj.V).rTensor V.obj.V
      ((TensorProduct.assoc ℂ Vdd.obj.V Vd.obj.V V.obj.V).symm
        (Module.Dual.eval ℂ V.obj.V u ⊗ₜ[ℂ] ω.hom.1 (1 : ℂ)))) = _
    rw [hω]
    exact Model.lid_rTensor_contractLeft _ u
  change h.hom.1 (p.hom.hom.1 v) = _
  rw [hp, map_smul, hh, coevContract_rMatrix_apply hℓ hq hv, smul_smul, ← Units.val_mul,
    ← zpow_add, show 2 * x + -4 * x = -2 * x by ring]

omit hℓ hq

/-- **For `SL₂` at a `q = s²` of finite order the double braiding at the coevaluation is
`θ⁻²`.** -/
theorem isDoubleBraidingTwist_sl2 (hs : IsOfFinOrder (s ^ 2)) :
    IsDoubleBraidingTwist (LusztigRep.sl2RibbonDatum ℂ s) := by
  intro V
  have : Module.Finite ℂ V.obj.V := V.property.1
  have hℓ := hs.orderOf_pos
  have hq := pow_orderOf_eq_one (s ^ 2)
  let D := LusztigRep.sl2RibbonDatum ℂ s
  let P : Module.End ℂ V.obj.V :=
    ∑ᶠ x : ℤ, (((D.bicharacter x sl2.twoRho)⁻¹ : ℂˣ) : ℂ) • V.obj.proj x
  have hP : ∀ a, ∀ v ∈ V.obj.weight a, P v = ((s ^ (-2 * a) : ℂˣ) : ℂ) • v :=
    fun a v hv => pivotInv_apply hv
  obtain ⟨f, hf⟩ := exists_endo_pivotInv_drinfeld hℓ hq V
  let η : V.obj.V ⊗[ℂ] (dualObj V).obj.V := coevaluation ℂ V.obj.V 1
  let T := LinearMap.tensorDualToEnd ℂ V.obj.V
  have hd : ∀ a, ∀ v ∈ V.obj.weight a,
      P (drinfeldOperator D V v) = ((s ^ (-2 * a) : ℂˣ) : ℂ) • drinfeldOperator D V v :=
    fun a v hv => hP a _ (by
      have h := Submodule.smul_mem (V.obj.weight a) (((s ^ (2 * a) : ℂˣ) : ℂ))
        ((hf a v hv) ▸ f.hom.2.2 a v hv)
      rwa [smul_smul, ← Units.val_mul, ← zpow_add, show 2 * a + -2 * a = (0 : ℤ) by ring,
        zpow_zero, Units.val_one, one_smul] at h)
  have hz : f.hom.1 = P * drinfeldOperator D V := V.obj.linearMap_ext fun a v hv => by
    rw [Module.End.mul_apply, hd a v hv, hf a v hv]
  have hcomm : P * f.hom.1 = f.hom.1 * P := V.obj.linearMap_ext fun a v hv => by
    rw [Module.End.mul_apply, Module.End.mul_apply, hP a v hv, map_smul,
      hP a _ (f.hom.2.2 a v hv)]
  have hT : ∀ (g : Module.End ℂ V.obj.V) t, T (g.rTensor (dualObj V).obj.V t) = g * T t :=
    fun g t => by
    have h := LinearMap.tensorDualToEnd_map g LinearMap.id t
    rw [LinearMap.comp_id] at h
    exact h
  have h1 : rMatrix D V (dualObj V) η = (f.hom.1 * P).rTensor (dualObj V).obj.V η := by
    refine LinearMap.tensorDualToEnd_injective ((LinearMap.ext fun w => ?_).trans
      (hT _ _).symm)
    refine LinearMap.congr_fun (V.obj.linearMap_ext fun a v hv => ?_) w
    rw [show T η = 1 from LinearMap.tensorDualToEnd_coevaluation, mul_one]
    refine (coevContract_rMatrix_apply hℓ hq hv).trans ?_
    rw [Module.End.mul_apply, hP a v hv, map_smul, hf a v hv, smul_smul, ← Units.val_mul,
      ← zpow_add, show -2 * a + -2 * a = -4 * a by ring]
  have h2 : rMatrixOp D V (dualObj V) (P.rTensor (dualObj V).obj.V η) =
      f.hom.1.rTensor (dualObj V).obj.V η := by
    refine LinearMap.tensorDualToEnd_injective ((LinearMap.ext fun w => ?_).trans
      (hT _ _).symm)
    refine LinearMap.congr_fun (V.obj.linearMap_ext fun a v hv => ?_) w
    rw [show T η = 1 from LinearMap.tensorDualToEnd_coevaluation, mul_one, hf a v hv]
    exact coevContract_rMatrixOp_apply hℓ hq P hP hv
  have hn : ∀ t, rMatrixOp D V (dualObj V) (f.hom.1.rTensor (dualObj V).obj.V t) =
      f.hom.1.rTensor (dualObj V).obj.V (rMatrixOp D V (dualObj V) t) :=
    fun t => (LinearMap.congr_fun (rMatrixOp_natural (D := D) f (𝟙 (dualObj V))) t).symm
  rw [h1, LinearMap.rTensor_mul, Module.End.mul_apply, hn, h2, ← Module.End.mul_apply,
    ← LinearMap.rTensor_mul, hz]
  rfl

/-- **The quantised character variety of `SL₂` is not zero** at every `q = s²` of finite
order. -/
theorem nontrivial_quantumCharacterVariety_sl2 (hs : IsOfFinOrder (s ^ 2)) (g : ℕ) :
    Nontrivial (quantumCharacterVariety (LusztigRep.sl2RibbonDatum ℂ s) g) :=
  nontrivial_quantumCharacterVariety (isDoubleBraidingTwist_sl2 hs)

end ShortProofs.CharacterVariety.Vacuum

end
