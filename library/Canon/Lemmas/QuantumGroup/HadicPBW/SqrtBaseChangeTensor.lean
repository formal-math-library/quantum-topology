/-
The Hopf structure and the universal R-matrix of the h-adic quantum group under the substitution
of the square of the variable.
-/
import Canon.Lemmas.Hadic.SemilinearCoproduct
import Canon.Lemmas.QuantumGroup.HadicPBW.CartanDiagonal
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm

/-!
# The R-matrix `D Θ⁻¹` under the substitution of the square of the variable

Let `σ : k₀⟦X⟧ → k⟦X⟧` apply a homomorphism `f : k₀ → k` to the coefficients and substitute `X ^ 2`
for `X`, and let `Θ` be a `σ`-semilinear ring homomorphism from `U_h(𝔤)` over `k₀` at the parameter
`t₀` to `U_h(𝔤)` over `k` at the parameter `t = X σ(t₀)` that preserves the generators.  It
preserves the elements `K_γ`, the coproduct and the antipode, and its completed tensor square
carries the R-matrix `D Θ⁻¹` along any word to the R-matrix along the same word.

## Main statements

* `QuantumGroup.UhB.map_rootK_of_sqrtSemilinear`,
  `QuantumGroup.UhB.map_comul_of_sqrtSemilinear`,
  `QuantumGroup.UhB.map_antipode_of_sqrtSemilinear`: the elements `K_γ`, the coproduct and the
  antipode.
* `QuantumGroup.UhB.map_rMatrixOp_of_sqrtSemilinear`: the R-matrix.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

/-- The quasi-R-matrix `Θ` along a word is invertible. -/
theorem isUnit_quasiRMatrixOp {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : k⟦X⟧) (w : List I) : IsUnit (quasiRMatrixOp k C t w) := by
  obtain ⟨u, hu⟩ := ((rMatrix.isUnit_quasi k C (-t) w).map
    (Hadic.completedTensorMap k (negHomSymm k C t) (negHomSymm k C t))).map
    (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
  have h := completedTensorComm_map_quasi_mul_quasiRMatrixOp k C t w
  rw [← hu] at h
  exact ⟨u⁻¹, (Units.eq_inv_of_mul_eq_one_left h).symm⟩

variable {I : Type*} {k₀ k : Type*} [CommRing k₀] [CommRing k] [Algebra ℚ k₀] [Algebra ℚ k]
  (f : k₀ →+* k) (C : CartanDatum I) (t₀ : k₀⟦X⟧) {t : k⟦X⟧}
  (ht : X * sqrtHom f t₀ = t) (Θ : UhB k₀ C t₀ →+* UhB k C t)
  (hΘ : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), Θ (r • u) = sqrtHom f r • Θ u)
  (hE : ∀ i, Θ (E k₀ C t₀ i) = E k C t i) (hF : ∀ i, Θ (F k₀ C t₀ i) = F k C t i)
  (hH : ∀ i, Θ (H k₀ C t₀ i) = H k C t i)

section Cartan

include hΘ

/-- The values of the exponential series in `± X T s₀` at an element are preserved. -/
private theorem map_cartanEval_exp (b : ℤˣ) (s₀ : k₀⟦X⟧) (u : UhB k₀ C t₀) :
    Θ (cartanEval k₀ u ((exp (Polynomial k₀)).subst ((b : ℤ) • cartanArg k₀ s₀))) =
      cartanEval k (Θ u) ((exp (Polynomial k)).subst
        ((b : ℤ) • cartanArg k (X * sqrtHom f s₀))) := by
  rw [map_cartanEval_of_sqrtSemilinear f Θ hΘ, sqrtHom_subst _ _
    (by rw [map_zsmul, constantCoeff_cartanArg, smul_zero]), map_exp, map_zsmul, sqrtHom_cartanArg]

include ht hH

/-- A semilinear ring homomorphism that preserves the `H_i` preserves the `K_i`. -/
theorem map_K_of_sqrtSemilinear (i : I) :
    Θ (K k₀ C t₀ i : UhB k₀ C t₀) = (K k C t i : UhB k C t) := by
  have h := map_cartanEval_exp f C t₀ Θ hΘ 1 (C.d i • t₀) (H k₀ C t₀ i)
  rw [Units.val_one, one_zsmul, one_zsmul, X_mul_sqrtHom_nsmul, ht, hH] at h
  rw [K_eq_cartanEval, K_eq_cartanEval, h]

/-- A semilinear ring homomorphism that preserves the `H_i` preserves the `K_i⁻¹`. -/
theorem map_K_inv_of_sqrtSemilinear (i : I) :
    Θ (((K k₀ C t₀ i)⁻¹ : (UhB k₀ C t₀)ˣ) : UhB k₀ C t₀) =
      (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  have h := map_cartanEval_exp f C t₀ Θ hΘ (-1) (C.d i • t₀) (H k₀ C t₀ i)
  rw [Units.val_neg, Units.val_one, neg_one_zsmul, neg_one_zsmul, X_mul_sqrtHom_nsmul, ht, hH] at h
  rw [K_inv_eq_cartanEval, K_inv_eq_cartanEval, h]

/-- A semilinear ring homomorphism that preserves the `H_i` preserves the elements `K_γ` of the
root lattice. -/
theorem map_rootK_of_sqrtSemilinear (γ : I →₀ ℤ) :
    Θ (rootK k₀ C t₀ γ : UhB k₀ C t₀) = (rootK k C t γ : UhB k C t) := by
  have h := map_cartanEval_exp f C t₀ Θ hΘ 1 t₀ (rootH k₀ C t₀ γ)
  have hγ : Θ (rootH k₀ C t₀ γ) = rootH k C t γ := by
    rw [rootH_eq_sum_zsmul_H, rootH_eq_sum_zsmul_H, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hH]
  rw [Units.val_one, one_zsmul, one_zsmul, ht, hγ] at h
  rw [rootK_eq_cartanEval, rootK_eq_cartanEval, h]

end Cartan

include ht hΘ hE hF hH in
/-- A semilinear ring homomorphism that preserves the generators commutes with the antipodes. -/
theorem map_antipode_of_sqrtSemilinear (u : UhB k₀ C t₀) :
    Θ (antipode k₀ C t₀ u) = antipode k C t (Θ u) := by
  have hK := map_K_of_sqrtSemilinear f C t₀ ht Θ hΘ hH
  have hKinv := map_K_inv_of_sqrtSemilinear f C t₀ ht Θ hΘ hH
  have key : Θ.op.comp (antipodeHom k₀ C t₀).toRingHom = (antipodeHom k C t).toRingHom.comp Θ := by
    refine ringHom_ext_of_sqrtSemilinear f C t₀ (fun r u => ?_) (fun r u => ?_) (fun i => ?_)
      (fun i => ?_) fun i => ?_
    · change Θ.op (antipodeHom k₀ C t₀ (r • u)) = sqrtHom f r • Θ.op (antipodeHom k₀ C t₀ u)
      rw [map_smul]
      exact congrArg MulOpposite.op (hΘ r _)
    · change antipodeHom k C t (Θ (r • u)) = sqrtHom f r • antipodeHom k C t (Θ u)
      rw [hΘ, map_smul]
    · change Θ.op (antipodeHom k₀ C t₀ (E k₀ C t₀ i)) = antipodeHom k C t (Θ (E k₀ C t₀ i))
      rw [hE, antipodeHom, antipodeHom, lift_E, lift_E]
      refine congrArg MulOpposite.op ?_
      change Θ (-_) = _
      rw [map_neg, map_mul, hKinv, hE]
    · change Θ.op (antipodeHom k₀ C t₀ (F k₀ C t₀ i)) = antipodeHom k C t (Θ (F k₀ C t₀ i))
      rw [hF, antipodeHom, antipodeHom, lift_F, lift_F]
      refine congrArg MulOpposite.op ?_
      change Θ (-_) = _
      rw [map_neg, map_mul, hK, hF]
    · change Θ.op (antipodeHom k₀ C t₀ (H k₀ C t₀ i)) = antipodeHom k C t (Θ (H k₀ C t₀ i))
      rw [hH, antipodeHom, antipodeHom, lift_H, lift_H]
      refine congrArg MulOpposite.op ?_
      change Θ (-_) = _
      rw [map_neg, hH]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun key u)

variable (Θ₂ : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀) →+*
    Hadic.completedTensor k (UhB k C t) (UhB k C t))
  (h₂ : ∀ (r : k₀⟦X⟧) (x : Hadic.completedTensor k₀ (UhB k₀ C t₀) (UhB k₀ C t₀)),
    Θ₂ (r • x) = sqrtHom f r • Θ₂ x)
  (hT : ∀ u v : UhB k₀ C t₀, Θ₂ (Hadic.tmul k₀ u v) = Hadic.tmul k (Θ u) (Θ v))

include ht hΘ hE hF hH h₂ hT in
/-- The completed tensor square of a semilinear ring homomorphism that preserves the generators
intertwines the coproducts. -/
theorem map_comul_of_sqrtSemilinear (u : UhB k₀ C t₀) :
    Θ₂ (comul k₀ C t₀ u) = comul k C t (Θ u) := by
  have hK := map_K_of_sqrtSemilinear f C t₀ ht Θ hΘ hH
  have hKinv := map_K_inv_of_sqrtSemilinear f C t₀ ht Θ hΘ hH
  have s1 : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), (Θ₂.comp (comul k₀ C t₀).toRingHom) (r • u) =
      sqrtHom f r • (Θ₂.comp (comul k₀ C t₀).toRingHom) u := fun r u => by
    change Θ₂ (comul k₀ C t₀ (r • u)) = sqrtHom f r • Θ₂ (comul k₀ C t₀ u)
    rw [map_smul, h₂]
  have s2 : ∀ (r : k₀⟦X⟧) (u : UhB k₀ C t₀), ((comul k C t).toRingHom.comp Θ) (r • u) =
      sqrtHom f r • ((comul k C t).toRingHom.comp Θ) u := fun r u => by
    change comul k C t (Θ (r • u)) = sqrtHom f r • comul k C t (Θ u)
    rw [hΘ, map_smul]
  have e1 : ∀ i, Θ₂ (comul k₀ C t₀ (E k₀ C t₀ i)) = comul k C t (Θ (E k₀ C t₀ i)) := fun i => by
    rw [hE, comul, comul, lift_E, lift_E, comulE, comulE, Θ₂.map_add, hT, hT, hE, map_one, hK]
  have e2 : ∀ i, Θ₂ (comul k₀ C t₀ (F k₀ C t₀ i)) = comul k C t (Θ (F k₀ C t₀ i)) := fun i => by
    rw [hF, comul, comul, lift_F, lift_F, comulF, comulF, Θ₂.map_add, hT, hT, hF, map_one, hKinv]
  have e3 : ∀ i, Θ₂ (comul k₀ C t₀ (H k₀ C t₀ i)) = comul k C t (Θ (H k₀ C t₀ i)) := fun i => by
    rw [hH, comul, comul, lift_H, lift_H, comulH, comulH, Θ₂.map_add, hT, hT, hH, map_one]
  have key : Θ₂.comp (comul k₀ C t₀).toRingHom = (comul k C t).toRingHom.comp Θ :=
    ringHom_ext_of_sqrtSemilinear f C t₀ s1 s2 e1 e2 e3
  exact DFunLike.congr_fun key u

variable [Fintype I] [DecidableEq I]

include hH h₂ hT in
/-- The completed tensor square of a semilinear ring homomorphism that preserves the generators
carries the Cartan part `exp (s₀ h ∑ d_i c_ij d_j • H_i ⊗̂ H_j)` to the Cartan part at
`s = X σ(s₀)`. -/
theorem map_rMatrix_cartan_of_sqrtSemilinear (s₀ : k₀⟦X⟧) :
    Θ₂ (rMatrix.cartan k₀ C t₀ s₀) = rMatrix.cartan k C t (X * sqrtHom f s₀) := by
  rw [rMatrix.cartan, rMatrix.cartan, Hadic.map_exp_of_semilinear (sqrtHom f)
    (by rw [sqrtHom_X, sq]) Θ₂ h₂ ⟨s₀ • _, by rw [mul_smul]⟩]
  congr 1
  rw [h₂, map_mul, sqrtHom_X, map_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h₂, sqrtHom_C, hT, hH, hH, RingHom.map_rat_algebraMap]

omit [Fintype I] in
include ht hΘ hE hF hH h₂ hT in
/-- The completed tensor square of a semilinear ring homomorphism that preserves the generators
carries the quasi-R-matrix `Θ` along a word to the one along the same word. -/
theorem map_quasiRMatrixOp_of_sqrtSemilinear (w : List I) :
    Θ₂ (quasiRMatrixOp k₀ C t₀ w) = quasiRMatrixOp k C t w := by
  have hK := map_K_of_sqrtSemilinear f C t₀ ht Θ hΘ hH
  have hKinv := map_K_inv_of_sqrtSemilinear f C t₀ ht Θ hΘ hH
  have hq : Units.map (sqrtHom f : k₀⟦X⟧ →* k⟦X⟧) (q k₀ t₀) = q k t := by
    rw [units_map_sqrtHom_q, ht]
  have hcoe : ∀ v : k₀⟦X⟧ˣ, sqrtHom f (v : k₀⟦X⟧) =
      ((Units.map (sqrtHom f : k₀⟦X⟧ →* k⟦X⟧) v : k⟦X⟧ˣ) : k⟦X⟧) := fun v => rfl
  rw [quasiRMatrixOp_eq_prod, quasiRMatrixOp_eq_prod, map_list_prod, List.map_reverse,
    List.map_ofFn]
  congr 3
  funext r
  have hp : ∀ m : ℕ, IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((((q k₀ t₀ ^ C.d (w.get r)) ^ (-2 : ℤ))⁻¹ : k₀⟦X⟧ˣ) : k₀⟦X⟧) ^ l) := by
    refine Hadic.isUnit_prod_sum_range_pow ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg]
    exact constantCoeff_q_zpow k₀ t₀ _
  obtain ⟨c, hc⟩ := exists_q_pow_sub_inv_eq k₀ t₀ (C.d (w.get r))
  unfold posRootVector negRootVector
  rw [Function.comp_apply, Hadic.map_qExp_of_semilinear (sqrtHom f) (by rw [sqrtHom_X, sq]) Θ₂ h₂
      _ hp ⟨-(c • _), by rw [hc, mul_smul, smul_neg]⟩,
    Θ₂.map_neg, h₂, hT, map_sub, hcoe, hcoe, hcoe, map_inv, map_zpow, map_inv, map_pow, hq,
    map_rootVectorE_of_semilinear (sqrtHom f) Θ hΘ (q k₀ t₀) C
      (fun i n => isUnit_qFactorial_q_pow k₀ t₀ (C.d i) n),
    map_rootVectorF_of_semilinear (sqrtHom f) Θ hΘ (q k₀ t₀) C
      (fun i n => isUnit_qFactorial_q_pow k₀ t₀ (C.d i) n), hq]
  simp only [hE, hF, hK, hKinv]

include ht hΘ hE hF hH h₂ hT in
/-- **The R-matrix under the substitution of the square of the variable.**  The completed tensor
square of a semilinear ring homomorphism that preserves the generators carries the R-matrix
`D Θ⁻¹` along a word to the R-matrix along the same word. -/
theorem map_rMatrixOp_of_sqrtSemilinear (hC : C.IsFiniteType) (w : List I) :
    Θ₂ (rMatrixOp k₀ C t₀ hC w) = rMatrixOp k C t hC w := by
  have hD := map_rMatrix_cartan_of_sqrtSemilinear f C t₀ Θ hH Θ₂ h₂ hT t₀
  rw [ht] at hD
  have hQ := map_quasiRMatrixOp_of_sqrtSemilinear f C t₀ ht Θ hΘ hE hF hH Θ₂ h₂ hT w
  obtain ⟨u, hu⟩ := isUnit_quasiRMatrixOp k₀ C t₀ w
  have hinv : Θ₂ (Ring.inverse (quasiRMatrixOp k₀ C t₀ w)) =
      Ring.inverse (quasiRMatrixOp k C t w) := by
    rw [← hQ, ← hu, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map Θ₂.toMonoidHom u)).symm
  rw [rMatrixOp, rMatrixOp, Θ₂.map_mul, hinv]
  exact congrArg (· * Ring.inverse (quasiRMatrixOp k C t w)) hD

end UhB

end QuantumGroup
