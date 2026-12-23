/-
The commutative R-matrix on two evaluation modules of the Yangian of sl(2), for any parameter.
-/
import Canon.Lemmas.Analysis.RationalSeriesScale
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrix
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeffAdd
import Canon.Lemmas.QuantumGroup.Yangian.EvalPairSlTwo
import Canon.QuantumGroup.Yangian.CommutativeRMatrix

/-!
# Two evaluation modules of the Yangian of `𝔰𝔩₂` at `0`, for any `ħ`

The relations are homogeneous: on a module on which `ξ(u) = 1 + ħ h / u`, as on an evaluation
module at `0`, the coefficient `A(s)` of the difference equation is the one at `1` at `s / ħ`.  So
the determinant of `R^{0,-}(s)` is the product over the four lines of the quotients of Gamma
values at `s / ħ`.

## Main results

* `YangianEvalPair.stepOperator_scale`
* `YangianEvalPair.eventually_eq_isCommutativeRMatrix`
* `YangianEvalPair.eventually_det_isCommutativeRMatrix`
-/

noncomputable section

open Filter Topology TensorProduct

namespace YangianEvalPair

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

variable {h : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Module (Yangian CartanDatum.slTwo h) M] [IsScalarTower ℂ (Yangian CartanDatum.slTwo h) M]
  (e : Eval 1 0 ≃ₗ[ℂ] M)

/-- A product of two transported diagonal operators. -/
theorem map_conj_evalDiag (f g : Fin 2 → ℂ) :
    TensorProduct.map (e.conjAlgEquiv ℂ (evalDiag 1 0 f)) (e.conjAlgEquiv ℂ (evalDiag 1 0 g)) =
      (TensorProduct.congr e e).conjAlgEquiv ℂ (pairDiag fun j => f j.1 * g j.2) := by
  rw [← map_evalDiag]
  exact TensorProduct.ext' fun v w => by simp [LinearEquiv.conjAlgEquiv_apply]

variable (hξ : ∀ r : ℕ, xiOp CartanDatum.slTwo h M 0 r =
  (0 : ℂ) ^ r • e.conjAlgEquiv ℂ (evalDiag 1 0 weightSign))
include hξ

/-- The logarithm of `ξ(u)` at `h`. -/
theorem xiLogOp_scale (p : ℕ) :
    xiLogOp CartanDatum.slTwo h M 0 p =
      h ^ (p + 1) • e.conjAlgEquiv ℂ (evalDiag 1 0 fun i => -GTL.geomSeq (-weightSign i) p) := by
  have hS : (PowerSeries.mk fun n => if n = 0 then 0
      else h • xiOp CartanDatum.slTwo h M 0 (n - 1)) =
      PowerSeries.C (h • e.conjAlgEquiv ℂ (evalDiag 1 0 weightSign)) * PowerSeries.X := by
    ext1 n
    rcases n with _ | n
    · simp
    · rcases n with _ | n <;> simp [hξ, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]
  rw [xiLogOp, hS, Finset.sum_eq_single p (fun k hk hkp => ?_) (by simp)]
  · rw [(PowerSeries.commute_X _).mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_self, mul_one, smul_pow, ← map_pow, smul_comm, ← map_smul, ← map_pow]
    congr 2
    change _ • evalEnd 1 0 (Matrix.diagonal _) = evalEnd 1 0 (Matrix.diagonal _)
    rw [← map_smul, ← Matrix.diagonal_smul]
    congr 2
    funext i
    simp [GTL.geomSeq, neg_pow (weightSign i)]
    ring
  · rw [(PowerSeries.commute_X _).mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero, smul_zero]

/-- The coefficient of `s^(-m)` in `log A(s)` is homogeneous of degree `m`. -/
theorem logStepCoeff_scale (m : ℕ) :
    logStepCoeff CartanDatum.slTwo h M M 2 (fun _ _ => 1) m =
      h ^ m • (TensorProduct.congr e e).conjAlgEquiv ℂ (pairDiag fun j => pairLog j m) := by
  have hs : ((1 : LaurentPolynomial ℤ)).coeff.support = {0} := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.support_single _ one_ne_zero]
  have h1 : ((1 : LaurentPolynomial ℤ)).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [logStepCoeff, Fin.sum_univ_one, Fin.sum_univ_one, hs, Finset.sum_singleton, h1,
    show (fun j => pairLog j m) = ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range (m - 1 - p),
      GTL.pairScalar 1 m p q • fun j : Fin 2 × Fin 2 =>
        -GTL.geomSeq (-weightSign j.1) p * -GTL.geomSeq (-weightSign j.2) q by
      funext j; simp [pairLog, GTL.pairCoeff, Finset.sum_apply]]
  simp only [map_sum, Finset.smul_sum, map_smul, xiLogOp_scale e hξ, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, map_conj_evalDiag, smul_smul]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => congrArg (· • _) ?_
  rw [Finset.mem_range] at hp hq
  conv_rhs => rw [show m = (m - (p + q + 2)) + ((p + 1) + (q + 1)) by omega, pow_add, pow_add,
    show m - (p + q + 2) + (p + 1 + (q + 1)) = m by omega]
  simp only [GTL.pairScalar, show (((2 : ℕ) : ℂ) + ((0 : ℤ) : ℂ)) * h / 2 = h by push_cast; ring,
    neg_pow h]
  push_cast
  ring

/-- The coefficient `A` at `h` is the one at `1`, in the variable divided by `h`. -/
theorem stepOperator_scale (hh : h ≠ 0) {w : ℂ} (hw : ∀ m : ℤ, w ≠ m) :
    stepOperator CartanDatum.slTwo h M M 2 (fun _ _ => 1) (h * w) =
      (TensorProduct.congr e e).conjAlgEquiv ℂ (pairDiag fun j => ratio j w) := by
  rw [← one_add_value hw, stepOperator, map_add, map_one]
  congr 1
  rw [← AlgEquiv.toLinearMap_apply, ← GTL.value_map_of_injective _
    (((TensorProduct.congr e e).conjAlgEquiv ℂ).injective)]
  refine Eq.trans ?_ (RationalSeries.value_scale hh _ w)
  congr 1
  funext n
  rw [show logStepCoeff CartanDatum.slTwo h M M 2 (fun _ _ => 1) =
    fun m => h ^ m • (TensorProduct.congr e e).conjAlgEquiv ℂ (pairDiag fun j => pairLog j m) from
    funext (logStepCoeff_scale e hξ), QuantumAffine.expCoeff_pow_smul]
  congr 1
  refine (QuantumAffine.map_expCoeff ((TensorProduct.congr e e).conjAlgEquiv ℂ).toAlgHom _
    _).symm.trans (congrArg _ ((QuantumAffine.map_expCoeff pairDiag _ _).symm.trans
      (congrArg _ (funext fun j => ?_))))
  exact QuantumAffine.map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 2 × Fin 2 => ℂ) j) _ _

/-- The finite products of `R^{0,-}` at `h`. -/
theorem solutionProduct_scale (hh : h ≠ 0) {u : ℂ} (hu : ∀ m : ℤ, u ≠ m) (N : ℕ) :
    solutionProduct CartanDatum.slTwo h M M 2 (fun _ _ => 1) false (h * u) N =
      (TensorProduct.congr e e).conjAlgEquiv ℂ
        (pairDiag fun j => ∏ n ∈ Finset.range N, factor false j u n) := by
  simp only [solutionProduct, Bool.false_eq_true, if_false]
  induction N with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.prod_nil, Finset.range_zero, Finset.prod_empty]
    exact ((congrArg _ (map_one pairDiag)).trans (map_one _)).symm
  | succ N ih =>
    have hw : ∀ m : ℤ, u - ((N : ℂ) + 1) * (((2 : ℕ) : ℂ) * 1) ≠ m := fun m e =>
      hu (m + 2 * (N + 1)) (by push_cast at e ⊢; linear_combination e)
    rw [show (fun j => ∏ n ∈ Finset.range (N + 1), factor false j u n) =
      (fun j => ∏ n ∈ Finset.range N, factor false j u n) * fun j => factor false j u N from
      funext fun j => Finset.prod_range_succ _ _, map_mul, map_mul, ← ih, List.range_succ,
      List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      show h * u - ((N : ℂ) + 1) * (((2 : ℕ) : ℂ) * h) =
        h * (u - ((N : ℂ) + 1) * (((2 : ℕ) : ℂ) * 1)) by ring, stepOperator_scale e hξ hh hw]
    simp [factor]

/-- **`R^{0,-}` at `h` is diagonal**, with quotients of Gamma values at `s / h`. -/
theorem eventually_eq_isCommutativeRMatrix (hh : h ≠ 0)
    {R : ℂ → Module.End ℂ (M ⊗[ℂ] M)}
    (hR : IsCommutativeRMatrix CartanDatum.slTwo h 2 (fun _ _ => 1) false R) :
    ∀ᶠ s in codiscrete ℂ, R s = (TensorProduct.congr e e).conjAlgEquiv ℂ
      (pairDiag fun j => gammaRatio false j (s / h)) := by
  have hdiv : ∀ᶠ s in codiscrete ℂ, ∀ m : ℤ, s / h ≠ m :=
    (GTL.tendsto_codiscrete_of_hasDerivAt (fun s => (hasDerivAt_id s).div_const h)
      fun _ => div_ne_zero one_ne_zero hh).eventually eventually_ne_intCast
  filter_upwards [hR.tendsto_product, hdiv] with s hs hu
  refine LinearMap.ext fun t => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1
    fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  let L : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
    (φ ∘ₗ LinearMap.applyₗ t) ∘ₗ ((TensorProduct.congr e e).conjAlgEquiv ℂ).toLinearMap ∘ₗ
      pairDiag.toLinearMap
  have key : Tendsto (fun N => φ (solutionProduct CartanDatum.slTwo h M M 2
      (fun _ _ => 1) false s N t)) atTop (𝓝 (L fun j => gammaRatio false j (s / h))) := by
    refine ((L.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.2 fun j => tendsto_prod_factor false j hu)).congr fun N => ?_
    have hN := solutionProduct_scale e hξ hh hu N
    rw [mul_div_cancel₀ s hh] at hN
    rw [Function.comp_apply, hN]
    simp only [L, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.toLinearMap_apply]
  have := tendsto_nhds_unique (hs φ t) key
  simpa only [L, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.toLinearMap_apply] using this

/-- **The determinant of `R^{0,-}` at `h`.** -/
theorem eventually_det_isCommutativeRMatrix (hh : h ≠ 0)
    {R : ℂ → Module.End ℂ (M ⊗[ℂ] M)}
    (hR : IsCommutativeRMatrix CartanDatum.slTwo h 2 (fun _ _ => 1) false R) :
    ∀ᶠ s in codiscrete ℂ, LinearMap.det (R s) = ∏ j, gammaRatio false j (s / h) := by
  filter_upwards [eventually_eq_isCommutativeRMatrix e hξ hh hR] with s he
  rw [he, LinearEquiv.conjAlgEquiv_apply, LinearMap.det_conj]
  simp only [pairDiag, AlgHom.comp_apply]
  exact (LinearMap.det_toLin pairBasis _).trans Matrix.det_diagonal

end YangianEvalPair

end
