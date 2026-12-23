import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopStep
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.LogDerivative
import Canon.Lemmas.StatementNotions.MeromorphicTensor.CartanNumerator

/-!
# The logarithms of the Cartan currents

On a finite-dimensional module of the quantum loop algebra the rational function `Ψ_i` has the
expansions `φ^±_{i,0} exp (±(q_i - q_i⁻¹) ∑ h_{i,±m} z ^ (∓m))` at `∞` and at `0`.

## Main definitions

* `QuantumGroup.QuantumAffine.ContourStep.logModeOp`: the coefficients of the exponents.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.exists_hasSum_logDeriv`: the expansion of the logarithmic
  derivative at `∞`.
* `QuantumGroup.QuantumAffine.ContourStep.exists_hasSum_exp_eq`: the expansion at `0`.
-/

noncomputable section

open Filter Topology Finset Polynomial LinearRecurrence StatementNotions.MeromorphicTensor
open scoped Matrix.Norms.Operator

namespace QuantumGroup.QuantumAffine.ContourStep

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The coefficient `±(q_i - q_i⁻¹) h_{i,±m}` of the logarithm of `Ψ_i`, on a module. -/
def logModeOp (s : ℤˣ) (i : I) (m : ℕ) : Module.End ℂ V :=
  if hm : m = 0 then 0 else (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
    Algebra.lsmul ℂ ℂ V (h C q i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)

/-- The modes of `Ψ_i` are the coefficients of the exponential. -/
theorem phiOp_eq_mul_expCoeff (s : ℤˣ) (i : I) (n : ℕ) :
    phiOp C q V s i n = phiOp C q V s i 0 * expCoeff (logModeOp C q V s i) n := by
  have hss : (s : ℤ) * ((s : ℤ) * n) = n := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  rw [phiOp, phiOp, Nat.cast_zero, mul_zero, phi_zero, phi, freePhi, if_pos (by omega), map_mul,
    map_mul, hss, Int.toNat_natCast, map_expCoeff, map_expCoeff]
  refine congrArg (_ * expCoeff · n) (funext fun m => ?_)
  rw [logModeOp]
  split_ifs <;> simp [h]

variable (C q V) in
/-- The constant terms at `∞` and at `0` are inverse. -/
theorem phiOp_zero_mul (s : ℤˣ) (i : I) : phiOp C q V s i 0 * phiOp C q V (-s) i 0 = 1 := by
  rw [phiOp, phiOp, Nat.cast_zero, mul_zero, mul_zero, phi_zero, phi_zero, ← map_mul, k_mul_k_neg,
    map_one]

/-- On the modules with `c^{1/2} = 1` the coefficients commute. -/
theorem commute_logModeOp (hc : ∀ v : V, cHalf C q 1 • v = v) (s t : ℤˣ) (i j : I) (m n : ℕ) :
    Commute (logModeOp C q V s i m) (logModeOp C q V t j n) := by
  unfold logModeOp
  split_ifs
  · exact Commute.zero_left _
  · exact Commute.zero_left _
  · exact Commute.zero_right _
  · exact Commute.smul_left (Commute.smul_right (LinearMap.ext fun v => h_smul_comm hc _ _ _ _ v) _)
      _

variable {m : Type*} [Fintype m] [DecidableEq m] (b : Module.Basis m ℂ V)
  (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I} (hv : (qPow C q i : ℂ) ^ 4 ≠ 1)
include hc hv

/-- The series of the logarithm converges near `0`, and its exponential is the series of the
exponential. -/
theorem exists_hasSum_logModeOp (s : ℤˣ) : ∃ G : ℂ → Matrix m m ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧
    (∀ x y, Commute (G x) (G y)) ∧ ∀ᶠ x in 𝓝 0,
      HasSum (fun r => x ^ (r + 1) • LinearMap.toMatrix b b (logModeOp C q V s i (r + 1))) (G x) ∧
      HasSum (fun n => x ^ n • LinearMap.toMatrix b b (expCoeff (logModeOp C q V s i) n))
        (NormedSpace.exp (G x)) := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  set τ := LinearMap.toMatrixAlgEquiv b
  have hτ : ∀ n, τ (expCoeff (logModeOp C q V s i) n) =
      expCoeff (fun r => τ (logModeOp C q V s i r)) n := map_expCoeff τ.toAlgHom _
  obtain ⟨G, h1, h2, h3, h4⟩ := exists_hasSum_exp
    (a := fun r => τ (logModeOp C q V s i r))
    (fun r t => (commute_logModeOp hc s s i i r t).map τ) (by
      obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_expCoeff_h hc hv s
      refine ⟨g, hg, ?_⟩
      simp only [← hτ]
      exact (GTL.isGeneratingPoly_map_iff (L := τ.toLinearMap) τ.injective g _).2 hgen)
  simp only [← hτ] at h4
  exact ⟨G, h1, h2, h3, h4⟩

/-- **The logarithmic derivative of `Ψ_i` far out.** -/
theorem exists_hasSum_logDeriv : ∃ (R : ℝ) (G : ℂ → Matrix m m ℂ), ∀ z, R < ‖z‖ →
    HasDerivAt G (matrixLogDeriv (fun z => LinearMap.toMatrix b b (psiField C q V i z)) z) z ∧
      HasSum (fun r => (z ^ (r + 1))⁻¹ • LinearMap.toMatrix b b (logModeOp C q V 1 i (r + 1)))
        (G z) := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  set τ := LinearMap.toMatrixAlgEquiv b
  obtain ⟨G, hG, -, hGc, hsum⟩ := exists_hasSum_logModeOp b hc hv 1
  obtain ⟨P, K, hP, -⟩ := GTL.exists_isAdapted (c := fun n => τ (phiOp C q V 1 i (n + 1))) (by
    obtain ⟨g, hg, hgen, -⟩ := exists_isGeneratingPoly_phiOp hc hv
    exact ⟨g, fun h => hg (by simp [h]),
      (GTL.isGeneratingPoly_map_iff (L := τ.toLinearMap) τ.injective g _).2 hgen⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hsum.and hG.eventually_analyticAt)
  have hfar : ∀ z : ℂ, max ε⁻¹ (∑ p ∈ P, ‖p‖) < ‖z‖ → dist z⁻¹ 0 < ε ∧ ∀ p ∈ P, ‖p‖ < ‖z‖ :=
    fun z hz => ⟨by
      rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hε ((le_max_left _ _).trans_lt hz), fun p hp =>
        (single_le_sum (f := fun p => ‖p‖) (fun p _ => norm_nonneg p) hp).trans_lt
          ((le_max_right _ _).trans_lt hz)⟩
  have hK : IsUnit (τ (phiOp C q V 1 i 0)) := by
    have h := phiOp_zero_mul C q V (-1) i
    rw [neg_neg] at h
    exact (⟨_, _, phiOp_zero_mul C q V 1 i, h⟩ : (Module.End ℂ V)ˣ).isUnit.map τ
  have hpsi : ∀ z : ℂ, max ε⁻¹ (∑ p ∈ P, ‖p‖) < ‖z‖ →
      τ (psiField C q V i z) = τ (phiOp C q V 1 i 0) * NormedSpace.exp (G z⁻¹) := fun z hz => by
    have h1 := GTL.hasSum_value hP (hfar z hz).2
    have h2 := (hasSum_nat_add_iff' 1).2
      (((hball (hfar z hz).1).1.2).mul_left (τ (phiOp C q V 1 i 0)))
    rw [sum_range_one, pow_zero, one_smul, expCoeff_zero] at h2
    have h3 := h1.unique (h2.congr_fun fun n => ?_)
    · have h4 := (GTL.value_map (L := τ.toLinearMap) τ.injective _ z).symm.trans h3
      rw [AlgEquiv.toLinearMap_apply] at h4
      rw [psiField, map_add, h4, show LinearMap.toMatrix b b 1 = 1 from map_one τ, mul_one,
        add_sub_cancel]
    · rw [phiOp_eq_mul_expCoeff, map_mul, mul_smul_comm, inv_pow]
      rfl
  refine ⟨max ε⁻¹ (∑ p ∈ P, ‖p‖), fun z => G z⁻¹, fun z hz => ⟨?_, ?_⟩⟩
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) ((le_max_left _ _).trans_lt hz))
    have hd : DifferentiableAt ℂ (fun z => G z⁻¹) z :=
      (hball (hfar z hz).1).2.differentiableAt.comp z (differentiableAt_inv hz0)
    have hM : (fun z => LinearMap.toMatrix b b (psiField C q V i z)) =ᶠ[𝓝 z]
        fun z => τ (phiOp C q V 1 i 0) * NormedSpace.exp (G z⁻¹) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      exact hpsi w hw
    rw [matrixLogDeriv_eq hK hd.hasDerivAt (fun x y => hGc _ _) hM]
    exact hd.hasDerivAt
  · simpa [inv_pow] using (hball (hfar z hz).1).1.1

omit hv in
/-- **The expansion of `Ψ_i` at `0`.** -/
theorem exists_hasSum_exp_eq [Fintype I] (hv : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1) (i : I) :
    ∃ G : ℂ → Matrix m m ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ w in 𝓝 0,
      HasSum (fun r => w ^ (r + 1) • LinearMap.toMatrix b b (logModeOp C q V (-1) i (r + 1)))
        (G w) ∧
      NormedSpace.exp (G w) =
        LinearMap.toMatrix b b (phiOp C q V 1 i 0 * psiField C q V i w) := by
  have : FiniteDimensional ℂ V := b.finiteDimensional_of_finite
  set τ := LinearMap.toMatrixAlgEquiv b
  obtain ⟨G, hG, hG0, -, hsum⟩ := exists_hasSum_logModeOp b hc (hv i) (-1)
  obtain ⟨g, hg⟩ := exists_isCurrentDenominator hc hv
  have hg0 : ∀ᶠ w in 𝓝 0, g.eval w ≠ 0 :=
    g.continuous.continuousAt.eventually_ne (by rw [← coeff_zero_eq_eval_zero]; exact hg.1)
  set E := expCoeff (logModeOp C q V (-1) i)
  have hE : ∀ n, phiOp C q V 1 i 0 * phiOp C q V (-1) i n = E n := fun n => by
    rw [phiOp_eq_mul_expCoeff (-1), ← mul_assoc, phiOp_zero_mul, one_mul]
  have hnum : ∀ m : ℕ, phiOp C q V 1 i 0 * Algebra.lsmul ℂ ℂ V (cartanNum C q (-1) i g m) =
      ∑ n ∈ range (g.natDegree + 1), if n ≤ m then g.coeff n • E (m - n) else 0 := fun m => by
    rw [cartanNum, lsmul_evalSeq, GTL.evalSeq_apply, starProd, sum_over_range _ fun n => by simp,
      mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm]
    split_ifs with h
    · rw [← hE, phiOp, phiOp]
      congr 4
      push_cast [h]
      ring
    · rw [phi, freePhi, if_neg (by simp; omega), map_zero, map_zero, mul_zero, smul_zero]
  refine ⟨G, hG, hG0, ?_⟩
  filter_upwards [hsum, hg0] with w hw hgw
  refine ⟨hw.1, ?_⟩
  have h1 : HasSum (fun k : ℕ => w ^ k • τ (phiOp C q V 1 i 0 *
      Algebra.lsmul ℂ ℂ V (cartanNum C q (-1) i g k))) (g.eval w • NormedSpace.exp (G w)) := by
    have h : ∀ n ∈ range (g.natDegree + 1), HasSum
        (fun k => w ^ k • τ (if n ≤ k then g.coeff n • E (k - n) else 0))
        ((g.coeff n * w ^ n) • NormedSpace.exp (G w)) := fun n _ => by
      refine (hasSum_nat_add_iff' n).1 ?_
      rw [sum_eq_zero fun k hk => by
        rw [if_neg (not_le.2 (mem_range.1 hk)), map_zero, smul_zero], sub_zero]
      refine (hw.2.const_smul (g.coeff n * w ^ n)).congr_fun fun k => ?_
      rw [if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, map_smul, smul_smul, smul_smul,
        pow_add, mul_comm (w ^ k * w ^ n), mul_assoc, mul_comm (w ^ k)]
      rfl
    have h' := hasSum_sum h
    rw [← sum_smul, ← eval_eq_sum_range] at h'
    exact h'.congr_fun fun k => by rw [hnum, map_sum, smul_sum]
  have h2 := h1.unique (hasSum_sum_of_ne_finset_zero (s := range (g.natDegree + 1))
    fun k hk => by
      rw [lsmul_cartanNum_neg_one hc (hv i) hg, cartanNum_one_eq_zero i (by simp at hk; omega),
        map_zero, mul_zero, map_zero, smul_zero])
  refine smul_right_injective _ hgw (h2.trans ?_)
  dsimp only
  rw [← map_smul, ← mul_smul_comm, eval_smul_psiField i (hg.isGeneratingPoly_phiOp hc (hv i)) hgw,
    mul_sum, map_sum]
  exact sum_congr rfl fun k _ => by
    rw [lsmul_cartanNum_neg_one hc (hv i) hg, mul_smul_comm, map_smul]
    rfl

end QuantumGroup.QuantumAffine.ContourStep
