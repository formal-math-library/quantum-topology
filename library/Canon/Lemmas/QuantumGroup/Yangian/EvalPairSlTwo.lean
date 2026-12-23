/-
The pairing of the logarithms of ξ(u) on two evaluation modules of the Yangian of sl(2).
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairGeom
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.Lemmas.SpecialFunctions.GammaRatioProduct
import Mathlib.Analysis.Meromorphic.Complex
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Topology.DiscreteSubset

/-!
# Two evaluation modules of the Yangian of `𝔰𝔩₂` at `0`

For `ħ = 1`, on the line of the weights `σ`, `σ'` the exponential of the pairing of the two
logarithms with shift `1` is the expansion of
`(w + 1 + σ')(w + 1 - σ) / ((w + 1)(w + 1 + σ' - σ))`, and the two canonical products of this
function along `w + 2ℤ` are quotients of Gamma values.

## Main definitions

* `ratio`: that function.
* `gammaRatio`: the limits of the products.
* `pairDiag`: diagonal operators on the product of the two spaces.
-/

noncomputable section

open Filter Topology TensorProduct LinearRecurrence
open scoped Kronecker

namespace YangianEvalPair

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

/-- The weights. -/
def weightSign : Fin 2 → ℂ :=
  ![1, -1]

/-- The rational function on the line of `j`. -/
def ratio (j : Fin 2 × Fin 2) (w : ℂ) : ℂ :=
  (w + 1 + weightSign j.2) * (w + 1 - weightSign j.1) /
    ((w + 1) * (w + 1 + weightSign j.2 - weightSign j.1))

/-- The limits of the products, the sign being `+` for `true`. -/
def gammaRatio (ε : Bool) (j : Fin 2 × Fin 2) (s : ℂ) : ℂ :=
  if ε then Complex.Gamma ((s + 1 + weightSign j.2) / 2) *
      Complex.Gamma ((s + 1 - weightSign j.1) / 2) /
    (Complex.Gamma ((s + 1) / 2) * Complex.Gamma ((s + 1 + weightSign j.2 - weightSign j.1) / 2))
  else Complex.Gamma ((1 - s) / 2) *
      Complex.Gamma ((1 - s + weightSign j.1 - weightSign j.2) / 2) /
    (Complex.Gamma ((1 - s - weightSign j.2) / 2) * Complex.Gamma ((1 - s + weightSign j.1) / 2))

/-- The factors of the products. -/
def factor (ε : Bool) (j : Fin 2 × Fin 2) (s : ℂ) (n : ℕ) : ℂ :=
  if ε then (ratio j (s + n * ((2 : ℕ) * 1)))⁻¹ else ratio j (s - (n + 1) * ((2 : ℕ) * 1))

/-- A weight is `1` or `-1`. -/
theorem weightSign_eq (i : Fin 2) : ∃ m : ℤ, weightSign i = m := by
  fin_cases i
  · exact ⟨1, by simp [weightSign]⟩
  · exact ⟨-1, by simp [weightSign]⟩

/-- Away from the integers the linear factors do not vanish. -/
theorem add_intCast_ne_zero {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) (m : ℤ) : s + m ≠ 0 := fun e =>
  hs (-m) (by push_cast; linear_combination e)

/-- Away from the integers the ratio is not zero. -/
theorem ratio_ne_zero (j : Fin 2 × Fin 2) {w : ℂ} (hw : ∀ m : ℤ, w ≠ m) : ratio j w ≠ 0 := by
  obtain ⟨m₁, e₁⟩ := weightSign_eq j.1
  obtain ⟨m₂, e₂⟩ := weightSign_eq j.2
  refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_)
  · exact fun e => add_intCast_ne_zero hw (1 + m₂) (by push_cast; linear_combination e - e₂)
  · exact fun e => add_intCast_ne_zero hw (1 - m₁) (by push_cast; linear_combination e + e₁)
  · exact fun e => add_intCast_ne_zero hw 1 (by push_cast; linear_combination e)
  · exact fun e => add_intCast_ne_zero hw (1 + m₂ - m₁)
      (by push_cast; linear_combination e - e₂ + e₁)

/-- **The products tend to the quotients of Gamma values.** -/
theorem tendsto_prod_factor (ε : Bool) (j : Fin 2 × Fin 2) {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, factor ε j s n) atTop
      (𝓝 (gammaRatio ε j s)) := by
  obtain ⟨m₁, e₁⟩ := weightSign_eq j.1
  obtain ⟨m₂, e₂⟩ := weightSign_eq j.2
  cases ε
  · have H := Complex.tendsto_prod_gamma_ratio (x := (1 - s) / 2) (h := -weightSign j.2 / 2)
      (k := weightSign j.1 / 2)
      (fun m e => hs (1 - m₂ + 2 * m) (by push_cast; linear_combination -2 * e - e₂))
      (fun m e => hs (1 + m₁ + 2 * m) (by push_cast; linear_combination -2 * e + e₁))
    rw [show gammaRatio false j s = Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 - s) / 2 +
        -weightSign j.2 / 2 + weightSign j.1 / 2) / (Complex.Gamma ((1 - s) / 2 + -weightSign j.2 / 2) *
        Complex.Gamma ((1 - s) / 2 + weightSign j.1 / 2)) by rw [gammaRatio, if_neg (by simp)]; ring_nf]
    refine H.congr fun N => Finset.prod_congr rfl fun n _ => ?_
    rw [factor, if_neg (by simp), ratio, ← mul_div_mul_left _ _ (show (4 : ℂ) ≠ 0 by norm_num)]
    congr 1 <;> push_cast <;> ring
  · have H := Complex.tendsto_prod_gamma_ratio (x := (s + 1 + weightSign j.2) / 2)
      (h := -weightSign j.2 / 2) (k := -weightSign j.1 / 2)
      (fun m e => hs (-1 - 2 * m) (by push_cast; linear_combination 2 * e))
      (fun m e => hs (-1 - m₂ + m₁ - 2 * m) (by push_cast; linear_combination 2 * e - e₂ + e₁))
    rw [show gammaRatio true j s = Complex.Gamma ((s + 1 + weightSign j.2) / 2) *
        Complex.Gamma ((s + 1 + weightSign j.2) / 2 + -weightSign j.2 / 2 + -weightSign j.1 / 2) /
        (Complex.Gamma ((s + 1 + weightSign j.2) / 2 + -weightSign j.2 / 2) *
        Complex.Gamma ((s + 1 + weightSign j.2) / 2 + -weightSign j.1 / 2)) by
      rw [gammaRatio, if_pos rfl]; ring_nf]
    refine H.congr fun N => Finset.prod_congr rfl fun n _ => ?_
    rw [factor, if_pos rfl, ratio, inv_div, ← mul_div_mul_left _ _ (show (4 : ℂ) ≠ 0 by norm_num)]
    congr 1 <;> push_cast <;> ring

/-- The quotients of Gamma values are meromorphic. -/
theorem meromorphicAt_gammaRatio (ε : Bool) (j : Fin 2 × Fin 2) (s : ℂ) :
    MeromorphicAt (gammaRatio ε j) s := by
  have h : ∀ f : ℂ → ℂ, AnalyticAt ℂ f s → MeromorphicAt (fun z => Complex.Gamma (f z)) s :=
    fun f hf => (Meromorphic.Gamma (f s)).comp_analyticAt hf
  cases ε <;> unfold gammaRatio <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ((h _ (by fun_prop)).mul (h _ (by fun_prop))).div
      ((h _ (by fun_prop)).mul (h _ (by fun_prop)))

/-- The complement of the integers is codiscrete. -/
theorem eventually_ne_intCast : ∀ᶠ s : ℂ in codiscrete ℂ, ∀ m : ℤ, s ≠ m := by
  refine mem_codiscrete.2 fun x => disjoint_principal_right.2 ?_
  rcases em (∃ m : ℤ, x = m) with ⟨m, rfl⟩ | hx
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos),
      self_mem_nhdsWithin] with z hz hne
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    rintro k rfl
    rw [Metric.mem_ball, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at hz
    refine hne (congrArg Int.cast (sub_eq_zero.1 (Int.abs_lt_one_iff.1 ?_)))
    exact_mod_cast hz
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Complex.isClosed_range_intCast.isOpen_compl.mem_nhds fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩)]
      with z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact fun k hk => hz ⟨k, hk.symm⟩

/-- A property that holds codiscretely holds near every point, that point excepted. -/
theorem eventually_nhdsNE {P : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, P s) (x : ℂ) :
    ∀ᶠ s in 𝓝[≠] x, P s := by
  have h' := disjoint_principal_right.1 (mem_codiscrete.1 h x)
  rwa [compl_compl] at h'

/-- On two highest weights the product for `+` has a zero at `-1`. -/
theorem tendsto_gammaRatio_true :
    Tendsto (gammaRatio true (0, 0)) (𝓝[≠] (-1)) (𝓝 0) := by
  have h : ∀ {c : ℂ}, (∀ m : ℕ, c ≠ -m) → ContinuousAt Complex.Gamma c := fun hc =>
    (Complex.differentiableAt_Gamma _ hc).continuousAt
  have e : gammaRatio true (0, 0) = fun s => Complex.Gamma ((s + 2) / 2) *
      Complex.Gamma (s / 2) * ((Complex.Gamma ((s + 1) / 2))⁻¹ * (Complex.Gamma ((s + 1) / 2))⁻¹) :=
    funext fun s => by
      rw [gammaRatio, if_pos rfl]
      simp only [weightSign, Matrix.cons_val_zero, div_eq_mul_inv, mul_inv]
      ring_nf
  have hg : Continuous fun z : ℂ => (Complex.Gamma z)⁻¹ := by
    simpa [one_div] using Complex.differentiable_one_div_Gamma.continuous
  have hc : ContinuousAt (gammaRatio true (0, 0)) (-1) := by
    rw [e]
    refine ((ContinuousAt.comp (g := Complex.Gamma) (h fun m hm => ?_) (by fun_prop)).mul
      (ContinuousAt.comp (g := Complex.Gamma) (h fun m hm => ?_) (by fun_prop))).mul
      ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop))).continuousAt
    all_goals
      have := congrArg (fun z : ℂ => 2 * z.re) hm
      norm_num at this
      have h2 : ((2 * m : ℕ) : ℤ) ≠ 1 ∧ ((2 * m : ℕ) : ℤ) ≠ -1 := by omega
      first
        | exact h2.1 (by exact_mod_cast (by push_cast; linarith : ((2 * m : ℕ) : ℝ) = 1))
        | exact h2.2 (by exact_mod_cast (by push_cast; linarith : ((2 * m : ℕ) : ℝ) = -1))
  have := hc.continuousWithinAt (s := {-1}ᶜ)
  simpa [ContinuousWithinAt, e, Complex.Gamma_zero] using this

/-- On two highest weights the product for `-` at `-1`. -/
theorem tendsto_gammaRatio_false :
    Tendsto (gammaRatio false (0, 0)) (𝓝[≠] (-1)) (𝓝 (gammaRatio false (0, 0) (-1))) := by
  refine ContinuousAt.continuousWithinAt ?_
  have h : ∀ {c : ℂ}, 0 < c.re → ContinuousAt Complex.Gamma c := fun hc =>
    (Complex.differentiableAt_Gamma _ fun m hm => by
      have := congrArg Complex.re hm
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  unfold gammaRatio
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ((ContinuousAt.comp (g := Complex.Gamma) (h ?_) (by fun_prop)).mul
    (ContinuousAt.comp (g := Complex.Gamma) (h ?_) (by fun_prop))).div
    ((ContinuousAt.comp (g := Complex.Gamma) (h ?_) (by fun_prop)).mul
      (ContinuousAt.comp (g := Complex.Gamma) (h ?_) (by fun_prop))) ?_
  · norm_num [weightSign]
  · norm_num [weightSign]
  · norm_num [weightSign]
  · norm_num [weightSign]
  · refine mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ?_) (Complex.Gamma_ne_zero_of_re_pos ?_) <;>
      norm_num [weightSign]

/-- On two highest weights the product for `-` is not zero at `-1`. -/
theorem gammaRatio_false_ne_zero : gammaRatio false (0, 0) (-1) ≠ 0 := by
  unfold gammaRatio
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_) <;>
    refine Complex.Gamma_ne_zero_of_re_pos ?_ <;> norm_num [weightSign]

/-- The exponential of the pairing on the line of `j`. -/
def pairLog (j : Fin 2 × Fin 2) : ℕ → ℂ :=
  GTL.pairCoeff 1 (-GTL.geomSeq (-weightSign j.1)) (-GTL.geomSeq (-weightSign j.2))

/-- Its series times the denominator is the numerator. -/
theorem expSeries_pairLog (j : Fin 2 × Fin 2) :
    GTL.expSeries (pairLog j) * ((1 + PowerSeries.X) *
        (1 + PowerSeries.C (1 + weightSign j.2 - weightSign j.1) * PowerSeries.X)) =
      (1 + PowerSeries.C (1 + weightSign j.2) * PowerSeries.X) *
        (1 + PowerSeries.C (1 - weightSign j.1) * PowerSeries.X) := by
  have e : pairLog j = GTL.pairCoeff 1 (GTL.geomSeq (-weightSign j.1))
      (GTL.geomSeq (-weightSign j.2)) := by
    ext m; simp [pairLog, GTL.pairCoeff]
  have h := GTL.pairCoeff_geomSeq (1 : ℂ) (-weightSign j.1) (-weightSign j.2)
  rw [← e, eq_sub_iff_add_eq] at h
  have h' := congrArg GTL.expSeries h
  rw [GTL.expSeries_add, GTL.expSeries_add, GTL.expSeries_add] at h'
  simp only [GTL.expSeries_linearLog, Algebra.algebraMap_self, RingHom.id_apply] at h'
  simp only [map_add, map_sub, map_neg, map_one, neg_neg] at h' ⊢
  linear_combination h'

/-- The coefficients satisfy the recurrence of the denominator. -/
theorem pairLog_recurrence (j : Fin 2 × Fin 2) :
    QuantumAffine.expCoeff (pairLog j) 1 + (2 + weightSign j.2 - weightSign j.1) =
        2 + weightSign j.2 - weightSign j.1 ∧
      QuantumAffine.expCoeff (pairLog j) 2 +
          (2 + weightSign j.2 - weightSign j.1) * QuantumAffine.expCoeff (pairLog j) 1 +
          (1 + weightSign j.2 - weightSign j.1) =
        (1 + weightSign j.2) * (1 - weightSign j.1) ∧
      ∀ n : ℕ, QuantumAffine.expCoeff (pairLog j) (n + 3) +
          (2 + weightSign j.2 - weightSign j.1) * QuantumAffine.expCoeff (pairLog j) (n + 2) +
          (1 + weightSign j.2 - weightSign j.1) * QuantumAffine.expCoeff (pairLog j) (n + 1) = 0 := by
  have h := expSeries_pairLog j
  set p : ℂ := 2 + weightSign j.2 - weightSign j.1 with hp
  set q : ℂ := 1 + weightSign j.2 - weightSign j.1
  set r : ℂ := (1 + weightSign j.2) * (1 - weightSign j.1) with hr
  set F := GTL.expSeries (pairLog j) with hF
  have h' : F + PowerSeries.C p * (PowerSeries.X * F) + PowerSeries.C q * (PowerSeries.X ^ 2 * F) =
      1 + PowerSeries.C p * PowerSeries.X +
        PowerSeries.C r * PowerSeries.X ^ 2 := by
    simp only [hp, q, hr, map_add, map_sub, map_mul, map_one, map_ofNat] at h ⊢
    linear_combination h
  have hE : ∀ k, PowerSeries.coeff k F = QuantumAffine.expCoeff (pairLog j) k :=
    GTL.coeff_expSeries _
  have E0 : QuantumAffine.expCoeff (pairLog j) 0 = 1 := by simp [QuantumAffine.expCoeff]
  refine ⟨?_, ?_, fun n => ?_⟩
  · have := congrArg (PowerSeries.coeff 1) h'
    simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, hE, E0] at this
    linear_combination this
  · have := congrArg (PowerSeries.coeff 2) h'
    simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, hE, E0] at this
    linear_combination this
  · have := congrArg (PowerSeries.coeff (n + 3)) h'
    simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, hE] at this
    linear_combination this

/-- The standard basis of the product. -/
def pairBasis : Module.Basis (Fin 2 × Fin 2) ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0) :=
  (evalBasis 1 0).tensorProduct (evalBasis 1 0)

/-- Diagonal operators on the product of the two spaces. -/
def pairDiag : (Fin 2 × Fin 2 → ℂ) →ₐ[ℂ] Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0) :=
  (Matrix.toLinAlgEquiv pairBasis).toAlgHom.comp (Matrix.diagonalAlgHom ℂ)

/-- A product of two diagonal operators. -/
theorem map_evalDiag (f g : Fin 2 → ℂ) :
    TensorProduct.map (evalDiag 1 0 f) (evalDiag 1 0 g) = pairDiag fun j => f j.1 * g j.2 := by
  change _ = Matrix.toLin pairBasis pairBasis (Matrix.diagonal fun j => f j.1 * g j.2)
  rw [← Matrix.diagonal_kronecker_diagonal, pairBasis, Matrix.toLin_kronecker]
  exact congrArg₂ TensorProduct.map
    (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap Matrix.toLin_eq_toLin') _).symm
    (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap Matrix.toLin_eq_toLin') _).symm

/-- A matrix entry of a diagonal operator. -/
theorem pairBasis_repr_pairDiag (f : Fin 2 × Fin 2 → ℂ) (j : Fin 2 × Fin 2) :
    pairBasis.repr (pairDiag f (pairBasis j)) j = f j := by
  simp [pairDiag, Matrix.diagonal]

/-- A coefficient of diagonal operators is linear in the diagonal. -/
theorem exists_linearMap_coefficient (φ : Module.Dual ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0))
    (t : Eval 1 0 ⊗[ℂ] Eval 1 0) :
    ∃ L : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ, ∀ g, φ (pairDiag g t) = L g :=
  ⟨{ toFun := fun g => φ (pairDiag g t)
     map_add' := fun f g => by rw [map_add, LinearMap.add_apply, map_add]
     map_smul' := fun c g => by rw [map_smul, LinearMap.smul_apply, map_smul, RingHom.id_apply] },
    fun _ => rfl⟩

/-- The coefficient of `u^(-p-1)` in the logarithm of `ξ(u)` on the module at `0`. -/
theorem sum_log_coeff (p : ℕ) :
    ∑ k ∈ Finset.range (p + 1), ((-1 : ℂ) ^ k / (k + 1)) • PowerSeries.coeff (p + 1)
        ((PowerSeries.mk fun n => if n = 0 then 0
          else (1 : ℂ) • xiOp CartanDatum.slTwo 1 (Eval 1 0) 0 (n - 1)) ^ (k + 1)) =
      evalDiag 1 0 fun i => -GTL.geomSeq (-weightSign i) p := by
  have e : evalEnd 1 0 !![1, 0; 0, -1] = evalDiag 1 0 weightSign := by
    change _ = evalEnd 1 0 (Matrix.diagonal weightSign)
    congr 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [weightSign]
  have hS : (PowerSeries.mk fun n => if n = 0 then 0
      else (1 : ℂ) • xiOp CartanDatum.slTwo 1 (Eval 1 0) 0 (n - 1)) =
      PowerSeries.C (evalDiag 1 0 weightSign) * PowerSeries.X := by
    ext1 n
    rcases n with _ | n
    · simp
    · rcases n with _ | n <;> simp [xiOp_eval, e, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C]
  rw [hS, Finset.sum_eq_single p (fun k hk hkp => ?_) (by simp)]
  · rw [(PowerSeries.commute_X _).mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_self, mul_one, ← map_pow]
    change _ • evalEnd 1 0 (Matrix.diagonal _) = evalEnd 1 0 (Matrix.diagonal _)
    rw [← map_smul, ← Matrix.diagonal_smul]
    congr 2
    funext i
    simp [GTL.geomSeq, neg_pow (weightSign i)]
    ring
  · rw [(PowerSeries.commute_X _).mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero, smul_zero]

/-- The value of the series with the coefficients of the exponentials. -/
theorem one_add_value {w : ℂ} (hw : ∀ m : ℤ, w ≠ m) :
    1 + RationalSeries.value
      (fun n => pairDiag fun j => QuantumAffine.expCoeff (pairLog j) (n + 1)) w =
      pairDiag fun j => ratio j w := by
  set P : Finset ℂ := {-1, 1, -3}
  have hwP : w ∉ P := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hw (-1) (by simp [e]), fun e => hw 1 (by simp [e]),
      fun e => hw (-3) (by simp [e])⟩
  have hroot : ∀ j : Fin 2 × Fin 2, -(1 + weightSign j.2 - weightSign j.1) ∈ P := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [P, weightSign]
    all_goals norm_num
  have key : ∀ j : Fin 2 × Fin 2, ∀ h : Polynomial ℂ,
      GTL.evalSeq (fun n => QuantumAffine.expCoeff (pairLog j) (n + 1))
        (h * (Polynomial.X ^ 2 + Polynomial.C (2 + weightSign j.2 - weightSign j.1) * Polynomial.X +
          Polynomial.C (1 + weightSign j.2 - weightSign j.1))) = 0 := by
    intro j
    refine GTL.isGeneratingPoly_iff.1 fun i => ?_
    rw [← GTL.evalSeq_apply, mul_add, mul_add, map_add, map_add, ← pow_add, mul_left_comm,
      ← pow_succ, ← mul_comm (Polynomial.C _), ← Polynomial.smul_eq_C_mul,
      ← Polynomial.smul_eq_C_mul, map_smul, map_smul, GTL.evalSeq_X_pow, GTL.evalSeq_X_pow,
      GTL.evalSeq_X_pow]
    exact (pairLog_recurrence j).2.2 i
  have hfac : ∀ j : Fin 2 × Fin 2, (Polynomial.X ^ 2 +
      Polynomial.C (2 + weightSign j.2 - weightSign j.1) * Polynomial.X +
      Polynomial.C (1 + weightSign j.2 - weightSign j.1) : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C (-(1 + weightSign j.2 - weightSign j.1))) := fun j => by
    simp only [map_neg, map_one, sub_neg_eq_add, map_add, map_sub, map_ofNat]
    ring
  have hA : ∀ j : Fin 2 × Fin 2,
      GTL.IsAdapted (fun n => QuantumAffine.expCoeff (pairLog j) (n + 1)) P 2 := fun j h => by
    have hd : (Polynomial.X - Polynomial.C (-1)) *
        (Polynomial.X - Polynomial.C (-(1 + weightSign j.2 - weightSign j.1))) ∣
          GTL.polesPoly P 2 := by
      rcases eq_or_ne (-(1 + weightSign j.2 - weightSign j.1)) (-1) with e | e
      · rw [e, ← sq]
        exact Finset.dvd_prod_of_mem (fun p => (Polynomial.X - Polynomial.C p) ^ 2) (by simp [P])
      · refine (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (sub_ne_zero.2 e.symm).isUnit).mul_dvd ?_ ?_ <;>
          refine (dvd_pow_self _ two_ne_zero).trans
            (Finset.dvd_prod_of_mem (fun p => (Polynomial.X - Polynomial.C p) ^ 2) ?_)
        exacts [by simp [P], hroot j]
    obtain ⟨q, hq⟩ := hd
    rw [hq, ← hfac, show h * ((Polynomial.X ^ 2 +
        Polynomial.C (2 + weightSign j.2 - weightSign j.1) * Polynomial.X +
        Polynomial.C (1 + weightSign j.2 - weightSign j.1)) * q) = h * q * (Polynomial.X ^ 2 +
        Polynomial.C (2 + weightSign j.2 - weightSign j.1) * Polynomial.X +
        Polynomial.C (1 + weightSign j.2 - weightSign j.1)) by ring]
    exact key j _
  have hproj : ∀ (f : Polynomial ℂ) (j : Fin 2 × Fin 2),
      GTL.evalSeq (fun n i => QuantumAffine.expCoeff (pairLog i) (n + 1)) f j =
        GTL.evalSeq (fun n => QuantumAffine.expCoeff (pairLog j) (n + 1)) f := fun f j =>
    GTL.map_evalSeq (LinearMap.proj j : (Fin 2 × Fin 2 → ℂ) →ₗ[ℂ] ℂ) _ f
  have hpi : GTL.IsAdapted (fun n j => QuantumAffine.expCoeff (pairLog j) (n + 1)) P 2 := fun h =>
    funext fun j => by
      rw [hproj]
      exact hA j h
  have hop : GTL.IsAdapted
      (fun n => pairDiag fun j => QuantumAffine.expCoeff (pairLog j) (n + 1)) P 2 :=
    hpi.map pairDiag.toLinearMap
  rw [hop.value_eq hwP, ← AlgHom.toLinearMap_apply pairDiag,
    show (fun n => pairDiag fun j => QuantumAffine.expCoeff (pairLog j) (n + 1)) =
      fun n => pairDiag.toLinearMap ((fun n j => QuantumAffine.expCoeff (pairLog j) (n + 1)) n)
      from rfl, ← GTL.map_evalSeq, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    ← map_one pairDiag, ← map_add]
  refine congrArg _ (funext fun j => ?_)
  rw [Pi.add_apply, Pi.one_apply, hproj]
  obtain ⟨h1, h2, -⟩ := pairLog_recurrence j
  have r1 := (hA j).evalSeq_resolvent_mul hwP 1
  have r2 := (hA j).evalSeq_resolvent_mul hwP Polynomial.X
  have r3 := key j (GTL.resolvent P 2 w)
  set p : ℂ := 2 + weightSign j.2 - weightSign j.1 with hp
  set q : ℂ := 1 + weightSign j.2 - weightSign j.1 with hq
  set γ : ℕ → ℂ := fun n => QuantumAffine.expCoeff (pairLog j) (n + 1)
  set R := GTL.resolvent P 2 w
  have m0 : GTL.evalSeq γ 1 = γ 0 := by rw [← pow_zero Polynomial.X, GTL.evalSeq_X_pow]
  have m1 : GTL.evalSeq γ Polynomial.X = γ 1 := by rw [← pow_one Polynomial.X, GTL.evalSeq_X_pow]
  simp only [mul_sub, sub_mul, mul_add, mul_one, map_add, map_sub,
    mul_comm _ (Polynomial.C _), ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
    smul_mul_assoc, mul_smul_comm, m0, m1] at r1 r2 r3
  have hden : (w + 1) * (w + 1 + weightSign j.2 - weightSign j.1) ≠ 0 := by
    obtain ⟨m₁, e₁⟩ := weightSign_eq j.1
    obtain ⟨m₂, e₂⟩ := weightSign_eq j.2
    exact mul_ne_zero (fun e => add_intCast_ne_zero hw 1 (by push_cast; linear_combination e))
      (fun e => add_intCast_ne_zero hw (1 + m₂ - m₁)
        (by push_cast; linear_combination e - e₂ + e₁))
  simp only [pow_two, ← mul_assoc] at r1 r2 r3
  rw [ratio, eq_div_iff hden]
  simp only [γ] at r1 r2 r3 ⊢
  linear_combination (w + p) * r1 + r2 + r3 + h1 * w + h2

end YangianEvalPair

end
