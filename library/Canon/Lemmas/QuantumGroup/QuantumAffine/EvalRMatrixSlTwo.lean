/-
An evaluation module of spin one and a diagonal rational operator on a product of two modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalVerma
import Canon.QuantumGroup.QuantumAffineModule
import Canon.QuantumGroup.TCartanInverse
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The spin one evaluation module at `q = 2`

The evaluation Verma module of weight `q²` at `1` has the finite quotient of the first three
values.  On its product with the two-dimensional evaluation module the exponential of the
commutative part of the R-matrix is rational.

## Main results

* `QuantumAffine.expCoeff_apply`: exponential coefficients on a common eigenvector.
* `QuantumAffine.hasSum_expCoeff_ratio`: the sum of a product of two such exponentials.
* `QuantumAffine.coeff_eq_zero_of_eventually_hasSum`: a series that vanishes near `0` is zero.
* `QuantumAffine.EvalRMatrix.Spin`, `h_smul_spin`, `h_smul_factor`, `weight_spin`,
  `weight_factor`: the two modules.
* `QuantumAffine.EvalRMatrix.entry`, `op`: the rational operator; `hasSum_entry`: its series.
* `QuantumAffine.EvalRMatrix.isTypeOne_factor`, `isTypeOne_spin`, `isTypeOne_one`: the three modules
  are finite-dimensional of type `1`; `isTCartanInverse_slTwo`, `norm_two_ne_one`: the parameters.
* `QuantumAffine.EvalRMatrix.oneVector`, `not_meromorphicAt_jump`: the trivial module and a
  function that is not meromorphic, for counterexamples.
-/

noncomputable section

open Filter Topology TensorProduct

namespace QuantumGroup.QuantumAffine

/-- On a common eigenvector the exponential coefficients are those of the eigenvalues. -/
theorem expCoeff_apply {U : Type*} [AddCommGroup U] [Module ℂ U] (A : ℕ → Module.End ℂ U)
    (a : ℕ → ℂ) (u : U) (h : ∀ m, m ≠ 0 → A m u = a m • u) (n : ℕ) :
    expCoeff A n u = expCoeff a n • u := by
  have hp : ∀ l k, (PowerSeries.coeff k ((PowerSeries.mk fun m => if m = 0 then 0 else A m :
        PowerSeries (Module.End ℂ U)) ^ l) : Module.End ℂ U) u =
      PowerSeries.coeff k ((PowerSeries.mk fun m => if m = 0 then (0 : ℂ) else a m) ^ l) • u := by
    intro l
    induction l with
    | zero =>
      intro k
      by_cases hk : k = 0 <;> simp [hk, PowerSeries.coeff_one]
    | succ l ih =>
      intro k
      simp only [pow_succ, PowerSeries.coeff_mul, LinearMap.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Module.End.mul_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      by_cases hx : x.2 = 0
      · simp [hx]
      · rw [if_neg hx, if_neg hx, h _ hx, map_smul, ih, smul_smul, mul_comm]
  simp only [expCoeff, LinearMap.sum_apply, LinearMap.smul_apply, hp, Finset.sum_smul, smul_smul,
    smul_eq_mul]

/-- The series of the exponential of `expCoeff_ratio`. -/
theorem hasSum_ratio (ρ c ζ : ℂ) (h : ‖ρ * ζ‖ < 1) :
    HasSum (fun n : ℕ => (if n = 0 then 1 else (1 - c) * ρ ^ n) * ζ ^ n)
        ((1 - c * ρ * ζ) / (1 - ρ * ζ)) ∧
      Summable fun n : ℕ => ‖(if n = 0 then 1 else (1 - c) * ρ ^ n) * ζ ^ n‖ := by
  have e : (fun n : ℕ => (if n = 0 then 1 else (1 - c) * ρ ^ n) * ζ ^ n) =
      fun n => (if n = 0 then c else 0) + (1 - c) * (ρ * ζ) ^ n := by
    funext n
    rcases n with _ | n <;> simp [mul_pow]
    ring
  have hne : 1 - ρ * ζ ≠ 0 := sub_ne_zero.2 fun he => by
    rw [← he, norm_one] at h
    exact lt_irrefl _ h
  refine ⟨?_, ?_⟩
  · rw [e]
    have h' := (hasSum_ite_eq (0 : ℕ) c).add
      ((hasSum_geometric_of_norm_lt_one h).mul_left (1 - c))
    have hv : c + (1 - c) * (1 - ρ * ζ)⁻¹ = (1 - c * ρ * ζ) / (1 - ρ * ζ) := by
      field_simp
      ring
    rwa [hv] at h'
  · rw [funext fun n => congrArg norm (congrFun e n)]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_add_le _ _) ?_
    refine Summable.add (summable_of_ne_finset_zero (s := {0}) fun n hn => ?_) ?_
    · simp only [Finset.mem_singleton] at hn
      simp [hn]
    · simpa only [norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) h).mul_left ‖1 - c‖

/-- The series of a product of two of the exponentials of `expCoeff_ratio`. -/
theorem hasSum_expCoeff_ratio (a : ℕ → ℂ) (ρ c σ d ζ : ℂ)
    (ha : ∀ m : ℕ, m ≠ 0 → (m : ℂ) * a m = ρ ^ m * (1 - c ^ m) + σ ^ m * (1 - d ^ m))
    (hρ : ‖ρ * ζ‖ < 1) (hσ : ‖σ * ζ‖ < 1) :
    HasSum (fun n => expCoeff a n * ζ ^ n)
      ((1 - c * ρ * ζ) / (1 - ρ * ζ) * ((1 - d * σ * ζ) / (1 - σ * ζ))) := by
  let g : ℂ → ℂ → ℕ → ℂ := fun ρ c n => (if n = 0 then 1 else (1 - c) * ρ ^ n) * ζ ^ n
  obtain ⟨h₁, s₁⟩ : HasSum (g ρ c) ((1 - c * ρ * ζ) / (1 - ρ * ζ)) ∧
      Summable fun n => ‖g ρ c n‖ := hasSum_ratio ρ c ζ hρ
  obtain ⟨h₂, s₂⟩ : HasSum (g σ d) ((1 - d * σ * ζ) / (1 - σ * ζ)) ∧
      Summable fun n => ‖g σ d n‖ := hasSum_ratio σ d ζ hσ
  let b : ℂ → ℂ → ℕ → ℂ := fun ρ c m => ρ ^ m * (1 - c ^ m) / m
  have hb : ∀ ρ c : ℂ, ∀ n, expCoeff (b ρ c) n = if n = 0 then 1 else (1 - c) * ρ ^ n := fun ρ c n =>
    expCoeff_ratio _ ρ c (fun m hm => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm)) n
  have hsum : ∀ n, expCoeff a n = expCoeff (fun m => b ρ c m + b σ d m) n := fun n => by
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 3
    ext m
    simp only [PowerSeries.coeff_mk]
    split_ifs with hm
    · rfl
    · apply mul_left_cancel₀ (Nat.cast_ne_zero.2 hm : (m : ℂ) ≠ 0)
      rw [ha m hm, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm)]
  have hconv : ∀ n, expCoeff a n * ζ ^ n =
      ∑ p ∈ Finset.range (n + 1), g ρ c p * g σ d (n - p) := fun n => by
    rw [hsum, expCoeff_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p ≤ n := by simpa [Nat.lt_succ_iff] using hp
    have e : ζ ^ n = ζ ^ p * ζ ^ (n - p) := by rw [← pow_add, Nat.add_sub_cancel' hp']
    rw [hb, hb, e]
    simp only [g]
    ring
  have hn : Summable fun n => ‖∑ p ∈ Finset.range (n + 1), g ρ c p * g σ d (n - p)‖ :=
    summable_norm_sum_mul_range_of_summable_norm s₁ s₂
  have htsum : (∑' n, g ρ c n) * (∑' n, g σ d n) =
      ∑' n, ∑ p ∈ Finset.range (n + 1), g ρ c p * g σ d (n - p) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm s₁ s₂
  have hs := hn.of_norm.hasSum
  rw [← htsum, h₁.tsum_eq, h₂.tsum_eq] at hs
  rw [funext hconv]
  exact hs

/-- A series whose sum is zero near `0` has only zero coefficients. -/
theorem coeff_eq_zero_of_eventually_hasSum (a : ℕ → ℂ)
    (h : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => a n * ζ ^ n) 0) (n : ℕ) : a n = 0 := by
  have h0 : HasFPowerSeriesAt (fun ζ : ℂ => if ζ = 0 then a 0 else 0)
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with ζ hζ
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm _ (a _)]
    rcases eq_or_ne ζ 0 with rfl | hne
    · rw [if_pos rfl]
      have e : (fun j : ℕ => a j * (0 : ℂ) ^ j) = fun j => if j = 0 then a 0 else 0 := by
        funext j
        rcases j with _ | j <;> simp
      rw [e]
      exact hasSum_ite_eq 0 (a 0)
    · rw [if_neg hne]
      exact hζ hne
  have hlim : Tendsto (fun ζ : ℂ => if ζ = 0 then a 0 else 0) (𝓝[≠] 0) (𝓝 (a 0)) := by
    simpa using h0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha : a 0 = 0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ζ hζ => (if_neg hζ).symm))
  have h1 : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    have e : (fun ζ : ℂ => if ζ = 0 then a 0 else 0) = 0 := by funext ζ; simp [ha]
    rwa [e] at h0
  have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) h1.eq_zero
  rw [FormalMultilinearSeries.coeff_ofScalars] at this
  exact this.trans rfl

namespace EvalRMatrix

open EvalTensor

/-- The weight `q²`. -/
abbrev four : ℂˣ :=
  two ^ 2

/-- The first three values of a function. -/
def cut : (ℕ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i : Fin 3 => (i : ℕ)

/-- The extension by zero. -/
def extend : (Fin 3 → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun f j := if h : j < 3 then f ⟨j, h⟩ else 0
  map_add' f g := by funext j; by_cases h : j < 3 <;> simp [h]
  map_smul' c f := by funext j; by_cases h : j < 3 <;> simp [h]

/-- The cut undoes the extension. -/
theorem cut_extend (f : Fin 3 → ℂ) : cut (extend f) = f := by
  funext i
  simp [cut, extend]

/-- The values on the generators of the quotient. -/
def spinGen (g : Gen (Fin 1)) : Module.End ℂ (Fin 3 → ℂ) :=
  cut ∘ₗ vermaGen CartanDatum.slTwo two four 1 g ∘ₗ extend

/-- The functions that vanish at `0`, `1`, `2` are stable. -/
theorem cut_vermaGen (g : Gen (Fin 1)) (f : ℕ → ℂ) :
    cut (vermaGen CartanDatum.slTwo two four 1 g f) = spinGen g (cut f) := by
  have hf : ∀ j, j < 3 → f j = extend (cut f) j := fun j hj => by simp [cut, extend, hj]
  have h3 : vermaCoeff CartanDatum.slTwo two four 2 = 0 := by
    simp [vermaCoeff, qPow_two, zpow_neg]
  funext i
  rcases g with ⟨s, i', r⟩ | ⟨i', r⟩ | ⟨s, i'⟩ | s
  · rcases Int.units_eq_one_or s with rfl | rfl
    · fin_cases i <;>
        simp [spinGen, vermaGen, vermaRaise, cut, extend, h3]
    · fin_cases i <;> simp [spinGen, vermaGen, vermaLower, cut, extend]
  all_goals fin_cases i <;> simp [spinGen, vermaGen, cut, extend]

/-- The quotient of the value of any word. -/
theorem lift_spinGen (u : FreeAlgebra ℂ (Gen (Fin 1))) :
    ∀ f : ℕ → ℂ, FreeAlgebra.lift ℂ spinGen u (cut f) =
      cut (FreeAlgebra.lift ℂ (vermaGen CartanDatum.slTwo two four 1) u f) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => intro f; simp [Module.algebraMap_end_apply]
  | grade1 g => intro f; simp [cut_vermaGen]
  | add x y hx hy => intro f; simp [hx, hy]
  | mul x y hx hy => intro f; simp [hx, hy]

/-- The quotient respects Drinfeld's relations. -/
theorem spinGen_rel (u w : FreeAlgebra ℂ (Gen (Fin 1))) (h : Rel CartanDatum.slTwo two u w) :
    FreeAlgebra.lift ℂ spinGen u = FreeAlgebra.lift ℂ spinGen w :=
  LinearMap.ext fun f => by
    rw [← cut_extend f, lift_spinGen, lift_spinGen, vermaGen_rel two_sub_inv u w h]

/-- The representation of spin one. -/
def spinHom : QuantumAffine CartanDatum.slTwo two →ₐ[ℂ] Module.End ℂ (Fin 3 → ℂ) :=
  lift spinGen spinGen_rel

/-- The module of spin one. -/
abbrev Spin : Type :=
  RepModule spinHom

/-- The standard basis. -/
def spinBasis : Module.Basis (Fin 3) ℂ Spin :=
  (Pi.basisFun ℂ (Fin 3)).map (RepModule.of spinHom)

/-- The parameter `ħ` of `q = 2`. -/
def hbar : ℂ :=
  Real.log 2 / (Real.pi * Complex.I)

/-- `q = exp (π i ħ)`. -/
theorem exp_hbar : Complex.exp (Real.pi * Complex.I * hbar) = 2 := by
  rw [hbar, mul_div_cancel₀ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    Complex.I_ne_zero), ← Complex.ofReal_exp, Real.exp_log two_pos, Complex.ofReal_ofNat]

/-- A sum over the Laurent polynomial `1`. -/
theorem sum_coeff_one (f : ℤ → ℂ) :
    ∑ r ∈ (1 : LaurentPolynomial ℤ).coeff.support,
      (((1 : LaurentPolynomial ℤ).coeff r : ℤ) : ℂ) * f r = f 0 := by
  rw [show (1 : LaurentPolynomial ℤ).coeff = Finsupp.single 0 1 from rfl,
    Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same,
    Int.cast_one, one_mul]

/-- The weights of the two-dimensional module. -/
def factorWeight : Fin 2 → ℤ :=
  ![1, -1]

/-- The weights of the three-dimensional module. -/
def spinWeight : Fin 3 → ℤ :=
  ![2, 0, -2]

/-- `m (q - q⁻¹)` times the eigenvalues of `h_m` on the two-dimensional module. -/
def factorLog (m : ℕ) : Fin 2 → ℂ :=
  ![1 - (4 : ℂ)⁻¹ ^ m, -((4 : ℂ) ^ m - 1)]

/-- `m (q - q⁻¹)` times the eigenvalues of `h_{-m}` on the three-dimensional module. -/
def spinLog (m : ℕ) : Fin 3 → ℂ :=
  ![(16 : ℂ) ^ m - 1, (16 : ℂ) ^ m + (4 : ℂ)⁻¹ ^ m - (4 : ℂ) ^ m - 1,
    (4 : ℂ)⁻¹ ^ m - (4 : ℂ) ^ m]

/-- The action of `h_m` on the basis of the two-dimensional module. -/
theorem h_smul_factor (m : ℕ) (hm : m ≠ 0) (i : Fin 2) :
    h CartanDatum.slTwo two 0 ⟨m, Int.natCast_ne_zero.2 hm⟩ • basis i =
      ((m : ℂ)⁻¹ * (3 / 2 : ℂ)⁻¹ * factorLog m i) • basis i := by
  rw [show basis i = (Pi.single i 1 : Fin 2 → ℂ) from Pi.basisFun_apply ℂ (Fin 2) i]
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
    (h CartanDatum.slTwo two 0 ⟨m, Int.natCast_ne_zero.2 hm⟩)) (Pi.single i 1 : Fin 2 → ℂ) =
      ((m : ℂ)⁻¹ * (3 / 2 : ℂ)⁻¹ * factorLog m i) • (Pi.single i 1 : Fin 2 → ℂ)
  have hq := sub_inv_mul_qInt two (m : ℤ)
  norm_num [Units.val_inv_eq_inv_val] at hq
  have hq' : qInt two (m : ℤ) = (3 / 2 : ℂ)⁻¹ * ((2 : ℂ) ^ m - ((2 : ℂ) ^ m)⁻¹) := by
    rw [← hq]; ring
  rw [evalRep, h, lift_mk, freeH, FreeAlgebra.lift_ι_apply]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [evalGen, qPow_two, factorLog, hq', Matrix.col]
  all_goals rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
  all_goals field_simp
  all_goals ring

/-- The action of `h_{-m}` on the basis of the three-dimensional module. -/
theorem h_smul_spin (m : ℕ) (hm : m ≠ 0) (i : Fin 3) :
    h CartanDatum.slTwo two 0 ⟨-(m : ℤ), neg_ne_zero.2 (Int.natCast_ne_zero.2 hm)⟩ • spinBasis i =
      ((m : ℂ)⁻¹ * (3 / 2 : ℂ)⁻¹ * spinLog m i) • spinBasis i := by
  change spinHom (h CartanDatum.slTwo two 0 ⟨-(m : ℤ), neg_ne_zero.2 (Int.natCast_ne_zero.2 hm)⟩)
    (Pi.basisFun ℂ (Fin 3) i) = ((m : ℂ)⁻¹ * (3 / 2 : ℂ)⁻¹ * spinLog m i) • Pi.basisFun ℂ (Fin 3) i
  rw [spinHom, h, lift_mk, freeH, FreeAlgebra.lift_ι_apply]
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [spinGen, vermaGen, vermaLog, vermaPoint, cut, extend, qPow_two, spinLog, zpow_neg,
      -zpow_natCast]
  all_goals norm_num
  all_goals simp only [show (1 / 16 : ℂ) ^ m = (((4 : ℂ) ^ m) ^ 2)⁻¹ by
      rw [← pow_mul, mul_comm m 2, pow_mul, one_div, inv_pow]; norm_num,
    show (16 : ℂ) ^ m = ((4 : ℂ) ^ m) ^ 2 by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num]
  all_goals field_simp
  all_goals ring

/-- Weight vectors of the two-dimensional module. -/
theorem weight_factor (μ : Fin 1 → ℤ) (v : Factor)
    (hv : v ∈ weightSpace CartanDatum.slTwo two Factor μ) (i : Fin 2) (hi : basis.repr v i ≠ 0) :
    μ 0 = factorWeight i := by
  have e : Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
      (k CartanDatum.slTwo two 1 0)) (v : Fin 2 → ℂ) i =
        ((two ^ μ 0 : ℂˣ) : ℂ) * (v : Fin 2 → ℂ) i := by
    have := congrFun (hv 0) i
    rw [qPow_two] at this
    exact this
  have hz : ((two ^ μ 0 : ℂˣ) : ℂ) = (2 : ℂ) ^ factorWeight i := by
    refine (mul_right_cancel₀ (b := (v : Fin 2 → ℂ) i) hi ?_).symm
    rw [← e, evalRep, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
    fin_cases i <;>
      simp [evalGen, qPow_two, factorWeight] <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [Units.val_zpow_eq_zpow_val] at hz
  have := congrArg (‖·‖) hz
  simp only [norm_zpow, Units.val_mk0, Complex.norm_ofNat] at this
  exact zpow_right_injective₀ (by norm_num) (by norm_num) this

/-- Weight vectors of the three-dimensional module. -/
theorem weight_spin (ν : Fin 1 → ℤ) (w : Spin)
    (hw : w ∈ weightSpace CartanDatum.slTwo two Spin ν) (i : Fin 3)
    (hi : spinBasis.repr w i ≠ 0) : ν 0 = spinWeight i := by
  have e : spinHom (k CartanDatum.slTwo two 1 0) (w : Fin 3 → ℂ) i =
        ((two ^ ν 0 : ℂˣ) : ℂ) * (w : Fin 3 → ℂ) i := by
    have := congrFun (hw 0) i
    rw [qPow_two] at this
    exact this
  have hz : ((two ^ ν 0 : ℂˣ) : ℂ) = (2 : ℂ) ^ spinWeight i := by
    refine (mul_right_cancel₀ (b := (w : Fin 3 → ℂ) i) hi ?_).symm
    rw [← e, spinHom, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
    change _ = ((vermaWeight CartanDatum.slTwo two four (i : ℕ) ^ ((1 : ℤˣ) : ℤ) : ℂˣ) : ℂ) *
      extend (w : Fin 3 → ℂ) (i : ℕ)
    fin_cases i <;>
      norm_num [vermaWeight, extend, qPow_two, spinWeight, zpow_neg]
  rw [Units.val_zpow_eq_zpow_val] at hz
  have := congrArg (‖·‖) hz
  simp only [norm_zpow, Units.val_mk0, Complex.norm_ofNat] at this
  exact zpow_right_injective₀ (by norm_num) (by norm_num) this

/-- The two ratios `(ρ, c)` of each pair of weight vectors. -/
def ratios : Fin 2 → Fin 3 → (ℂ × ℂ) × (ℂ × ℂ) :=
  ![![((1, 4), (0, 1)), ((1, 4), (1, 4⁻¹)), ((1, 4⁻¹), (0, 1))],
    ![((16, 4⁻¹), (0, 1)), ((16, 4⁻¹), (1, 4)), ((1, 4), (0, 1))]]

/-- The power of `2` at `ζ = 0`: `2 ^ (-μ ν / 2)`. -/
def leading : Fin 2 → Fin 3 → ℂ :=
  ![![2⁻¹, 1, 2], ![2, 1, 2⁻¹]]

/-- The rational function of a pair of weight vectors. -/
def entry (i : Fin 2) (j : Fin 3) (ζ : ℂ) : ℂ :=
  leading i j *
    ((1 - (ratios i j).1.2 * (ratios i j).1.1 * ζ) / (1 - (ratios i j).1.1 * ζ) *
      ((1 - (ratios i j).2.2 * (ratios i j).2.1 * ζ) / (1 - (ratios i j).2.1 * ζ)))

/-- The diagonal operator with these values. -/
def op (ζ : ℂ) : Module.End ℂ (Factor ⊗[ℂ] Spin) :=
  (basis.tensorProduct spinBasis).constr ℂ fun p => entry p.1 p.2 ζ • (basis p.1 ⊗ₜ spinBasis p.2)

/-- The operator on a basis vector. -/
theorem op_apply (ζ : ℂ) (i : Fin 2) (j : Fin 3) :
    op ζ (basis i ⊗ₜ spinBasis j) = entry i j ζ • (basis i ⊗ₜ spinBasis j) := by
  rw [op, ← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis,
    Module.Basis.tensorProduct_apply]

/-- The pair of Cartan elements of degrees `m`, `-m` on a pair of basis vectors. -/
theorem map_h_apply (m : ℕ) (hm : m ≠ 0) (i : Fin 2) (j : Fin 3) :
    TensorProduct.map
        (Algebra.lsmul ℂ ℂ Factor (h CartanDatum.slTwo two 0 ⟨m, Int.natCast_ne_zero.2 hm⟩))
        (Algebra.lsmul ℂ ℂ Spin
          (h CartanDatum.slTwo two 0 ⟨-(m : ℤ), neg_ne_zero.2 (Int.natCast_ne_zero.2 hm)⟩))
        (basis i ⊗ₜ spinBasis j) =
      ((m : ℂ)⁻¹ * (3 / 2 : ℂ)⁻¹ * factorLog m i * ((m : ℂ)⁻¹ * (3 / 2 : ℂ)⁻¹ * spinLog m j)) •
        (basis i ⊗ₜ spinBasis j) := by
  simp only [TensorProduct.map_tmul, Algebra.lsmul_coe, h_smul_factor m hm, h_smul_spin m hm,
    TensorProduct.smul_tmul_smul]

/-- The exponents: the products of the two eigenvalues over `q^(2m) - q^(-2m)`, negated. -/
def logValue (i : Fin 2) (j : Fin 3) (m : ℕ) : ℂ :=
  -((m : ℂ)⁻¹ * (factorLog m i * spinLog m j) / ((4 : ℂ) ^ m - ((4 : ℂ) ^ m)⁻¹))

/-- The exponents are sums of two logarithms of ratios. -/
theorem natCast_mul_logValue (i : Fin 2) (j : Fin 3) (m : ℕ) (hm : m ≠ 0) :
    (m : ℂ) * logValue i j m =
      (ratios i j).1.1 ^ m * (1 - (ratios i j).1.2 ^ m) +
        (ratios i j).2.1 ^ m * (1 - (ratios i j).2.2 ^ m) := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h16 : (16 : ℂ) ^ m = ((4 : ℂ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have hX : ((4 : ℂ) ^ m) ^ 2 - 1 ≠ 0 := by
    rw [← pow_mul]
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg (‖·‖) h
    simp only [norm_pow, Complex.norm_ofNat, norm_one] at this
    exact absurd this (one_lt_pow₀ (by norm_num) (by omega)).ne'
  fin_cases i <;> fin_cases j <;>
    simp [logValue, factorLog, spinLog, ratios, h16, inv_pow]
  all_goals field_simp
  all_goals ring

/-- The series of an entry. -/
theorem hasSum_entry (i : Fin 2) (j : Fin 3) (a : ℕ → ℂ)
    (ha : ∀ m, m ≠ 0 → a m = logValue i j m) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
      HasSum (fun n => leading i j * expCoeff a n * ζ ^ n) (entry i j ζ) := by
  have hball : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖ζ‖ < 16⁻¹ :=
    (Metric.eventually_nhds_iff.2 ⟨16⁻¹, by norm_num, fun ζ hζ => by simpa using hζ⟩).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hball] with ζ hζ
  have hb : ∀ ρ : ℂ, ‖ρ‖ ≤ 16 → ‖ρ * ζ‖ < 1 := fun ρ hρ => by
    rw [norm_mul]
    nlinarith [norm_nonneg ρ, norm_nonneg ζ]
  have h := (hasSum_expCoeff_ratio a _ (ratios i j).1.2 _ (ratios i j).2.2 ζ
    (fun m hm => by rw [ha m hm]; exact natCast_mul_logValue i j m hm)
    (hb (ratios i j).1.1 (by fin_cases i <;> fin_cases j <;> simp [ratios]))
    (hb (ratios i j).2.1 (by fin_cases i <;> fin_cases j <;> simp [ratios]))).mul_left (leading i j)
  simpa only [mul_assoc, entry] using h

/-- The coefficients of a series with the sum `entry i j`. -/
theorem coeff_eq_of_hasSum_entry (i : Fin 2) (j : Fin 3) (b : ℕ → ℂ)
    (h : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => b n * ζ ^ n) (entry i j ζ)) (n : ℕ) :
    b n = leading i j * expCoeff (logValue i j) n := by
  refine sub_eq_zero.1 (coeff_eq_zero_of_eventually_hasSum
    (fun n => b n - leading i j * expCoeff (logValue i j) n) ?_ n)
  filter_upwards [h, hasSum_entry i j _ fun _ _ => rfl] with ζ h₁ h₂
  simpa [sub_mul] using h₁.sub h₂

/-- The coordinate on the two top vectors. -/
def topCoord : Module.Dual ℂ (Factor ⊗[ℂ] Spin) :=
  (basis.tensorProduct spinBasis).coord (0, 0)

/-- The coordinate of the two top vectors. -/
theorem topCoord_apply : topCoord (basis 0 ⊗ₜ spinBasis 0) = 1 := by
  simp [topCoord]

/-- The first two coefficients of an exponential. -/
theorem expCoeff_one {A : Type*} [Ring A] [Algebra ℂ A] (a : ℕ → A) :
    expCoeff a 1 = a 1 := by
  simp [expCoeff, Finset.sum_range_succ, PowerSeries.coeff_one]

/-- The top vector of the two-dimensional module has weight `1`. -/
theorem top_mem_weightSpace :
    basis 0 ∈ weightSpace CartanDatum.slTwo two Factor (fun _ => 1) := by
  intro i
  obtain rfl := Fin.eq_zero i
  rw [show basis 0 = (Pi.single 0 1 : Fin 2 → ℂ) from Pi.basisFun_apply ℂ (Fin 2) 0]
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
    (k CartanDatum.slTwo two 1 0)) (Pi.single 0 1 : Fin 2 → ℂ) =
      ((qPow CartanDatum.slTwo two 0 ^ (1 : ℤ) : ℂˣ) : ℂ) • (Pi.single 0 1 : Fin 2 → ℂ)
  rw [evalRep, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
  funext j
  fin_cases j <;> simp [evalGen, qPow_two, Matrix.col]

/-- The top vector of the three-dimensional module has weight `2`. -/
theorem spinBasis_mem_weightSpace :
    spinBasis 0 ∈ weightSpace CartanDatum.slTwo two Spin (fun _ => 2) := by
  intro i
  obtain rfl := Fin.eq_zero i
  change spinHom (k CartanDatum.slTwo two 1 0) (Pi.basisFun ℂ (Fin 3) 0) =
    ((qPow CartanDatum.slTwo two 0 ^ (2 : ℤ) : ℂˣ) : ℂ) • Pi.basisFun ℂ (Fin 3) 0
  rw [spinHom, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
  funext j
  fin_cases j <;> simp [spinGen, vermaGen, vermaWeight, cut, extend, qPow_two, zpow_neg]

end EvalRMatrix

namespace EvalRMatrix

open EvalTensor

/-- The vector `1` of the trivial module. -/
def oneVector : RepModule (trivialEnd CartanDatum.slTwo two) :=
  (1 : ℂ)

/-- The Cartan elements kill the trivial module. -/
theorem h_smul_one (r : {r : ℤ // r ≠ 0})
    (v : RepModule (trivialEnd CartanDatum.slTwo two)) :
    h CartanDatum.slTwo two 0 r • v = 0 := by
  change trivialHom CartanDatum.slTwo two (h CartanDatum.slTwo two 0 r) * @id ℂ v = (0 : ℂ)
  simp [trivialHom, h, freeH, trivialGen]

/-- `k` fixes the trivial module. -/
theorem k_smul_one (v : RepModule (trivialEnd CartanDatum.slTwo two)) :
    k CartanDatum.slTwo two 1 0 • v = v := by
  change trivialHom CartanDatum.slTwo two (k CartanDatum.slTwo two 1 0) * @id ℂ v = @id ℂ v
  simp [trivialHom, k, freeK, trivialGen]

/-- A non-zero vector of the trivial module has weight `0` only. -/
theorem weight_one (μ : Fin 1 → ℤ) (v : RepModule (trivialEnd CartanDatum.slTwo two))
    (hv : v ∈ weightSpace CartanDatum.slTwo two _ μ) (hne : v ≠ 0) : μ 0 = 0 := by
  have e := hv 0
  rw [k_smul_one, qPow_two] at e
  have hz : ((two ^ μ 0 : ℂˣ) : ℂ) = 1 :=
    mul_right_cancel₀ (b := @id ℂ v) hne (e.symm.trans (one_mul (@id ℂ v)).symm)
  rw [Units.val_zpow_eq_zpow_val] at hz
  have := congrArg (‖·‖) hz
  simp only [norm_zpow, Units.val_mk0, Complex.norm_ofNat, norm_one] at this
  exact zpow_right_injective₀ (by norm_num) (by norm_num) (this.trans (zpow_zero (2 : ℝ)).symm)

/-- The vector `1` has weight `0`. -/
theorem oneVector_mem_weightSpace :
    oneVector ∈ weightSpace CartanDatum.slTwo two _ (fun _ => 0) := by
  intro i
  obtain rfl := Fin.eq_zero i
  rw [k_smul_one, zpow_zero, Units.val_one, one_smul]

/-- The product of the two coordinates. -/
def pairing : Module.Dual ℂ (RepModule (trivialEnd CartanDatum.slTwo two) ⊗[ℂ]
    RepModule (trivialEnd CartanDatum.slTwo two)) :=
  TensorProduct.lift (LinearMap.mul ℂ ℂ)

/-- The product of `1` and `1`. -/
theorem pairing_oneVector : pairing (oneVector ⊗ₜ oneVector) = 1 :=
  one_mul 1

/-- The pair `(2, 1)` inverts the `T`-Cartan matrix of `sl(2)`. -/
theorem isTCartanInverse_slTwo : CartanDatum.slTwo.IsTCartanInverse 2 (fun _ _ => 1) := by
  refine ⟨two_pos, fun i k => ?_⟩
  obtain rfl := Fin.eq_zero i
  obtain rfl := Fin.eq_zero k
  have h : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  simp [h]

/-- `|2| ≠ 1`. -/
theorem norm_two_ne_one : ‖((two : ℂˣ) : ℂ)‖ ≠ 1 := by
  norm_num

instance : FiniteDimensional ℂ (RepModule (trivialEnd CartanDatum.slTwo two)) :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

instance : FiniteDimensional ℂ Factor :=
  inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))

instance : FiniteDimensional ℂ Spin :=
  inferInstanceAs (FiniteDimensional ℂ (Fin 3 → ℂ))

/-- The standard vectors of the two-dimensional module are weight vectors. -/
theorem basis_mem_weightSpace (a : Fin 2) :
    basis a ∈ weightSpace CartanDatum.slTwo two Factor (fun _ => factorWeight a) := by
  intro i
  obtain rfl := Fin.eq_zero i
  rw [show basis a = (Pi.single a 1 : Fin 2 → ℂ) from Pi.basisFun_apply ℂ (Fin 2) a]
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
    (k CartanDatum.slTwo two 1 0)) (Pi.single a 1 : Fin 2 → ℂ) =
      ((qPow CartanDatum.slTwo two 0 ^ factorWeight a : ℂˣ) : ℂ) • (Pi.single a 1 : Fin 2 → ℂ)
  rw [evalRep, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
  funext j
  fin_cases a <;> fin_cases j <;>
    simp [evalGen, qPow_two, factorWeight, Matrix.col, zpow_neg] <;> rfl

/-- The standard vectors of the three-dimensional module are weight vectors. -/
theorem spinBasis_mem_weightSpace' (a : Fin 3) :
    spinBasis a ∈ weightSpace CartanDatum.slTwo two Spin (fun _ => spinWeight a) := by
  intro i
  obtain rfl := Fin.eq_zero i
  change spinHom (k CartanDatum.slTwo two 1 0) (Pi.basisFun ℂ (Fin 3) a) =
    ((qPow CartanDatum.slTwo two 0 ^ spinWeight a : ℂˣ) : ℂ) • Pi.basisFun ℂ (Fin 3) a
  rw [spinHom, k, lift_mk, freeK, FreeAlgebra.lift_ι_apply]
  funext j
  fin_cases a <;> fin_cases j <;>
    norm_num [spinGen, vermaGen, vermaWeight, cut, extend, qPow_two, spinWeight, zpow_neg] <;>
    rfl

/-- A module with a basis of weight vectors on which `c^{1/2}` is the identity has type `1`. -/
theorem isTypeOne_of_basis {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (QuantumAffine CartanDatum.slTwo two) M]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo two) M] {ι : Type*}
    (b : Module.Basis ι ℂ M) (w : ι → Fin 1 → ℤ)
    (hb : ∀ a, b a ∈ weightSpace CartanDatum.slTwo two M (w a))
    (hc : ∀ v : M, cHalf CartanDatum.slTwo two 1 • v = v) :
    IsTypeOne CartanDatum.slTwo two M :=
  ⟨hc, top_unique (b.span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun a =>
    Submodule.mem_iSup_of_mem (w a) (hb a))))⟩

/-- The two-dimensional module has type `1`. -/
theorem isTypeOne_factor : IsTypeOne CartanDatum.slTwo two Factor := by
  refine isTypeOne_of_basis basis _ basis_mem_weightSpace fun v => ?_
  change Matrix.mulVec (evalRep CartanDatum.slTwo two 1 two_sub_inv
    (cHalf CartanDatum.slTwo two 1)) (v : Fin 2 → ℂ) = (v : Fin 2 → ℂ)
  simp [evalRep, cHalf, lift_mk, freeC, evalGen]
  exact Matrix.one_mulVec _

/-- The three-dimensional module has type `1`. -/
theorem isTypeOne_spin : IsTypeOne CartanDatum.slTwo two Spin := by
  refine isTypeOne_of_basis spinBasis _ spinBasis_mem_weightSpace' fun v => ?_
  change spinHom (cHalf CartanDatum.slTwo two 1) (v : Fin 3 → ℂ) = (v : Fin 3 → ℂ)
  rw [spinHom, cHalf, lift_mk, freeC, FreeAlgebra.lift_ι_apply]
  exact cut_extend (v : Fin 3 → ℂ)

/-- The trivial module has type `1`. -/
theorem isTypeOne_one :
    IsTypeOne CartanDatum.slTwo two (RepModule (trivialEnd CartanDatum.slTwo two)) := by
  have hc : ∀ v : RepModule (trivialEnd CartanDatum.slTwo two),
      cHalf CartanDatum.slTwo two 1 • v = v := fun v => by
    change trivialHom CartanDatum.slTwo two (cHalf CartanDatum.slTwo two 1) * @id ℂ v = @id ℂ v
    simp [trivialHom, cHalf, freeC, trivialGen]
  refine ⟨hc, top_unique fun v _ => Submodule.mem_iSup_of_mem (fun _ => 0) fun i => ?_⟩
  obtain rfl := Fin.eq_zero i
  rw [k_smul_one, zpow_zero, Units.val_one, one_smul]

/-- A function that jumps on a circle is not meromorphic. -/
theorem not_meromorphicAt_jump :
    ¬ MeromorphicAt (fun ζ : ℂ => if 2 < ‖ζ‖ then (2 : ℂ) else 1) 2 := by
  intro h
  have hneg : ∀ ε > (0 : ℝ), ∀ s : ℝ, 0 < s → s < ε → s < 1 →
      ((2 : ℂ) + s) ≠ 2 ∧ ((2 : ℂ) - s) ≠ 2 ∧ dist ((2 : ℂ) + s) 2 < ε ∧
        dist ((2 : ℂ) - s) 2 < ε ∧ 2 < ‖(2 : ℂ) + s‖ ∧ ¬ 2 < ‖(2 : ℂ) - s‖ := by
    intro ε _ s hs hsε hs1
    have e₁ : ((2 : ℂ) + s) = ((2 + s : ℝ) : ℂ) := by push_cast; rfl
    have e₂ : ((2 : ℂ) - s) = ((2 - s : ℝ) : ℂ) := by push_cast; rfl
    have n₁ : ‖(2 : ℂ) + s‖ = 2 + s := by
      rw [e₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have n₂ : ‖(2 : ℂ) - s‖ = 2 - s := by
      rw [e₂, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    refine ⟨by simpa using hs', by simpa using hs', ?_, ?_, by linarith, by linarith⟩ <;>
      simpa [dist_eq_norm, abs_of_pos hs] using hsε
  rcases (h.sub (MeromorphicAt.const 1 2)).eventually_eq_zero_or_eventually_ne_zero with hev | hev <;>
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev) <;>
    obtain ⟨s, hs, hsε, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s < ε ∧ s < 1 :=
      ⟨min ε 1 / 2, by positivity, by linarith [min_le_left ε 1],
        by linarith [min_le_right ε 1]⟩ <;>
    obtain ⟨h₁, h₂, d₁, d₂, n₁, n₂⟩ := hneg ε hε s hs hsε hs1
  · have := hball d₁ h₁
    simp [n₁] at this
    norm_num at this
  · have := hball d₂ h₂
    simp [n₂] at this

end EvalRMatrix

end QuantumGroup.QuantumAffine

end
