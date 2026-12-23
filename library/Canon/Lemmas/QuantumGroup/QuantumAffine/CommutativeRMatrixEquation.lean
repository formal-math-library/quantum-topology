/-
The q-difference equation of the commutative R-matrix of the quantum loop algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeffAdd
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The `q`-difference equation of the commutative R-matrix

With `M m` the exponents of the commutative R-matrix and `N m = (q^(2lm) - 1) M m`, the series
`exp (∑ N m ζ^m)` is the expansion at `0` of the coefficient `A(ζ)` of the equation
`R(q^(2l) ζ) = A(ζ) R(ζ)`; `N m` has no denominator.  The commutative R-matrix satisfies this
equation near `0` and has the limit `q^(-Ω)` at `0`.

## Main statements

* `QuantumAffine.sub_one_smul_logRMatrixCoeff`: the coefficients of `log A(ζ)`.
* `QuantumAffine.step_formalRMatrixCoeff`: the equation for the formal series.
* `QuantumAffine.IsCommutativeRMatrix.tendsto_nhdsNE_zero`: the value at `0`.
* `QuantumAffine.eventually_hasSum_step_of_expansion`: the equation near `0`, from the expansion.
-/

noncomputable section

open Filter Topology Finset TensorProduct

namespace QuantumGroup.QuantumAffine

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W] {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

section Formal

/-- On modules with trivial central element the exponents of the R-matrix commute. -/
theorem commute_logRMatrixCoeff (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (m n : ℕ) :
    Commute (logRMatrixCoeff C q V W l c m) (logRMatrixCoeff C q V W l c n) := by
  unfold logRMatrixCoeff
  split_ifs with hm hn
  · exact Commute.zero_left _
  · exact Commute.zero_left _
  · exact Commute.zero_right _
  · refine (Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
      Commute.smul_left (Commute.sum_right _ _ _ fun i' _ => Commute.sum_right _ _ _ fun j' _ =>
        Commute.smul_right (TensorProduct.ext' fun v w => ?_) _) _).neg_left.neg_right
    simp [h_smul_comm hV i i' _ _ v, h_smul_comm hW j j' _ _ w]

/-- **The coefficients of the logarithm of `A(ζ)`** are those of the R-matrix without the
denominator. -/
theorem sub_one_smul_logRMatrixCoeff {m : ℕ} (hm : m ≠ 0) (hq : ((q : ℂ) ^ (2 * l)) ^ m ≠ 1) :
    ((((q : ℂ) ^ (2 * l)) ^ m) - 1) • logRMatrixCoeff C q V W l c m =
      logStepCoeff C q V W l c m := by
  rw [logStepCoeff, dif_neg hm, logRMatrixCoeff, dif_neg hm, smul_neg]
  simp only [smul_sum, smul_smul]
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (· • _) ?_)
  rw [zpow_natCast, zpow_neg, zpow_natCast]
  rw [← pow_mul, show 2 * l * m = m * l * 2 by ring, pow_mul] at hq ⊢
  set x := (q : ℂ) ^ (m * l)
  have hx : x ≠ 0 := pow_ne_zero _ q.ne_zero
  have hx1 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hq
  field_simp

/-- The equation for the exponential of the exponents. -/
theorem pow_smul_expCoeff_logRMatrixCoeff (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (n : ℕ) :
    ((q : ℂ) ^ (2 * l)) ^ n • expCoeff (logRMatrixCoeff C q V W l c) n =
      ∑ x ∈ antidiagonal n,
        expCoeff (fun m => (((q : ℂ) ^ (2 * l)) ^ m - 1) • logRMatrixCoeff C q V W l c m) x.1 *
          expCoeff (logRMatrixCoeff C q V W l c) x.2 := by
  rw [← expCoeff_add_of_commute
    (fun i j => ((commute_logRMatrixCoeff hV hW i j).smul_left _).smul_right _)
    (commute_logRMatrixCoeff hV hW)
    (fun i j => (commute_logRMatrixCoeff hV hW i j).smul_left _) n]
  refine (expCoeff_pow_smul _ _ n).symm.trans (congrArg (expCoeff · n) (funext fun m => ?_))
  module

/-- Off the unit circle no positive power of `q^(2l)` is `1`. -/
theorem pow_two_mul_pow_ne_one (hq : ‖(q : ℂ)‖ ≠ 1) (hl : 0 < l) {n : ℕ} (hn : n ≠ 0) :
    ((q : ℂ) ^ (2 * l)) ^ n ≠ 1 := fun h => by
  rw [← pow_mul] at h
  have h' := congrArg norm h
  rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)] at h'
  exact hq h'

/-- Off the unit circle `log A(ζ)` is the difference of `log R` at `q^(2l) ζ` and at `ζ`. -/
theorem logStepCoeff_eq (hq : ‖(q : ℂ)‖ ≠ 1) (hl : 0 < l) :
    logStepCoeff C q V W l c =
      fun m => (((q : ℂ) ^ (2 * l)) ^ m - 1) • logRMatrixCoeff C q V W l c m := funext fun m => by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [logStepCoeff, logRMatrixCoeff]
  · exact (sub_one_smul_logRMatrixCoeff hm (pow_two_mul_pow_ne_one hq hl hm)).symm

/-- **The `q`-difference equation** `R⁰(q^(2l) ζ) = A(ζ) R⁰(ζ)` of the formal R-matrix on vectors of
weights `μ`, `ν`, coefficient by coefficient. -/
theorem step_formalRMatrixCoeff [DecidableEq I] {ħ : ℂ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (hq₁ : ‖(q : ℂ)‖ ≠ 1)
    (hc : C.IsTCartanInverse l c) (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (μ ν : I → ℤ) (n : ℕ) :
    ((q : ℂ) ^ (2 * l)) ^ n • formalRMatrixCoeff C q V W hq hc μ ν n =
      ∑ x ∈ antidiagonal n, expCoeff (logStepCoeff C q V W l c) x.1 *
        formalRMatrixCoeff C q V W hq hc μ ν x.2 := by
  simp only [formalRMatrixCoeff, mul_smul_comm]
  rw [smul_comm, pow_smul_expCoeff_logRMatrixCoeff hV hW, logStepCoeff_eq hq₁ hc.1, smul_sum]

omit [Fintype I] in
/-- A submodule of the tensor product of two type `1` modules that contains the products of weight
vectors is everything. -/
theorem mem_of_tmul_weightSpace_mem (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (S : Submodule ℂ (V ⊗[ℂ] W)) (h : ∀ μ ν, ∀ v ∈ weightSpace C q V μ,
      ∀ w ∈ weightSpace C q W ν, v ⊗ₜ w ∈ S) (t : V ⊗[ℂ] W) : t ∈ S := by
  induction t with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem ha hb
  | tmul a b =>
    induction (hV.2 ▸ Submodule.mem_top : a ∈ ⨆ μ : I → ℤ, weightSpace C q V μ)
      using Submodule.iSup_induction' with
    | zero => rw [zero_tmul]; exact S.zero_mem
    | add x y _ _ hx hy => rw [add_tmul]; exact S.add_mem hx hy
    | mem μ v hv =>
      induction (hW.2 ▸ Submodule.mem_top : b ∈ ⨆ ν : I → ℤ, weightSpace C q W ν)
        using Submodule.iSup_induction' with
      | zero => rw [tmul_zero]; exact S.zero_mem
      | add x y _ _ hx hy => rw [tmul_add]; exact S.add_mem hx hy
      | mem ν w hw => exact h μ ν v hv w hw

end Formal

section Series

variable [DecidableEq I] {ħ : ℂ} {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- **The value at `0`**: `q^(-(μ,ν))` on vectors of weights `μ`, `ν`. -/
theorem IsCommutativeRMatrix.tendsto_nhdsNE_zero (hR : IsCommutativeRMatrix C q ħ l c R)
    {μ ν : I → ℤ} {v : V} (hv : v ∈ weightSpace C q V μ) {w : W} (hw : w ∈ weightSpace C q W ν)
    (φ : Module.Dual ℂ (V ⊗[ℂ] W)) :
    Tendsto (fun ζ => φ (R ζ (v ⊗ₜ w))) (𝓝[≠] 0)
      (𝓝 (Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) * φ (v ⊗ₜ w))) := by
  classical
  set a : ℕ → ℂ := fun n => Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
    φ (expCoeff (logRMatrixCoeff C q V W l c) n (v ⊗ₜ w))
  set f : ℂ → ℂ := fun ζ => φ (R ζ (v ⊗ₜ w))
  have h0 : HasFPowerSeriesAt (Function.update f 0 (a 0))
      (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [eventually_nhdsWithin_iff.1 (hR.hasSum_expansion μ ν v hv w hw φ)] with ζ hζ
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm _ (a _)]
    rcases eq_or_ne ζ 0 with rfl | hne
    · rw [Function.update_self]
      refine (hasSum_ite_eq 0 (a 0)).congr_fun fun j => ?_
      rcases j with _ | j <;> simp
    · rw [Function.update_of_ne hne]
      simpa [a, f, formalRMatrixCoeff] using hζ hne
  have h1 : a 0 = Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
      φ (v ⊗ₜ w) := by simp [a, expCoeff_zero]
  rw [← h1]
  have := h0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [Function.update_self] at this
  exact this.congr' (eventually_nhdsWithin_of_forall fun ζ hζ => Function.update_of_ne hζ _ _)

omit [DecidableEq I] in
/-- The formal R-matrix converges near `0`. -/
theorem eventually_summable_expCoeff_of_expansion (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (hexp : ∀ (μ ν : I → ℤ), ∀ v ∈ weightSpace C q V μ, ∀ w ∈ weightSpace C q W ν,
      ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n : ℕ => Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
          φ (expCoeff (logRMatrixCoeff C q V W l c) n (v ⊗ₜ w)) * ζ ^ n)
        (φ (R ζ (v ⊗ₜ w))))
    (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W) :
    ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
      Summable fun n : ℕ => φ (expCoeff (logRMatrixCoeff C q V W l c) n t) * ζ ^ n := by
  refine mem_of_tmul_weightSpace_mem hV hW
    { carrier := {t | ∀ᶠ ζ in 𝓝[≠] (0 : ℂ),
        Summable fun n : ℕ => φ (expCoeff (logRMatrixCoeff C q V W l c) n t) * ζ ^ n}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        filter_upwards [hx, hy] with ζ h₁ h₂
        exact (h₁.add h₂).congr fun n => by simp [add_mul]
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        filter_upwards [hx] with ζ h
        exact (h.mul_left r).congr fun n => by simp [mul_assoc] } ?_ t
  intro μ ν v hv w hw
  refine (hexp μ ν v hv w hw φ).mono fun ζ h => ?_
  exact (summable_mul_left_iff (Complex.exp_ne_zero _)).1
    (h.summable.congr fun n => mul_assoc _ _ _)

omit [DecidableEq I] in
open scoped Matrix.Norms.Operator in
/-- **The equation near `0`**: `A(ζ)` converges and takes `R(ζ)` to `R(q^(2l) ζ)`. -/
theorem eventually_hasSum_step_of_expansion [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (hexp : ∀ (μ ν : I → ℤ), ∀ v ∈ weightSpace C q V μ, ∀ w ∈ weightSpace C q W ν,
      ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n : ℕ => Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
          φ (expCoeff (logRMatrixCoeff C q V W l c) n (v ⊗ₜ w)) * ζ ^ n)
        (φ (R ζ (v ⊗ₜ w)))) :
    (∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), Summable fun n : ℕ =>
      φ (expCoeff (fun m => (((q : ℂ) ^ (2 * l)) ^ m - 1) • logRMatrixCoeff C q V W l c m) n t) *
        ζ ^ n) ∧
    ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W), ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
      (fun n : ℕ =>
        φ (expCoeff (fun m => (((q : ℂ) ^ (2 * l)) ^ m - 1) • logRMatrixCoeff C q V W l c m) n
          (R ζ t)) * ζ ^ n)
      (φ (R ((q : ℂ) ^ (2 * l) * ζ) t)) := by
  classical
  set M := logRMatrixCoeff C q V W l c
  set κ : ℂ := (q : ℂ) ^ (2 * l)
  set b := Module.finBasis ℂ (V ⊗[ℂ] W)
  set Φ := LinearMap.toMatrixAlgEquiv b
  set E : ℕ → Matrix _ _ ℂ := fun n => Φ (expCoeff M n)
  set G : ℕ → Matrix _ _ ℂ := fun n => Φ (expCoeff (fun m => (κ ^ m - 1) • M m) n)
  have hrec : ∀ n, κ ^ n • E n = ∑ x ∈ antidiagonal n, G x.1 * E x.2 := fun n => by
    simp only [E, G, ← map_smul, ← map_mul, ← map_sum]
    exact congrArg Φ (pow_smul_expCoeff_logRMatrixCoeff hV.1 hW.1 n)
  -- a geometric bound for the two series
  obtain ⟨ζ₀, hζ₀, hne⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_summable_expCoeff_of_expansion hV hW hexp (b.coord i) (b j)).and
        eventually_mem_nhdsWithin).exists
  have hne : ζ₀ ≠ 0 := hne
  have hsum : Summable fun n => ζ₀ ^ n • E n := by
    refine Pi.summable.2 fun i => Pi.summable.2 fun j => (hζ₀ i j).congr fun n => ?_
    simp [E, Φ, M, LinearMap.toMatrixAlgEquiv_apply, mul_comm]
  obtain ⟨B, hB⟩ := hsum.tendsto_atTop_zero.norm.bddAbove_range
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, rfl⟩)
  set r : ℝ := ‖ζ₀‖⁻¹ * (1 + ‖κ‖)
  have hr : 0 < r := mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) (by positivity)
  have hE : ∀ n, ‖E n‖ ≤ B * ‖ζ₀‖⁻¹ ^ n := fun n => by
    have h : ‖ζ₀ ^ n • E n‖ ≤ B := hB ⟨n, rfl⟩
    rw [norm_smul, norm_pow] at h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀' (pow_pos (norm_pos_iff.2 hne) n)]
    exact h
  have hEr : ∀ n, ‖E n‖ ≤ B * r ^ n ∧ ‖κ ^ n • E n‖ ≤ B * r ^ n := fun n => by
    refine ⟨(hE n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hB0),
        ?_⟩
    · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
    · rw [norm_smul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hE n) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hB0
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  set K : ℝ := (2 * B + 2) * r
  have hK : ∀ n, ‖G n‖ ≤ max 1 ‖G 0‖ * K ^ n := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      set D := max 1 ‖G 0‖
      have hD : 1 ≤ D := le_max_left _ _
      rcases n with _ | n
      · simp [D]
      have hG : G (n + 1) = κ ^ (n + 1) • E (n + 1) -
          ∑ a ∈ range (n + 1), G a * E (n + 1 - a) := by
        rw [hrec, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
        simp [E, expCoeff_zero]
      have hgeo : ∀ k, (∑ a ∈ range k, K ^ a * r ^ (k - a)) * (K - r) ≤ r * K ^ k := fun k => by
        induction k with
        | zero => simp; positivity
        | succ k ihk =>
          rw [sum_range_succ, add_mul, Nat.add_sub_cancel_left, pow_one, sum_congr rfl fun a ha =>
            show K ^ a * r ^ (k + 1 - a) = K ^ a * r ^ (k - a) * r by
              rw [Nat.succ_sub (by simp at ha; omega), pow_succ, mul_assoc], ← sum_mul, pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left ihk hr.le]
      rw [hG]
      refine (norm_sub_le _ _).trans ((add_le_add (hEr _).2 (norm_sum_le_of_le _ fun a ha =>
        (norm_mul_le _ _).trans (mul_le_mul (ih a (mem_range.1 ha)) (hEr _).1 (norm_nonneg _)
          (by positivity)))).trans ?_)
      have hS := hgeo (n + 1)
      rw [sum_congr rfl fun a _ => show D * K ^ a * (B * r ^ (n + 1 - a)) =
        D * B * (K ^ a * r ^ (n + 1 - a)) by ring, ← mul_sum]
      set S := ∑ a ∈ range (n + 1), K ^ a * r ^ (n + 1 - a)
      have hKr : K - r = (2 * B + 1) * r := by simp only [K]; ring
      rw [hKr] at hS
      have hS' : (2 * B + 1) * S ≤ K ^ (n + 1) := le_of_mul_le_mul_right (by linarith) hr
      have hrn : r ^ (n + 1) * (2 * B + 2) ≤ K ^ (n + 1) := by
        simp only [K, mul_pow]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) n.succ_ne_zero) (by positivity)
      have hS0 : 0 ≤ S := sum_nonneg fun a _ => by positivity
      nlinarith [mul_nonneg hB0 (pow_nonneg hr.le (n + 1)), pow_nonneg hr.le (n + 1),
        mul_nonneg (zero_le_one.trans hD) hS0,
        mul_le_mul_of_nonneg_right hD (show 0 ≤ K ^ (n + 1) by positivity),
        mul_le_mul_of_nonneg_left hS' (zero_le_one.trans hD)]
  set ρ : ℝ := K + r
  have hρ : 0 < ρ := by positivity
  have hnorm : ∀ {ζ : ℂ}, ‖ζ‖ * ρ < 1 → Summable (fun n => ‖ζ ^ n • G n‖) ∧
      Summable fun n => ‖ζ ^ n • E n‖ := fun {ζ} hζ => by
    have hg := summable_geometric_of_lt_one (by positivity) hζ
    refine ⟨.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
        (hg.mul_left (max 1 ‖G 0‖)),
      .of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hg.mul_left B)⟩ <;>
      rw [norm_smul, norm_pow, mul_pow, mul_left_comm] <;>
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    · exact (hK n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hr.le) n) (by positivity))
    · exact (hEr n).1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.le (le_add_of_nonneg_left (by positivity)) n) hB0)
  have hsmall : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖ζ‖ * ρ < 1 := by
    refine nhdsWithin_le_nhds ((continuous_norm.mul continuous_const).continuousAt.eventually_lt
      continuousAt_const ?_)
    simp
  have hGsum : ∀ {ζ : ℂ}, ‖ζ‖ * ρ < 1 → ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (u : V ⊗[ℂ] W),
      HasSum (fun n : ℕ => φ (expCoeff (fun m => (κ ^ m - 1) • M m) n u) * ζ ^ n)
        (φ (Φ.symm (∑' n, ζ ^ n • G n) u)) := fun {ζ} hζ φ u => by
    set L : Matrix _ _ ℂ →ₗ[ℂ] ℂ := φ ∘ₗ LinearMap.applyₗ u ∘ₗ Φ.symm.toLinearMap
    refine ((hnorm hζ).1.of_norm.hasSum.map L L.continuous_of_finiteDimensional).congr_fun fun n =>
        ?_
    simp [L, G, mul_comm]
  have hκ : κ ≠ 0 := pow_ne_zero _ q.ne_zero
  have hmul : Tendsto (fun ζ : ℂ => κ * ζ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_nhdsWithin_of_forall fun ζ hζ => mul_ne_zero hκ hζ⟩
    simpa using ((continuous_const_mul κ).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  refine ⟨fun φ t => hsmall.mono fun ζ hζ => (hGsum hζ φ t).summable, fun φ t => ?_⟩
  have key : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), R (κ * ζ) t = Φ.symm (∑' n, ζ ^ n • G n) (R ζ t) := by
    refine mem_of_tmul_weightSpace_mem hV hW
      { carrier := {t | ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), R (κ * ζ) t = Φ.symm (∑' n, ζ ^ n • G n) (R ζ t)}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          filter_upwards [hx, hy] with ζ h₁ h₂
          rw [map_add, map_add, map_add, h₁, h₂]
        zero_mem' := by simp
        smul_mem' := fun r x hx => by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          filter_upwards [hx] with ζ h
          simp [h] } ?_ t
    intro μ ν v hv w hw
    set e := Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν)
    have hx : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), ‖ζ‖ * ρ < 1 ∧
        R ζ (v ⊗ₜ w) = e • Φ.symm (∑' n, ζ ^ n • E n) (v ⊗ₜ w) := by
      filter_upwards [hsmall, eventually_all.2 fun i =>
        hexp μ ν v hv w hw (b.coord i)] with ζ hζ hi
      refine ⟨hζ, b.ext_elem fun i => ?_⟩
      set L : Matrix _ _ ℂ →ₗ[ℂ] ℂ :=
        b.coord i ∘ₗ LinearMap.applyₗ (e • (v ⊗ₜ[ℂ] w)) ∘ₗ Φ.symm.toLinearMap
      have hT := (hnorm hζ).2.of_norm.hasSum.map L L.continuous_of_finiteDimensional
      have := (hi i).unique (hT.congr_fun fun n => by simp [L, E, e, M]; ring)
      simp only [Module.Basis.coord_apply, L] at this ⊢
      exact this.trans (congrArg (fun x => b.repr x i)
        ((Φ.symm (∑' n, ζ ^ n • E n)).map_smul e (v ⊗ₜ[ℂ] w)))
    filter_upwards [hx, hmul.eventually hx] with ζ h₁ h₂
    have hprod : (∑' n, ζ ^ n • G n) * (∑' n, ζ ^ n • E n) = ∑' n, (κ * ζ) ^ n • E n :=
      (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm h₁.1).1 (hnorm h₁.1).2).trans
        (tsum_congr fun n => by
          rw [mul_pow, mul_smul, smul_comm, hrec, smul_sum]
          refine sum_congr rfl fun x hx => ?_
          rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hx])
    rw [h₁.2, h₂.2, map_smul, ← Module.End.mul_apply, ← map_mul]
    exact congrArg (fun A => e • Φ.symm A (v ⊗ₜ[ℂ] w)) hprod.symm
  filter_upwards [key, hsmall] with ζ hk hs
  rw [hk]
  exact hGsum hs φ (R ζ t)

end Series

end QuantumGroup.QuantumAffine

end
