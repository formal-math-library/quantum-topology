/-
The commutative R-matrix of the quantum loop algebra from that of the Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopLog
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopStep
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairFourier
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RMatrixSwap
import Canon.QuantumGroup.QuantumAffine.CommutativeRMatrix
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# The commutative R-matrix of the loop algebra

High up the limit of the windows of the R-matrix of two modules is
`exp (-πi κ) exp (∑ m, ζ^m M_m)`, `ζ = exp (2πis)`, where
`M_m = -m ∑ c_ij(q^m) / (q^(ml) - q^(-ml)) A_i(m) A'_j(-m)` and `A_i(m) = (q_i - q_i⁻¹) h_{i,m}`.
It descends along `ζ` to the commutative R-matrix of the loop modules.

## Main results

* `QuantumGroup.GTL.exists_isCommutativeRMatrix_loop`
* `QuantumGroup.GTL.eventually_comm_rMatrixOp_eq_loop`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v w

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

section Pair

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (π : RepPair C ħ R)

/-- The series `loopSum` of the logarithm of one node. -/
def RepPair.logSum (b : Bool) (i : I) (n : ℂ) : π.cartan :=
  loopSum (π.log b i) n

variable (l c) in
/-- The coefficient of `exp (2πims)` in the exponent of the limit of the windows. -/
def RepPair.windowCoeff (m : ℕ) : π.cartan :=
  -∑ i, ∑ j, ((m : ℂ) *
      (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) *
        Complex.exp (Real.pi * Complex.I * ħ) ^ ((m : ℤ) * r)) /
      (Complex.exp (Real.pi * Complex.I * ħ) ^ ((m * l : ℕ) : ℤ) -
        Complex.exp (Real.pi * Complex.I * ħ) ^ (-((m * l : ℕ) : ℤ)))) •
    (π.logSum true i m * π.logSum false j (-(m : ℂ)))

variable (l c) in
/-- The constant factor of the limit of the windows, `exp (-πi κ)`. -/
def RepPair.windowConst : π.cartan :=
  NormedSpace.exp (-((Real.pi * Complex.I) • π.stepResidue l c))

/-- The constant factor on an eigenvector of its exponent. -/
theorem RepPair.apply_windowConst [FiniteDimensional ℂ R] {M : Type*} [AddCommGroup M]
    [Module ℂ M] (τ : π.cartan →ₐ[ℂ] Module.End ℂ M) {μ : ℂ} {x : M}
    (hx : τ (-((Real.pi * Complex.I) • π.stepResidue l c)) x = μ • x) (L : M →ₗ[ℂ] ℂ) :
    L (τ (π.windowConst l c) x) = Complex.exp μ * L x :=
  apply_exp_of_eigen (π' := τ) _ hx L

omit [Fintype I] in
/-- Linear functionals of convergent sums in the Cartan subalgebra. -/
theorem RepPair.hasSum_linearMap [FiniteDimensional ℂ R] (L : π.cartan →ₗ[ℂ] ℂ)
    {f : ℕ → π.cartan} {a : π.cartan} (hf : HasSum f a) : HasSum (fun n => L (f n)) (L a) :=
  hf.map L L.continuous_of_finiteDimensional

/-- The series of the logarithm of one node in the algebra. -/
theorem RepPair.hasSum_logSum [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ} {K : ℕ}
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (b : Bool) (i : I) (n : ℂ) :
    HasSum (fun p : ℕ => ((2 * Real.pi * Complex.I) ^ (p + 1) * n ^ p / p.factorial) •
      (π.log b i p : R)) (π.logSum b i n : R) := by
  obtain ⟨r, D, -, ht⟩ := RepPair.exists_log_bound h
  exact (summable_norm_loopSum (ht b i) n).of_norm.hasSum.map π.cartan.val
    continuous_subtype_val

/-- The exponential of an integral multiple of `πiħ`. -/
theorem exp_zpow_eq (ħ : ℂ) (k : ℤ) :
    Complex.exp (Real.pi * Complex.I * ħ) ^ k = cycExp (k * ħ / 2) := by
  rw [← Complex.exp_int_mul, cycExp]
  congr 1
  ring

/-- The scalar of one frequency, for either sign. -/
theorem sgn_mul_cycExp_div (σ : Bool) (l n : ℕ) (r : ℤ) :
    -((1 - cycExp (stepShift ħ l σ) ^ n)⁻¹ *
        (sgn σ * Complex.exp (2 * Real.pi * Complex.I * n * ((sgn σ * l + r) * ħ / 2)))) =
      Complex.exp (Real.pi * Complex.I * ħ) ^ ((n : ℤ) * r) /
        (Complex.exp (Real.pi * Complex.I * ħ) ^ ((n * l : ℕ) : ℤ) -
          Complex.exp (Real.pi * Complex.I * ħ) ^ (-((n * l : ℕ) : ℤ))) := by
  simp only [exp_zpow_eq]
  set a := cycExp (((n * l : ℕ) : ℂ) * ħ / 2)
  set b := cycExp (((n : ℂ) * r) * ħ / 2)
  have ha : a ≠ 0 := cycExp_ne_zero _
  have e₁ : cycExp (stepShift ħ l σ) ^ n = if σ then a ^ 2 else (a ^ 2)⁻¹ := by
    cases σ <;>
      simp only [a, cycExp, stepShift, sgn, Bool.false_eq_true, if_false, if_true,
        ← Complex.exp_nat_mul, ← Complex.exp_neg] <;>
      congr 1 <;> push_cast <;> ring
  have e₂ : Complex.exp (2 * Real.pi * Complex.I * n * ((sgn σ * l + r) * ħ / 2)) =
      (if σ then a else a⁻¹) * b := by
    cases σ <;>
      simp only [a, b, cycExp, sgn, Bool.false_eq_true, if_false, if_true, ← Complex.exp_neg,
        ← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> ring
  have e₃ : cycExp ((((n * l : ℕ) : ℤ) : ℂ) * ħ / 2) = a := by simp [a]
  have e₄ : cycExp (((-((n * l : ℕ) : ℤ) : ℤ) : ℂ) * ħ / 2) = a⁻¹ := by
    simp only [a, ← cycExp_neg]
    congr 1
    push_cast
    ring
  have e₅ : cycExp ((((n : ℤ) * r : ℤ) : ℂ) * ħ / 2) = b := by simp [b]
  rw [e₁, e₂, e₃, e₄, e₅, div_eq_mul_inv]
  cases σ with
  | true =>
    rw [show a - a⁻¹ = -((1 - a ^ 2) * a⁻¹) by field_simp; ring, inv_neg, mul_inv, inv_inv]
    simp only [sgn, if_true]
    ring
  | false =>
    rw [show a - a⁻¹ = (1 - (a ^ 2)⁻¹) * a by field_simp, mul_inv]
    simp only [sgn, Bool.false_eq_true, if_false]
    ring

variable {π} [FiniteDimensional ℂ R] {P : Bool → I → Finset ℂ} {K : ℕ}

/-- **The logarithm of the step as a series.** -/
theorem RepPair.exists_hasSum_stepVal (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (σ : Bool) :
    ∃ (ℓ : ℕ → π.cartan) (C₀ ρ r : ℝ), 0 ≤ ρ ∧ (∀ k, ‖ℓ k‖ ≤ C₀ * ρ ^ k) ∧ ℓ 0 = 0 ∧ ℓ 1 = 0 ∧
      (∀ z : ℂ, r < ‖z‖ → HasSum (fun k : ℕ => (z ^ k)⁻¹ • ℓ k) (π.stepVal l c σ z)) ∧
      ∀ n : ℕ, -((1 - cycExp (stepShift ħ l σ) ^ n)⁻¹ • periodCoeff ℓ n) =
        π.windowCoeff l c n := by
  classical
  obtain ⟨r, D, hr, ht⟩ := RepPair.exists_log_bound h
  set δ : ℤ → ℂ := fun n => (sgn σ * l + n) * ħ / 2
  set f : I → I → ℤ → ℕ → π.cartan := fun i j n =>
    pairCoeff (δ n) (π.log true i) (π.log false j)
  choose C₁ ρ₁ hρ₁ hb₁ using fun x : I × I × ℤ =>
    exists_norm_pairCoeff_le hr.le (ht true x.1) (ht false x.2.1) (δ x.2.2)
  set T : Finset (I × I × ℤ) :=
    univ.biUnion fun i => univ.biUnion fun j => (c i j).coeff.support.image fun n => (i, j, n)
  have hT : ∀ {i j n}, n ∈ (c i j).coeff.support → (i, j, n) ∈ T := fun {i j n} hn =>
    mem_biUnion.2 ⟨i, mem_univ i, mem_biUnion.2 ⟨j, mem_univ j, mem_image_of_mem _ hn⟩⟩
  set ρ : ℝ := ∑ x ∈ T, ρ₁ x
  set C₂ : ℝ := ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, |((c i j).coeff n : ℝ)| * |C₁ (i, j, n)|
  have hρ : 0 ≤ ρ := sum_nonneg fun x _ => hρ₁ x
  set ℓ : ℕ → π.cartan := fun k =>
    sgn σ • ∑ i, ∑ j, ∑ n ∈ (c i j).coeff.support, ((c i j).coeff n : ℂ) • f i j n k
  refine ⟨ℓ, C₂, ρ, 16 * r + ∑ x ∈ T, 2 * ‖δ x.2.2‖, hρ, fun k => ?_,
    by simp [ℓ, f, pairCoeff], by simp [ℓ, f, pairCoeff], fun z hz => ?_, fun n => ?_⟩
  · rw [norm_smul, show ‖sgn σ‖ = 1 by cases σ <;> simp [sgn], one_mul]
    simp only [C₂, sum_mul]
    refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ =>
      norm_sum_le_of_le _ fun n hn => ?_
    rw [norm_smul, Complex.norm_intCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb₁ (i, j, n) k).trans ?_) (abs_nonneg _)
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hρ₁ _)
      (single_le_sum (fun x _ => hρ₁ x) (hT hn)) k) (pow_nonneg (hρ₁ _) k) (abs_nonneg _)
  · have hpair : ∀ i j, ∀ n ∈ (c i j).coeff.support, HasSum (fun k => (z ^ k)⁻¹ • f i j n k)
        (pairValue (π.log true i) (π.log false j) (z + δ n)) := by
      intro i j n hn
      have := single_le_sum (f := fun x : I × I × ℤ => 2 * ‖δ x.2.2‖) (fun _ _ => by positivity)
        (hT hn)
      have h0 : 0 ≤ ∑ x ∈ T, 2 * ‖δ x.2.2‖ := sum_nonneg fun _ _ => by positivity
      have hz₁ : 16 * r < ‖z‖ := by linarith
      have hz₂ : 2 * ‖δ n‖ < ‖z‖ := by linarith
      refine (hasSum_nat_add_iff' 1).1 ?_
      have h1 := hasSum_pairCoeff hr.le (ht true i) (ht false j) hz₁ hz₂
      simpa [f, pairCoeff] using h1
    have hsum := (hasSum_sum fun i (_ : i ∈ univ) => hasSum_sum fun j (_ : j ∈ univ) =>
      hasSum_sum fun n hn => (hpair i j n hn).const_smul ((c i j).coeff n : ℂ)).const_smul (sgn σ)
    convert hsum using 1
    · funext k
      simp only [ℓ, smul_sum, smul_comm (z ^ k)⁻¹]
    · cases σ with
      | true => simp [RepPair.stepVal, RepPair.stepSum, sgn, δ]
      | false =>
        simp only [RepPair.stepVal, RepPair.stepSum, sgn, δ, Bool.false_eq_true, if_false,
          neg_one_smul]
        refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
          sum_congr rfl fun n _ => ?_)
        congr 2
        ring
  have hfn : ∀ i j n' , HasSum (fun k => periodTerm n k • f i j n' k)
      (Complex.exp (2 * Real.pi * Complex.I * n * δ n') •
        (-(n : ℂ)) • (loopSum (π.log true i) n * loopSum (π.log false j) (-(n : ℂ)))) := by
    intro i j n'
    rw [← periodCoeff_pairCoeff (ht true i) (ht false j) (δ n') n]
    exact (summable_periodTerm_smul (hb₁ (i, j, n')) (hρ₁ _) (by simp [pairCoeff]) n).hasSum
  have hsum : periodCoeff ℓ n = sgn σ • ∑ i, ∑ j, ∑ n' ∈ (c i j).coeff.support,
      ((c i j).coeff n' : ℂ) • (Complex.exp (2 * Real.pi * Complex.I * n * δ n') •
        (-(n : ℂ)) • (loopSum (π.log true i) n * loopSum (π.log false j) (-(n : ℂ)))) := by
    refine HasSum.tsum_eq ?_
    have := (hasSum_sum fun i (_ : i ∈ univ) => hasSum_sum fun j (_ : j ∈ univ) =>
      hasSum_sum fun n' (_ : n' ∈ (c i j).coeff.support) =>
        (hfn i j n').const_smul ((c i j).coeff n' : ℂ)).const_smul (sgn σ)
    refine this.congr_fun fun k => ?_
    simp only [ℓ, smul_sum, smul_comm (periodTerm n k)]
  rw [hsum, RepPair.windowCoeff]
  simp only [RepPair.logSum, smul_sum, ← sum_neg_distrib, smul_smul, sum_div, mul_sum,
    sum_smul, ← neg_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r' _ =>
    congrArg (· • _) ?_
  rw [mul_div_assoc, mul_div_assoc, ← sgn_mul_cycExp_div σ l n r']
  ring

/-- **The expansion of the limit of the windows high up.** -/
theorem RepPair.exists_hasSum_windowLim [DecidableEq I]
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hc : C.IsTCartanInverse l c)
    (hω : 0 < (stepShift ħ l σ).im) :
    ∃ T : ℝ, ∀ s : ℂ, T < s.im → AnalyticAt ℂ (π.windowLim l c σ) s ∧
      HasSum (fun n => cycExp s ^ n •
          (π.windowConst l c * QuantumAffine.expCoeff (π.windowCoeff l c) n))
        (π.windowLim l c σ s) := by
  obtain ⟨ℓ, C₀, ρ, r, hρ, hℓ, h0, h1, hL, hM⟩ :=
    RepPair.exists_hasSum_stepVal (l := l) (c := c) h σ
  obtain ⟨T₁, hT₁⟩ := RepPair.exists_windowLim_eq_exp h hc hω
  set ω := stepShift ħ l σ
  have hF : ∀ {s : ℂ}, max (max r ρ) 0 < s.im →
      HasSum (fun n : ℕ => cycExp s ^ (n + 1) • π.windowCoeff l c (n + 1))
        (-∑' n : ℕ, periodSum (π.stepVal l c σ) (s + n * ω)) := fun {s} hs => by
    simp only [max_lt_iff] at hs
    refine (hasSum_periodSum hω hℓ hρ h0 h1 hL hs.2 hs.1.1 hs.1.2).neg.congr_fun fun n => ?_
    rw [← hM, smul_neg]
    rfl
  -- a geometric bound
  set u₀ : ℂ := ((max (max r ρ) 0 + 1 : ℝ) : ℂ) * Complex.I
  have him : max (max r ρ) 0 < u₀.im := by simp [u₀]
  obtain ⟨B, hB⟩ := (hF him).summable.tendsto_atTop_zero.norm.bddAbove_range
  set D := max B ‖π.windowCoeff l c 0‖
  set τ := ‖cycExp u₀‖⁻¹
  have hb : ∀ m, ‖π.windowCoeff l c m‖ ≤ D * τ ^ m := fun m => by
    rcases m with _ | m
    · simp [D]
    · have h2 : ‖cycExp u₀ ^ (m + 1) • π.windowCoeff l c (m + 1)‖ ≤ B := hB ⟨m, rfl⟩
      rw [norm_smul, norm_pow] at h2
      rw [inv_pow, ← div_eq_mul_inv,
        le_div_iff₀' (pow_pos (norm_pos_iff.2 (cycExp_ne_zero _)) _)]
      exact h2.trans (le_max_left _ _)
  refine ⟨max (max T₁ τ) (max (max r ρ) 0), fun s hs => ?_⟩
  simp only [max_lt_iff] at hs
  obtain ⟨ha, he⟩ := hT₁ s hs.1.1
  refine ⟨ha, ?_⟩
  have hsmall : 2 * τ * ‖cycExp s‖ < 1 := by
    rw [cycExp, norm_exp_two_pi, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    have := Real.add_one_le_exp (2 * Real.pi * s.im)
    nlinarith [Real.two_le_pi, hs.2.2, hs.1.2, inv_nonneg.2 (norm_nonneg (cycExp u₀))]
  rw [he, ← (hF (by simpa only [max_lt_iff] using hs.2)).tsum_eq]
  exact ((hasSum_exp ((norm_nonneg _).trans (le_max_right _ _)) (inv_nonneg.2 (norm_nonneg _))
    hb hsmall).mul_left _).congr_fun fun n => (mul_smul_comm _ _ _).symm

/-- **The limit of the windows as a function of `exp (2πis)`.** -/
theorem RepPair.exists_windowLim_descend [DecidableEq I]
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (hc : C.IsTCartanInverse l c)
    (hω : 0 < (stepShift ħ l σ).im) :
    ∃ F : ℂ → π.cartan, (∀ ζ, MeromorphicAt F ζ) ∧
      (∀ᶠ s in codiscrete ℂ, F (cycExp s) = π.windowLim l c σ s) ∧
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum (fun n => ζ ^ n •
        (π.windowConst l c * QuantumAffine.expCoeff (π.windowCoeff l c) n)) (F ζ) := by
  set G := π.windowLim l c σ
  set S : ℂ → π.cartan := fun s => limUnder (𝓝[≠] s) G
  have hmero : ∀ x, MeromorphicAt G x := RepPair.meromorphicAt_windowLim h hc hω.ne'
  have hcont : ∀ y, AnalyticAt ℂ G y → S y = G y := fun y hy =>
    (hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hSG : ∀ x, ∀ᶠ y in 𝓝[≠] x, S y = G y := fun x =>
    (hmero x).eventually_analyticAt.mono hcont
  have hper : ∀ s, S (s + 1) = S s := fun s => by
    have hmap : Filter.map (fun v : ℂ => v + 1) (𝓝[≠] s) = 𝓝[≠] (s + 1) :=
      (Homeomorph.addRight (1 : ℂ)).map_punctured_nhds_eq s
    change lim (Filter.map G (𝓝[≠] (s + 1))) = lim (Filter.map G (𝓝[≠] s))
    rw [← hmap, Filter.map_map]
    exact congrArg lim (map_congr (eventually_codiscrete_iff.1
      (RepPair.eventually_windowLim_add_one h hc hω.ne') s))
  obtain ⟨T, hT⟩ := RepPair.exists_hasSum_windowLim h hc hω
  obtain ⟨F, hF, hFS, hF0⟩ := exists_descend (S := S) (T := T)
    (fun x => (hmero x).congr ((hSG x).mono fun y hy => hy.symm)) hper
    fun s hs => by rw [hcont s (hT s hs).1]; exact (hT s hs).2
  exact ⟨F, hF, (eventually_codiscrete_iff.2 hSG).mono fun s hs => (hFS s).trans hs, hF0⟩

end Pair

/-! ### Modules -/

section Weights

variable [DecidableEq I] {q : ℂˣ} {V : Type v} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {GV : Type*} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
  [IsScalarTower ℂ (QuantumAffine C q) GV] {P : I → Finset ℂ} {K : ℕ} {g : Bool → I → ℂ}
  {gV : V ≃ₗ[ℂ] GV} (hħ : ∀ r : ℚ, ħ ≠ r)
  (hb : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K)
  (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hg : IsGTLAction (q := q) C ħ g gV)

include hħ hb hP hg

omit [Fintype I] [DecidableEq I] in
/-- The operators of the `k_i`. -/
theorem lsmul_k_eq_moduleAct (i : I) : Algebra.lsmul ℂ ℂ GV (QuantumAffine.k C q 1 i) =
    moduleAct gV (loopPsi (moduleRep C ħ V) P K true i 0 : _) := by
  rw [← QuantumAffine.phi_zero, show (0 : ℤ) = ((1 : ℤˣ) : ℤ) * ((0 : ℕ) : ℤ) by simp,
    lsmul_eq_moduleAct hħ hb hP hg, loopHom_phi]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A weight vector of the Yangian goes to one of the loop algebra, of the same weight. -/
theorem mem_weightSpace_loop {μ : I → ℤ} {v : V}
    (hv : v ∈ Yangian.weightSpace C ħ V (fun i => (μ i : ℂ))) :
    gV v ∈ QuantumAffine.weightSpace C q GV μ := fun i => by
  refine gV.symm.injective (sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_))
  rw [show QuantumAffine.k C q 1 i • gV v =
      Algebra.lsmul ℂ ℂ GV (QuantumAffine.k C q 1 i) (gV v) from rfl,
    lsmul_k_eq_moduleAct hħ hb hP hg, moduleAct_apply,
    gV.symm_apply_apply, gV.symm_apply_apply, map_smul, gV.symm_apply_apply, map_sub, map_smul,
    sub_eq_zero]
  refine (apply_loopPsi_zero (moduleRep C ħ V) P K true i
    (π' := (Matrix.toLinAlgEquiv (Module.finBasis ℂ V)).toAlgHom) (μ := (C.d i : ℂ) * μ i)
    ?_ φ).trans ?_
  · rw [xiSeq, moduleRep]
    simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      Matrix.toLinAlgEquiv_toMatrixAlgEquiv]
    exact (mem_weightSpace_iff C ħ).1 hv i
  · rw [smul_eq_mul, qPow_zpow_eq hg.q_eq, cycExp]
    congr 2
    simp [sgn]
    ring

omit [Fintype I] [DecidableEq I] in
/-- **The weight spaces of the loop module are those of the Yangian module.** -/
theorem weightSpace_loop_eq (μ : I → ℤ) :
    QuantumAffine.weightSpace C q GV μ =
      (Yangian.weightSpace C ħ V (fun i => (μ i : ℂ))).map (gV : V →ₗ[ℂ] GV) := by
  set A : (I → ℤ) → Submodule ℂ GV := fun ν => QuantumAffine.weightSpace C q GV ν
  set B : (I → ℤ) → Submodule ℂ GV :=
    fun ν => (Yangian.weightSpace C ħ V (fun i => (ν i : ℂ))).map (gV : V →ₗ[ℂ] GV)
  have hBA : B ≤ A := fun ν => by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_weightSpace_loop hħ hb hP hg hv
  have htop : ⨆ ν, B ν = ⊤ := by
    simp only [B, ← Submodule.map_iSup, iSup_weightSpace_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 gV.surjective
  set k : I → Module.End ℂ GV := fun i => Algebra.lsmul ℂ ℂ GV (QuantumAffine.k C q 1 i)
  set χ : (I → ℤ) → I → ℂ := fun ν i => ((QuantumAffine.qPow C q i ^ ν i : ℂˣ) : ℂ)
  have hind : iSupIndep A := by
    have hcomm : ∀ i j, Commute (k i) (k j) := fun i j => by
      simp only [k, lsmul_k_eq_moduleAct hħ hb hP hg]
      exact ((Commute.all (loopPsi (moduleRep C ħ V) P K true i 0)
        (loopPsi (moduleRep C ħ V) P K true j 0)).map
          ((moduleAct gV).comp (cartan (moduleRep C ħ V)).val))
    have hχ : Function.Injective χ := fun ν₁ ν₂ e => funext fun i => by
      by_contra hne
      refine qPow_zpow_ne_one (C := C) hg.q_eq hħ i (sub_ne_zero.2 hne) ?_
      rw [zpow_sub, mul_inv_eq_one]
      exact Units.ext (congrFun e i)
    refine ((Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo k fun i j φ =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ).comp hχ).mono fun ν x hx => ?_
    refine (Submodule.mem_iInf _).2 fun i => Module.End.eigenspace_le_maxGenEigenspace ?_
    exact Module.End.mem_eigenspace_iff.2 (hx i)
  refine le_antisymm ?_ (hBA μ)
  have hsplit : B μ ⊔ ⨆ ν, ⨆ _ : ν ≠ μ, B ν = ⊤ := by
    rw [← htop]
    exact (iSup_split_single B μ).symm
  calc A μ = (B μ ⊔ ⨆ ν, ⨆ _ : ν ≠ μ, B ν) ⊓ A μ := by rw [hsplit, top_inf_eq]
    _ = B μ ⊔ (⨆ ν, ⨆ _ : ν ≠ μ, B ν) ⊓ A μ := sup_inf_assoc_of_le _ (hBA μ)
    _ ≤ B μ := sup_le le_rfl (((hind μ).mono_right (iSup₂_mono fun ν _ => hBA ν)).symm.le_bot.trans
        bot_le)

omit [Fintype I] [DecidableEq I] in
/-- The loop module is of type `1`. -/
theorem isTypeOne_loop : QuantumAffine.IsTypeOne C q GV := by
  refine ⟨hg.cHalf_smul, top_unique ?_⟩
  have h : ⨆ ν : I → ℤ,
      (Yangian.weightSpace C ħ V (fun i => (ν i : ℂ))).map (gV : V →ₗ[ℂ] GV) = ⊤ := by
    rw [← Submodule.map_iSup, iSup_weightSpace_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.2 gV.surjective
  rw [← h]
  exact iSup_mono fun ν => (weightSpace_loop_eq hħ hb hP hg ν).ge

omit [Fintype I] [DecidableEq I] in
/-- The loop Cartan elements. -/
theorem lsmul_h_eq_moduleAct (i : I) (n : {r : ℤ // r ≠ 0}) :
    Algebra.lsmul ℂ ℂ GV (QuantumAffine.h C q i n) =
      moduleAct gV (loopH q (moduleRep C ħ V) P K i n : _) := by
  rw [lsmul_eq_moduleAct hħ hb hP hg]
  simp [loopHom, QuantumAffine.h, QuantumAffine.freeH, loopGen]

end Weights

section Modules

variable {q : ℂˣ} {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]
  {GV : Type*} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
  [IsScalarTower ℂ (QuantumAffine C q) GV]
  {GW : Type*} [AddCommGroup GW] [Module ℂ GW] [Module (QuantumAffine C q) GW]
  [IsScalarTower ℂ (QuantumAffine C q) GW]
  {P : Bool → I → Finset ℂ} {K : ℕ} {g : Bool → I → ℂ} {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW}

/-- The map of the Cartan subalgebra of two modules into the operators on their loop modules. -/
def loopPairHom (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW) :
    (RepPair.ofModules C ħ V W).cartan →ₐ[ℂ] Module.End ℂ (GV ⊗[ℂ] GW) :=
  ((TensorProduct.congr gV gW).conjAlgEquiv ℂ).toAlgHom.comp
    ((tensorMatrix V W).symm.toAlgHom.comp (RepPair.ofModules C ħ V W).cartan.val)

omit [Fintype I] [Module (QuantumAffine C q) GV] [IsScalarTower ℂ (QuantumAffine C q) GV]
  [Module (QuantumAffine C q) GW] [IsScalarTower ℂ (QuantumAffine C q) GW] in
/-- Its value. -/
theorem loopPairHom_apply (a : (RepPair.ofModules C ħ V W).cartan) (t : V ⊗[ℂ] W) :
    loopPairHom gV gW a (TensorProduct.congr gV gW t) =
      TensorProduct.congr gV gW ((tensorMatrix V W).symm (a : Matrix _ _ ℂ) t) := by
  simp [loopPairHom]

variable [DecidableEq I] (hħ : ∀ r : ℚ, ħ ≠ r)
  (hbV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) (P true) K)
  (hbW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] Module.End ℂ W) (P false) K)
  (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ))
  (hgV : IsGTLAction (q := q) C ħ g gV) (hgW : IsGTLAction (q := q) C ħ g gW)

include hħ hbV hbW hP in
omit [DecidableEq I] in
/-- The series of the logarithms of the first factor. -/
theorem coe_loopSum_log_true (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (i : I)
    {n : ℤ} (hn : n ≠ 0) :
    ((RepPair.ofModules C ħ V W).logSum true i (n : ℂ) : Matrix _ _ ℂ) =
      tensorLeft (V := V) (W := W) (((QuantumAffine.qPow C q i : ℂ) -
        (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ)) •
          (loopH q (moduleRep C ħ V) (P true) K i n : Matrix _ _ ℂ)) := by
  set π := RepPair.ofModules C ħ V W
  have h1 := π.hasSum_logSum (isPoleBound_ofModules hbV hbW) true i (n : ℂ)
  have h2 := ((isPoleBound_moduleRep hbV).hasSum_loopH (hP true i) hq hħ hn).map
    (tensorLeft (W := W))
    (LinearMap.continuous_of_finiteDimensional (tensorLeft (W := W)).toLinearMap)
  refine h1.unique (h2.congr_fun fun p => ?_)
  simp only [Function.comp_apply, map_smul, π.coe_log, map_logCoeff, map_unitSeries]
  simp only [π, ofModules_rep_true]
  rfl

include hħ hbV hbW hP in
omit [DecidableEq I] in
/-- The series of the logarithms of the second factor. -/
theorem coe_loopSum_log_false (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (i : I)
    {n : ℤ} (hn : n ≠ 0) :
    ((RepPair.ofModules C ħ V W).logSum false i (n : ℂ) : Matrix _ _ ℂ) =
      tensorRight (V := V) (W := W) (((QuantumAffine.qPow C q i : ℂ) -
        (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ)) •
          (loopH q (moduleRep C ħ W) (P false) K i n : Matrix _ _ ℂ)) := by
  set π := RepPair.ofModules C ħ V W
  have h1 := π.hasSum_logSum (isPoleBound_ofModules hbV hbW) false i (n : ℂ)
  have h2 := ((isPoleBound_moduleRep hbW).hasSum_loopH (hP false i) hq hħ hn).map
    (tensorRight (V := V))
    (LinearMap.continuous_of_finiteDimensional (tensorRight (V := V)).toLinearMap)
  refine h1.unique (h2.congr_fun fun p => ?_)
  simp only [Function.comp_apply, map_smul, π.coe_log, map_logCoeff, map_unitSeries]
  simp only [π, ofModules_rep_false]
  rfl

include hħ hbV hbW hP hgV hgW

omit [DecidableEq I] in
/-- **The coefficients of the exponent.** -/
theorem loopPairHom_windowCoeff (m : ℕ) :
    loopPairHom gV gW ((RepPair.ofModules C ħ V W).windowCoeff l c m) =
      QuantumAffine.logRMatrixCoeff C q GV GW l c m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [RepPair.windowCoeff, QuantumAffine.logRMatrixCoeff]
  refine TensorProduct.ext' fun a b => ?_
  obtain ⟨v, rfl⟩ := gV.surjective a
  obtain ⟨w, rfl⟩ := gW.surjective b
  rw [← TensorProduct.congr_tmul gV gW, loopPairHom_apply, QuantumAffine.logRMatrixCoeff,
    dif_neg hm.ne', RepPair.windowCoeff]
  simp only [NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul,
    Subalgebra.coe_mul, map_neg, map_sum, map_smul, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  rw [show ((m : ℂ)) = ((m : ℤ) : ℂ) by simp, show -(((m : ℤ) : ℂ)) = ((-(m : ℤ) : ℤ) : ℂ) by simp,
    coe_loopSum_log_true hħ hbV hbW hP hgV.q_eq i hm0,
    coe_loopSum_log_false hħ hbV hbW hP hgV.q_eq j (neg_ne_zero.2 hm0), tensorMatrix_symm_mul_apply,
    TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.map_tmul,
    lsmul_h_eq_moduleAct hħ hbV (hP true) hgV, lsmul_h_eq_moduleAct hħ hbW (hP false) hgW,
    moduleAct_apply, moduleAct_apply, gV.symm_apply_apply, gW.symm_apply_apply]
  simp only [map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, ← hgV.q_eq]
  congr 1
  push_cast
  ring_nf

omit hbV hbW hP hgV hgW hħ [DecidableEq I] in
/-- **The constant factor on a pair of weight vectors.** -/
theorem loopPairHom_exp_stepResidue {μ ν : I → ℤ} {v : V}
    (hv : v ∈ Yangian.weightSpace C ħ V (fun i => (μ i : ℂ))) {w : W}
    (hw : w ∈ Yangian.weightSpace C ħ W (fun i => (ν i : ℂ))) :
    loopPairHom gV gW ((RepPair.ofModules C ħ V W).windowConst l c) (gV v ⊗ₜ gW w) =
      Complex.exp (-(Real.pi * Complex.I * ħ) * QuantumAffine.weightForm C l c μ ν) •
        (gV v ⊗ₜ gW w) := by
  set π := RepPair.ofModules C ħ V W
  set τ := (tensorMatrix V W).symm.toAlgHom.comp π.cartan.val
  have hlog : ∀ i, τ (π.log true i 0) (v ⊗ₜ[ℂ] w) =
      (ħ * ((C.d i : ℂ) * μ i)) • (v ⊗ₜ[ℂ] w) := fun i => by
    rw [π.log_zero, map_smul, LinearMap.smul_apply, mul_smul]
    congr 1
    change (tensorMatrix V W).symm (π.xi true i 0 : Matrix _ _ ℂ) (v ⊗ₜ[ℂ] w) = _
    rw [π.coe_xi, xiSeq, TensorProduct.smul_tmul', ← (mem_weightSpace_iff C ħ).1 hv i]
    simp [π, RepPair.ofModules, TensorProduct.liftAux_tmul, xiOp]
  have hlog' : ∀ j, τ (π.log false j 0) (v ⊗ₜ[ℂ] w) =
      (ħ * ((C.d j : ℂ) * ν j)) • (v ⊗ₜ[ℂ] w) := fun j => by
    rw [π.log_zero, map_smul, LinearMap.smul_apply, mul_smul]
    congr 1
    change (tensorMatrix V W).symm (π.xi false j 0 : Matrix _ _ ℂ) (v ⊗ₜ[ℂ] w) = _
    rw [π.coe_xi, xiSeq, ← TensorProduct.tmul_smul, ← (mem_weightSpace_iff C ħ).1 hw j]
    simp [π, RepPair.ofModules, TensorProduct.liftAux_tmul, xiOp]
  have hκ : τ (-((Real.pi * Complex.I) • π.stepResidue l c)) (v ⊗ₜ[ℂ] w) =
      (-(Real.pi * Complex.I * ħ) * QuantumAffine.weightForm C l c μ ν) • (v ⊗ₜ[ℂ] w) := by
    rw [RepPair.stepResidue]
    have hs := RepPair.map_stepLog_two (l := l) (c := c) (AlgHom.id ℂ π.cartan)
    simp only [AlgHom.coe_id, id] at hs
    rw [hs]
    simp only [map_smul, map_sum, map_mul, LinearMap.smul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, hlog', hlog, smul_smul, smul_neg, ← neg_smul, ← sum_smul]
    congr 1
    simp only [QuantumAffine.weightForm, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
    rcases eq_or_ne ħ 0 with rfl | hħ0
    · simp
    · field_simp
  have hexp : τ (π.windowConst l c) (v ⊗ₜ[ℂ] w) =
      Complex.exp (-(Real.pi * Complex.I * ħ) * QuantumAffine.weightForm C l c μ ν) •
        (v ⊗ₜ[ℂ] w) := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    exact π.apply_windowConst τ hκ φ
  rw [← TensorProduct.congr_tmul gV gW v w, loopPairHom_apply,
    ← map_smul (TensorProduct.congr gV gW)]
  exact congrArg _ hexp

omit hħ hbV hbW hP hgV hgW in
/-- Off the real axis of `ħ` the parameter is off the unit circle. -/
theorem norm_ne_one_of_stepShift (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hω : 0 < (stepShift ħ l σ).im) : ‖(q : ℂ)‖ ≠ 1 := by
  have him : ħ.im ≠ 0 := fun h0 => by
    refine hω.ne' ?_
    cases σ <;> simp [stepShift, sgn, h0]
  rw [hq, Complex.norm_exp, Ne, Real.exp_eq_one_iff]
  simp [Real.pi_ne_zero, him]

/-- **The loop R-matrix and the limit of the windows.** -/
theorem exists_loopRMatrix (hc : C.IsTCartanInverse l c) (hω : 0 < (stepShift ħ l σ).im) :
    ∃ RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW),
      QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c RU ∧
      ∀ᶠ s in codiscrete ℂ, ∀ x : V ⊗[ℂ] W, windowOp C ħ V W l c σ s x =
        (TensorProduct.congr gV gW).symm (RU (cycExp s) (TensorProduct.congr gV gW x)) := by
  set π := RepPair.ofModules C ħ V W
  obtain ⟨F, hF, hFs, hF0⟩ :=
    RepPair.exists_windowLim_descend (π := π) (isPoleBound_ofModules hbV hbW) hc hω
  set R : ℂ → Module.End ℂ (GV ⊗[ℂ] GW) := fun ζ => loopPairHom gV gW (F ζ)
  have hmero : ∀ (φ : Module.Dual ℂ (GV ⊗[ℂ] GW)) t,
      MeromorphicOn (fun ζ => φ (R ζ t)) Set.univ := fun φ t => by
    have := RepPair.meromorphicOn_linearMap (π := π)
      ((φ ∘ₗ LinearMap.applyₗ t) ∘ₗ (((TensorProduct.congr gV gW).conjAlgEquiv ℂ).toLinearMap ∘ₗ
        (tensorMatrix V W).symm.toLinearMap)) hF
    simpa [R, loopPairHom] using this
  have hexp : ∀ (μ ν : I → ℤ), ∀ a ∈ QuantumAffine.weightSpace C q GV μ,
      ∀ b ∈ QuantumAffine.weightSpace C q GW ν, ∀ φ : Module.Dual ℂ (GV ⊗[ℂ] GW),
      ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), HasSum
        (fun n : ℕ => Complex.exp (-(Real.pi * Complex.I * ħ) *
            QuantumAffine.weightForm C l c μ ν) *
          φ (QuantumAffine.expCoeff (QuantumAffine.logRMatrixCoeff C q GV GW l c) n (a ⊗ₜ b)) *
            ζ ^ n)
        (φ (R ζ (a ⊗ₜ b))) := fun μ ν a ha b hb φ => by
    rw [weightSpace_loop_eq hħ hbV (hP true) hgV] at ha
    rw [weightSpace_loop_eq hħ hbW (hP false) hgW] at hb
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw, rfl⟩ := hb
    set L : π.cartan →ₗ[ℂ] ℂ :=
      (φ ∘ₗ LinearMap.applyₗ (gV v ⊗ₜ[ℂ] gW w)) ∘ₗ (loopPairHom gV gW).toLinearMap
    filter_upwards [hF0] with ζ hζ
    refine (π.hasSum_linearMap L hζ).congr_fun fun n => ?_
    simp only [map_smul, smul_eq_mul]
    rw [mul_comm (ζ ^ n)]
    congr 1
    simp only [L, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe]
    rw [mul_comm (π.windowConst l c), map_mul, Module.End.mul_apply,
      loopPairHom_exp_stepResidue hv hw, map_smul, map_smul, smul_eq_mul,
      QuantumAffine.map_expCoeff]
    simp only [π, loopPairHom_windowCoeff hħ hbV hbW hP hgV hgW]
  have := gV.finiteDimensional
  have := gW.finiteDimensional
  have hq := norm_ne_one_of_stepShift hgV.q_eq hω
  have hV := isTypeOne_loop hħ hbV (hP true) hgV
  have hW := isTypeOne_loop hħ hbW (hP false) hgW
  refine ⟨R, ⟨hgV.q_eq, hq, ⟨gV.finiteDimensional, gW.finiteDimensional⟩, ⟨hV, hW⟩, hc, hmero,
    QuantumAffine.eventually_eq_step_of_expansion hV hW hq hc.1 hmero hexp,
    fun μ ν a ha b hb φ => by
      simpa [QuantumAffine.formalRMatrixCoeff] using hexp μ ν a ha b hb φ⟩,
    hFs.mono fun s hs x => ?_⟩
  simp only [R]
  rw [loopPairHom_apply, LinearEquiv.symm_apply_apply, hs]
  rfl

/-- Two commutative R-matrices of the loop algebra agree off a discrete set. -/
theorem isCommutativeRMatrix_loop_unique {R₁ R₂ : ℂ → Module.End ℂ (GV ⊗[ℂ] GW)}
    (h₁ : QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c R₁)
    (h₂ : QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c R₂) :
    R₁ =ᶠ[codiscrete ℂ] R₂ := by
  have : FiniteDimensional ℂ GV := gV.finiteDimensional
  have : FiniteDimensional ℂ GW := gW.finiteDimensional
  let S : Submodule ℂ (GV ⊗[ℂ] GW) :=
    { carrier := {t | ∀ φ : Module.Dual ℂ (GV ⊗[ℂ] GW),
        ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), φ (R₁ ζ t) = φ (R₂ ζ t)}
      add_mem' := fun {a b} ha hb φ => ((ha φ).and (hb φ)).mono fun ζ h => by
        simp [h.1, h.2]
      zero_mem' := fun φ => Eventually.of_forall fun ζ => by simp
      smul_mem' := fun r t ht φ => (ht φ).mono fun ζ h => by simp [h] }
  have hS : ∀ t, t ∈ S := by
    intro t
    induction t with
    | zero => exact S.zero_mem
    | add a b ha hb => exact S.add_mem ha hb
    | tmul a b =>
      obtain ⟨v, rfl⟩ := gV.surjective a
      obtain ⟨w, rfl⟩ := gW.surjective b
      induction (iSup_weightSpace_eq_top C ħ V ▸ Submodule.mem_top :
          v ∈ ⨆ μ : I → ℤ,
            Yangian.weightSpace C ħ V (fun i => (μ i : ℂ))) using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, TensorProduct.add_tmul]; exact S.add_mem hx hy
      | mem μ v hv =>
        induction (iSup_weightSpace_eq_top C ħ W ▸ Submodule.mem_top :
            w ∈ ⨆ ν : I → ℤ,
              Yangian.weightSpace C ħ W (fun i => (ν i : ℂ))) using Submodule.iSup_induction' with
        | zero => simp
        | add x y _ _ hx hy => rw [map_add, TensorProduct.tmul_add]; exact S.add_mem hx hy
        | mem ν w hw =>
          intro φ
          have e := h₁.hasSum_expansion μ ν _ (mem_weightSpace_loop hħ hbV (hP true) hgV hv) _
            (mem_weightSpace_loop hħ hbW (hP false) hgW hw) φ
          have e' := h₂.hasSum_expansion μ ν _ (mem_weightSpace_loop hħ hbV (hP true) hgV hv) _
            (mem_weightSpace_loop hħ hbW (hP false) hgW hw) φ
          filter_upwards [e, e'] with ζ hζ hζ'
          exact hζ.unique hζ'
  refine eventuallyEq_codiscrete_of_forall_coeff h₁.meromorphic h₂.meromorphic (z₀ := 0) ?_
  set e := Module.finBasis ℂ (GV ⊗[ℂ] GW)
  filter_upwards [eventually_all.2 fun k => eventually_all.2 fun k' => hS (e k) (e.coord k')]
    with ζ hζ
  exact e.ext fun k => e.ext_elem fun k' => hζ k k'

/-- **The commutative R-matrix of two loop modules exists.** -/
theorem exists_isCommutativeRMatrix_loop (hc : C.IsTCartanInverse l c)
    (hω : 0 < (stepShift ħ l σ).im) :
    ∃ RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW),
      QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c RU :=
  (exists_loopRMatrix hħ hbV hbW hP hgV hgW hc hω).imp fun _ h => h.1

/-- **The R-matrix of the Yangian times the twist is the exchanged twist times the R-matrix of the
loop algebra.** -/
theorem eventually_comm_rMatrixOp_eq_loop (hc : C.IsTCartanInverse l c)
    (hω : 0 < (stepShift ħ l σ).im) {RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW)}
    (hRU : QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c RU) :
    ∀ᶠ s in codiscrete ℂ, ∀ x : V ⊗[ℂ] W,
      TensorProduct.comm ℂ V W (rMatrixOp C ħ V W l c σ s (twistOp C ħ V W l c σ s x)) =
        twistOp C ħ W V l c (!σ) (-s) (TensorProduct.comm ℂ V W
          ((TensorProduct.congr gV gW).symm (RU (cycExp s) (TensorProduct.congr gV gW x)))) := by
  obtain ⟨R₀, hR₀, hs₀⟩ := exists_loopRMatrix hħ hbV hbW hP hgV hgW hc hω
  refine (((eventually_comm_rMatrixOp_twistOp (C := C) (V := V) (W := W) (c := c) hω.ne').and
    hs₀).and (tendsto_cycExp_codiscrete.eventually
      (isCommutativeRMatrix_loop_unique hħ hbV hbW hP hgV hgW hRU hR₀))).mono fun s hs x => ?_
  rw [hs.1.1 x, hs.1.2 x, hs.2]

end Modules

end QuantumGroup.GTL
