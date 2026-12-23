import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.LogDerivative
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopPairRMatrix

/-!
# The commutative R-matrix as an infinite product

Gautam and Toledano Laredo define the commutative R-matrix of the quantum loop algebra as `q^(-Ω)`
times the infinite product of the operators `A(q^(2ln) ζ)⁻¹`, `n ≥ 0`, for `|q| < 1`, and of the
operators `A(q^(-2ln) ζ)`, `n ≥ 1`, for `|q| > 1`.  These are the functions for which
`QuantumGroup.QuantumAffine.IsCommutativeRMatrix` holds.

## Main definitions

* `QuantumGroup.QuantumAffine.ContourStep.solutionProduct`: the partial products.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.isCommutativeRMatrix_iff_tendsto_solutionProduct`
-/

noncomputable section

open Filter Topology Finset StatementNotions.MeromorphicTensor
open scoped TensorProduct

namespace QuantumGroup.QuantumAffine.ContourStep

/-- A property that holds off a discrete set holds, off a discrete set, along the sequences that
contract to `0`. -/
theorem eventually_forall_pow_mul {κ : ℂ} (h0 : κ ≠ 0) (h1 : ‖κ‖ < 1) {P : ℂ → Prop}
    (h : ∀ᶠ ζ in codiscrete ℂ, P ζ) : ∀ᶠ ζ in codiscrete ℂ, ∀ n : ℕ, P (κ ^ n * ζ) := by
  refine GTL.eventually_codiscrete_iff.2 fun x => ?_
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (GTL.eventually_codiscrete_iff.1 h 0))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ‖κ‖ ^ N * (‖x‖ + 1) < r := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg κ) h1).mul_const (‖x‖ + 1)
    rw [zero_mul] at this
    exact (this.eventually_lt_const hr).exists
  have h2 : ∀ᶠ y in 𝓝[≠] x, ∀ n ∈ range N, P (κ ^ n * y) :=
    (eventually_all_finset _).2 fun n _ => GTL.eventually_codiscrete_iff.1
      ((GTL.tendsto_codiscrete_of_hasDerivAt (fun ζ => (hasDerivAt_id' ζ).const_mul (κ ^ n))
        fun _ => by simp [h0]).eventually h) x
  have h3 : ∀ᶠ y in 𝓝[≠] x, ‖y‖ < ‖x‖ + 1 := nhdsWithin_le_nhds
    (continuous_norm.continuousAt.eventually_lt_const (lt_add_one _))
  filter_upwards [h2, h3, nhdsNE_le_cofinite x (Set.finite_singleton (0 : ℂ)).compl_mem_cofinite]
    with y h2 h3 hy n
  rcases lt_or_ge n N with hn | hn
  · exact h2 n (mem_range.2 hn)
  · refine hP ?_ (mul_ne_zero (pow_ne_zero n h0) hy)
    rw [dist_zero_right, norm_mul, norm_pow]
    refine lt_of_le_of_lt (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg κ) h1.le hn) h3.le
      (norm_nonneg y) (by positivity)) hN

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

variable (C q V W) in
/-- The partial products of the solution of the `q`-difference equation: of the `A(q^(2ln) ζ)⁻¹`,
`n ≥ 0`, for `|q| < 1`, and otherwise of the `A(q^(-2ln) ζ)`, `n ≥ 1`. -/
def solutionProduct (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (ζ : ℂ) (N : ℕ) :
    Module.End ℂ (V ⊗[ℂ] W) :=
  ((List.range N).map fun n => if ‖(q : ℂ)‖ < 1
    then Ring.inverse (stepOperator C q V W l c ((q : ℂ) ^ (2 * l * n) * ζ))
    else stepOperator C q V W l c (((q : ℂ) ^ (2 * l * (n + 1)))⁻¹ * ζ)).prod

variable [DecidableEq I] {ħ : ℂ} {l : ℕ} {c : I → I → LaurentPolynomial ℤ}
  {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- The value `q^(-Ω)` of the R-matrix at `0` is an invertible operator. -/
theorem exists_tendsto_unit (hR : IsCommutativeRMatrix C q ħ l c R) :
    ∃ Q : (Module.End ℂ (V ⊗[ℂ] W))ˣ, (∀ μ ν, ∀ v ∈ weightSpace C q V μ,
      ∀ w ∈ weightSpace C q W ν, (Q : Module.End ℂ (V ⊗[ℂ] W)) (v ⊗ₜ w) =
        Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) • (v ⊗ₜ w)) ∧
      ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W), Tendsto (fun ζ => φ (R ζ t)) (𝓝[≠] 0)
        (𝓝 (φ ((Q : Module.End ℂ (V ⊗[ℂ] W)) t))) := by
  obtain ⟨hV, hW⟩ := hR.isTypeOne
  set s := fun μ ν => Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν)
  have hs : ∀ μ ν, s μ ν ≠ 0 := fun μ ν => Complex.exp_ne_zero _
  obtain ⟨Q, hQ⟩ := exists_weightOperator hR.norm_ne_one hV hW s
  obtain ⟨Q', hQ'⟩ := exists_weightOperator hR.norm_ne_one hV hW fun μ ν => (s μ ν)⁻¹
  have h1 : Q * Q' = 1 := LinearMap.ext fun t =>
    mem_of_tmul_weightSpace_mem hV hW (LinearMap.eqLocus (Q * Q') 1) (fun μ ν v hv w hw => by
      simp [hQ' μ ν v hv w hw, hQ μ ν v hv w hw, smul_smul, inv_mul_cancel₀ (hs μ ν)]) t
  have h2 : Q' * Q = 1 := LinearMap.ext fun t =>
    mem_of_tmul_weightSpace_mem hV hW (LinearMap.eqLocus (Q' * Q) 1) (fun μ ν v hv w hw => by
      simp [hQ' μ ν v hv w hw, hQ μ ν v hv w hw, smul_smul, mul_inv_cancel₀ (hs μ ν)]) t
  refine ⟨⟨Q, Q', h1, h2⟩, hQ, fun φ => mem_of_tmul_weightSpace_mem hV hW
    { carrier := {t | Tendsto (fun ζ => φ (R ζ t)) (𝓝[≠] 0) (𝓝 (φ (Q t)))}
      add_mem' := fun {x y} hx hy => ?_
      zero_mem' := ?_
      smul_mem' := fun r x hx => ?_ } fun μ ν v hv w hw => ?_⟩
  · simpa only [Set.mem_ofPred_eq, map_add] using Tendsto.add hx hy
  · simp
  · simpa only [Set.mem_ofPred_eq, map_smul] using Tendsto.const_smul hx r
  · change Tendsto _ _ (𝓝 (φ (Q (v ⊗ₜ w))))
    rw [hQ μ ν v hv w hw, map_smul]
    exact hR.tendsto_nhdsNE_zero hv hw φ

section

open scoped Matrix.Norms.Operator

/-- Operators converge as matrices if the coefficients converge. -/
theorem tendsto_toMatrixAlgEquiv {M α m : Type*} [AddCommGroup M] [Module ℂ M] [Fintype m]
    [DecidableEq m] (b : Module.Basis m ℂ M) {f : Filter α} {A : α → Module.End ℂ M}
    {A₀ : Module.End ℂ M}
    (h : ∀ (φ : Module.Dual ℂ M) (t : M), Tendsto (fun x => φ (A x t)) f (𝓝 (φ (A₀ t)))) :
    Tendsto (fun x => LinearMap.toMatrixAlgEquiv b (A x)) f
      (𝓝 (LinearMap.toMatrixAlgEquiv b A₀)) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    simp only [LinearMap.toMatrixAlgEquiv_apply]
    exact h (b.coord i) (b j)

/-- The R-matrix is invertible off a discrete set. -/
theorem eventually_isUnit (hR : IsCommutativeRMatrix C q ħ l c R) :
    ∀ᶠ ζ in codiscrete ℂ, IsUnit (R ζ) := by
  obtain ⟨_, _⟩ := hR.finiteDimensional
  obtain ⟨Q, -, hQ⟩ := exists_tendsto_unit hR
  set b := Module.finBasis ℂ (V ⊗[ℂ] W)
  set θ := LinearMap.toMatrixAlgEquiv b
  have hdet : ∀ ζ, IsUnit (R ζ) ↔ (θ (R ζ)).det ≠ 0 := fun ζ => by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, MulEquiv.isUnit_map θ]
  have hmer : MeromorphicOn (fun ζ => (θ (R ζ)).det) Set.univ := fun x _ =>
    meromorphicAt_det fun i j => (hR.meromorphic (b.coord i) (b j) x trivial).congr
      (.of_forall fun y => (LinearMap.toMatrixAlgEquiv_apply b (R y) i j).symm)
  have hnear : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), IsUnit (R ζ) := by
    have h : ∀ᶠ A in 𝓝 (θ Q), IsUnit A := Units.isOpen.mem_nhds (Q.isUnit.map θ)
    exact ((tendsto_toMatrixAlgEquiv b hQ).eventually h).mono fun ζ hζ =>
      (MulEquiv.isUnit_map θ).1 hζ
  refine GTL.eventually_codiscrete_iff.2 fun x => ?_
  simp only [hdet]
  refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hmer x trivial)).1 fun h => ?_
  have h0 := GTL.eventually_codiscrete_iff.1 (GTL.eventuallyEq_codiscrete_of_meromorphicOn hmer
    (MeromorphicOn.const 0) (meromorphicOrderAt_eq_top_iff.1 h)) 0
  obtain ⟨ζ, h1, h2⟩ := (hnear.and h0).exists
  exact (hdet ζ).1 h1 h2

/-- **The product formula**: `R` is `q^(-Ω)` times the limit of the partial products. -/
theorem eventually_tendsto_solutionProduct (hR : IsCommutativeRMatrix C q ħ l c R) :
    ∀ᶠ ζ in codiscrete ℂ, ∀ μ ν, ∀ v ∈ weightSpace C q V μ, ∀ w ∈ weightSpace C q W ν,
      ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), Tendsto (fun N =>
        Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
          φ (solutionProduct C q V W l c ζ N (v ⊗ₜ w))) atTop (𝓝 (φ (R ζ (v ⊗ₜ w)))) := by
  obtain ⟨_, _⟩ := hR.finiteDimensional
  obtain ⟨Q, hQs, hQ⟩ := exists_tendsto_unit hR
  set κ : ℂ := if ‖(q : ℂ)‖ < 1 then (q : ℂ) ^ (2 * l) else ((q : ℂ) ^ (2 * l))⁻¹ with hκ
  have hκ0 : κ ≠ 0 := by
    rw [hκ]
    split_ifs
    exacts [pow_ne_zero _ q.ne_zero, inv_ne_zero (pow_ne_zero _ q.ne_zero)]
  have hl : 2 * l ≠ 0 := (Nat.mul_pos two_pos hR.isTCartanInverse.1).ne'
  have hκ1 : ‖κ‖ < 1 := by
    rw [hκ]
    split_ifs with h
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) h hl
    · rw [norm_inv, norm_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (lt_of_le_of_ne (not_lt.1 h) hR.norm_ne_one.symm) hl)
  filter_upwards [eventually_forall_pow_mul hκ0 hκ1 (hR.eq_step.and (eventually_isUnit hR)),
    (Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with ζ hζ hζ0
  have hprod : ∀ N, R ζ = solutionProduct C q V W l c ζ N * R (κ ^ N * ζ) := fun N => by
    induction N with
    | zero => simp [solutionProduct]
    | succ N ih =>
      have hstep : R (κ ^ N * ζ) = (if ‖(q : ℂ)‖ < 1
          then Ring.inverse (stepOperator C q V W l c ((q : ℂ) ^ (2 * l * N) * ζ))
          else stepOperator C q V W l c (((q : ℂ) ^ (2 * l * (N + 1)))⁻¹ * ζ)) *
            R (κ ^ (N + 1) * ζ) := by
        split_ifs with h
        · rw [if_pos h] at hκ
          have h1 := (hζ N).1
          rw [← hκ, ← mul_assoc, ← pow_succ'] at h1
          rw [pow_mul, ← hκ, h1, Ring.inverse_mul_cancel_left]
          obtain ⟨u, hu⟩ := (hζ N).2
          rw [← Units.isUnit_mul_units _ u, hu, ← h1]
          exact (hζ (N + 1)).2
        · rw [if_neg h] at hκ
          have h1 := (hζ (N + 1)).1
          rw [pow_succ', hκ, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ q.ne_zero), ← hκ,
            ← mul_assoc, ← pow_succ'] at h1
          rw [h1, pow_mul, ← inv_pow, ← hκ]
      rw [ih.trans (congrArg _ hstep), ← mul_assoc]
      congr 1
      simp [solutionProduct, List.range_succ]
  set b := Module.finBasis ℂ (V ⊗[ℂ] W)
  set θ := LinearMap.toMatrixAlgEquiv b
  have hζN : Tendsto (fun N => κ ^ N * ζ) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun N => mul_ne_zero (pow_ne_zero N hκ0) hζ0⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hκ1).mul_const ζ
  have hinv : Tendsto (fun N => θ (solutionProduct C q V W l c ζ N * Q)) atTop (𝓝 (θ (R ζ))) := by
    obtain ⟨u, hu⟩ := Q.isUnit.map θ
    have h1 : Tendsto (fun N => θ (R (κ ^ N * ζ))) atTop (𝓝 (u : Matrix _ _ ℂ)) :=
      hu ▸ (tendsto_toMatrixAlgEquiv b hQ).comp hζN
    have h2 := (((NormedRing.inverse_continuousAt u).tendsto.comp h1).const_mul
      (θ (R ζ))).mul_const (u : Matrix _ _ ℂ)
    rw [Ring.inverse_mul_cancel_right _ _ u.isUnit] at h2
    refine h2.congr fun N => ?_
    rw [Function.comp_apply, hprod N, map_mul, map_mul, hu,
      Ring.mul_inverse_cancel_right _ _ ((hζ N).2.map θ)]
  intro μ ν v hv w hw φ
  set L : Matrix _ _ ℂ →ₗ[ℂ] ℂ := (φ ∘ₗ LinearMap.applyₗ (v ⊗ₜ w)) ∘ₗ θ.symm.toLinearMap
  have hL : ∀ A, L (θ A) = φ (A (v ⊗ₜ w)) := fun A => by simp [L]
  have h := (L.continuous_of_finiteDimensional.tendsto _).comp hinv
  rw [hL] at h
  refine h.congr fun N => ?_
  rw [Function.comp_apply, hL, Module.End.mul_apply, hQs μ ν v hv w hw, map_smul, map_smul,
    smul_eq_mul]

end

/-- **The commutative R-matrices are the infinite products of Gautam and Toledano Laredo**: the
meromorphic functions that are, off a discrete set, `q^(-Ω)` times the product of the
`A(q^(2ln) ζ)⁻¹`, `n ≥ 0`, for `|q| < 1` and of the `A(q^(-2ln) ζ)`, `n ≥ 1`, for `|q| > 1`. -/
theorem isCommutativeRMatrix_iff_tendsto_solutionProduct [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hqħ : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hq : ‖(q : ℂ)‖ ≠ 1) (hV : IsTypeOne C q V) (hW : IsTypeOne C q W)
    (hc : C.IsTCartanInverse l c) : IsCommutativeRMatrix C q ħ l c R ↔
      (∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) t, MeromorphicOn (fun ζ => φ (R ζ t)) Set.univ) ∧
      ∀ᶠ ζ in codiscrete ℂ, ∀ μ ν, ∀ v ∈ weightSpace C q V μ, ∀ w ∈ weightSpace C q W ν,
        ∀ φ : Module.Dual ℂ (V ⊗[ℂ] W), Tendsto (fun N =>
          Complex.exp (-(Real.pi * Complex.I * ħ) * weightForm C l c μ ν) *
            φ (solutionProduct C q V W l c ζ N (v ⊗ₜ w))) atTop (𝓝 (φ (R ζ (v ⊗ₜ w)))) := by
  refine ⟨fun h => ⟨h.meromorphic, eventually_tendsto_solutionProduct h⟩, fun ⟨hmer, h⟩ => ?_⟩
  obtain ⟨R₀, h₀⟩ := exists_isCommutativeRMatrix hqħ hq hV hW hc
  have heq : ∀ᶠ ζ in codiscrete ℂ, R ζ = R₀ ζ := by
    filter_upwards [h, eventually_tendsto_solutionProduct h₀] with ζ h h₀
    refine LinearMap.ext (mem_of_tmul_weightSpace_mem hV hW (LinearMap.eqLocus (R ζ) (R₀ ζ))
      fun μ ν v hv w hw => (Module.finBasis ℂ (V ⊗[ℂ] W)).ext_elem fun i => ?_)
    exact tendsto_nhds_unique (h μ ν v hv w hw ((Module.finBasis ℂ _).coord i))
      (h₀ μ ν v hv w hw ((Module.finBasis ℂ _).coord i))
  exact
    { h₀ with
      meromorphic := hmer
      eq_step := by
        filter_upwards [heq, h₀.eq_step, (GTL.tendsto_codiscrete_of_hasDerivAt
          (fun ζ => (hasDerivAt_id' ζ).const_mul ((q : ℂ) ^ (2 * l)))
            fun _ => by simp).eventually heq] with ζ h1 h2 h3
        rw [h3, h2, h1]
      hasSum_expansion := fun μ ν v hv w hw φ => by
        filter_upwards [h₀.hasSum_expansion μ ν v hv w hw φ, GTL.eventually_codiscrete_iff.1 heq 0]
          with ζ h1 h2
        rwa [h2] }

end QuantumGroup.QuantumAffine.ContourStep
