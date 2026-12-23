import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.Continuation
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.CutLogarithm
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.Moments
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The operator `A(ζ)` as an exponential of contour integrals

Gautam and Toledano Laredo define the coefficient `A(ζ)` of the `q`-difference equation of the
commutative R-matrix by the integrals of `Ψ_i(w)⁻¹ Ψ_i'(w) ⊗ H_j(q^(l+r) ζ w)` along a contour round
the poles of the first module within which the logarithms `H_j` are analytic.  This is the operator
`QuantumGroup.QuantumAffine.stepOperator`.

## Main definitions

* `QuantumGroup.QuantumAffine.ContourStep.contourIntegral γ F`: the integral of a matrix of
  functions.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.toMatrix_stepOperator_eq_exp`
-/

noncomputable section

open Filter Topology Finset Matrix LinearMap Checks.PathResidues
open scoped TensorProduct Kronecker

namespace QuantumGroup.QuantumAffine.ContourStep

variable {ι : Type*} [Fintype ι] {a : ι → ℂ}

/-- The integral of a matrix of functions along closed curves, divided by `2πi`. -/
def contourIntegral {m n : Type*} (γ : ∀ k, Path (a k) (a k)) (F : ℂ → Matrix m n ℂ) :
    Matrix m n ℂ :=
  .of fun s t => (2 * Real.pi * Complex.I)⁻¹ * ∑ k, ∫ᶜ w in γ k, form (fun w => F w s t) w

variable {I : Type*} [Fintype I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The exponents of `A(ζ)` in terms of the logarithms of the Cartan currents. -/
theorem logStepCoeff_eq_sum (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m : ℕ) :
    logStepCoeff C q V W l c m = ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
      ((m : ℂ) * ((q : ℂ) ^ (l + r)) ^ m) •
        TensorProduct.map (logModeOp C q V 1 i m) (logModeOp C q W (-1) j m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [logStepCoeff]
  rw [logStepCoeff, dif_neg hm]
  simp only [logModeOp, dif_neg hm, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    smul_smul, ← sum_neg_distrib, mul_sum, sum_mul, sum_smul, ← neg_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  have hpow : ((q : ℂ) ^ (l + r : ℤ)) ^ m = (q : ℂ) ^ ((m : ℤ) * r) * (q : ℂ) ^ (m * l) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (q : ℂ) (m * l), ← zpow_add₀ q.ne_zero]
    congr 1
    push_cast
    ring
  rw [hpow]
  congr 1
  · simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
    ring
  · simp

/-- They commute on the modules with `c^{1/2} = 1`. -/
theorem commute_logStepCoeff (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (l : ℕ) (c : I → I → LaurentPolynomial ℤ) (m k : ℕ) :
    Commute (logStepCoeff C q V W l c m) (logStepCoeff C q V W l c k) := by
  rw [logStepCoeff_eq_sum, logStepCoeff_eq_sum]
  refine .sum_left _ _ _ fun i _ => .sum_left _ _ _ fun j _ => .sum_left _ _ _ fun r _ =>
    .smul_left (.smul_left (.sum_right _ _ _ fun i' _ => .sum_right _ _ _ fun j' _ =>
      .sum_right _ _ _ fun r' _ => .smul_right (.smul_right ?_ _) _) _) _
  rw [Commute, SemiconjBy, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    (commute_logModeOp hV _ _ _ _ _ _).eq, (commute_logModeOp hW _ _ _ _ _ _).eq]

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (bV : Module.Basis m ℂ V) (bW : Module.Basis n ℂ W)
  (hV : ∀ v : V, cHalf C q 1 • v = v) (hW : ∀ w : W, cHalf C q 1 • w = w) (hq : ‖(q : ℂ)‖ ≠ 1)
  {γ : ∀ k, Path (a k) (a k)} {B : Set ℂ} (hγ : Encloses γ (poleSet C q V) B)

section Field

open scoped Matrix.Norms.Operator

include hV hq hγ

/-- **The moments of the logarithmic derivative** are the modes of the logarithm. -/
theorem sum_curveIntegral_logDeriv_mul_pow (i : I) (s t : m) (k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j, form (fun z => matrixLogDeriv
      (fun w => toMatrix bV bV (psiField C q V i w)) z s t * z ^ k) z =
        -(k * toMatrix bV bV (logModeOp C q V 1 i k) s t) := by
  have : FiniteDimensional ℂ V := bV.finiteDimensional_of_finite
  have hv := qPow_pow_four_ne_one (C := C) hq
  obtain ⟨R, G, hG⟩ := exists_hasSum_logDeriv bV hV (hv i)
  exact sum_curveIntegral_mul_pow hγ (finite_poleSet hV hv).1 subset_rfl
    (fun z hz => (analyticAt_logDeriv hV (hv i) bV hz s t).differentiableAt)
    (fun z _ => meromorphicAt_logDeriv hV (hv i) bV z s t) (G := fun z => G z s t)
    (c := fun k => toMatrix bV bV (logModeOp C q V 1 i k) s t) (fun z hz =>
      ⟨hasDerivAt_entry (hG z hz).1 s t, (hG z hz).2.mapL
        (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ s t))⟩) k

/-- **The expansion of a summand of the exponent at `0`.** -/
theorem eventually_hasSum_contourIntegral {H : ℂ → Matrix n n ℂ} (i j : I) (α : ℂ)
    (hH : ∀ᶠ w in 𝓝 0, HasSum
      (fun r => w ^ (r + 1) • toMatrix bW bW (logModeOp C q W (-1) j (r + 1))) (H w)) :
    ∀ᶠ x in 𝓝 0, HasSum (fun k : ℕ => x ^ k • -(((k : ℂ) * α ^ k) •
        (toMatrix bV bV (logModeOp C q V 1 i k) ⊗ₖ toMatrix bW bW (logModeOp C q W (-1) j k))))
      (contourIntegral γ fun w => matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) w ⊗ₖ
        H (α * x * w)) := by
  have hα : Tendsto (fun u : ℂ => α * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul α).tendsto 0
  have hg : ∀ s t, ∀ᶠ u in 𝓝 (0 : ℂ), HasSum
      (fun k => u ^ k * (α ^ k * toMatrix bW bW (logModeOp C q W (-1) j k) s t)) (H (α * u) s t) :=
    fun s t => (hα.eventually hH).mono fun u hu => by
      refine (hasSum_nat_add_iff' 1).1 ?_
      rw [sum_range_one, show logModeOp C q W (-1) j 0 = 0 from dif_pos rfl, map_zero,
        Matrix.zero_apply, mul_zero, mul_zero, sub_zero]
      refine (hu.mapL (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ s t))).congr_fun
        fun k => ?_
      simp
      ring
  have hent : ∀ s t : m × n, ∀ᶠ x in 𝓝 0, HasSum (fun k : ℕ => (x ^ k • -(((k : ℂ) * α ^ k) •
      (toMatrix bV bV (logModeOp C q V 1 i k) ⊗ₖ toMatrix bW bW (logModeOp C q W (-1) j k)))) s t)
      ((contourIntegral γ fun w =>
        matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) w ⊗ₖ
          H (α * x * w)) s t) := fun s t => by
    have h1 := eventually_all.2 fun k => eventually_hasSum_curveIntegral (hγ.isContour k)
      (f := fun z => matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) z s.1 t.1)
      (fun u => (analyticAt_logDeriv hV (qPow_pow_four_ne_one hq i) bV
        (fun h => hγ.notMem k u (.inl h)) s.1 t.1).continuousAt) (hg s.2 t.2)
    filter_upwards [h1] with x hx
    have h2 := (hasSum_sum fun k (_ : k ∈ univ) => hx k).mul_left (2 * Real.pi * Complex.I)⁻¹
    simp only [contourIntegral, of_apply, kroneckerMap_apply, mul_assoc α x]
    refine h2.congr_fun fun k => ?_
    have h3 := sum_curveIntegral_logDeriv_mul_pow bV hV hq hγ i s.1 t.1 k
    simp only [Matrix.smul_apply, Matrix.neg_apply, kroneckerMap_apply, smul_eq_mul, ← mul_sum]
    linear_combination -(x ^ k * (α ^ k * toMatrix bW bW (logModeOp C q W (-1) j k) s.2 t.2)) * h3
  filter_upwards [eventually_all.2 fun s => eventually_all.2 fun t => hent s t] with x hx
  exact hasSum_of_entries hx

omit [Fintype I] in
/-- A summand of the exponent is analytic in `ζ` if the logarithm is analytic along the curves. -/
theorem analyticAt_contourIntegral {H : ℂ → Matrix n n ℂ} (i : I) {α x : ℂ}
    (hH : ∀ k u s t, AnalyticAt ℂ (fun w => H w s t) (α * x * γ k u)) : AnalyticAt ℂ (fun x =>
      contourIntegral γ fun w => matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) w ⊗ₖ
        H (α * x * w)) x := by
  refine analyticAt_of_entries fun s t => ?_
  simp only [contourIntegral, of_apply, kroneckerMap_apply, mul_assoc α]
  refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun k _ => ?_)
  refine analyticAt_curveIntegral (hγ.isContour k)
    (f := fun z => matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) z s.1 t.1)
    (g := fun w => H (α * w) s.2 t.2) (fun u => (analyticAt_logDeriv hV (qPow_pow_four_ne_one hq i)
      bV (fun h => hγ.notMem k u (.inl h)) s.1 t.1).continuousAt) fun u => ?_
  refine AnalyticAt.comp_of_eq (f := fun w => α * w) (hH k u s.2 t.2)
    (analyticAt_const.fun_mul analyticAt_id) (mul_assoc α x _).symm

end Field

include hV hW hq in
/-- **The operator `A(ζ)` of Gautam and Toledano Laredo**: the exponential of the integrals of
`Ψ_i(w)⁻¹ Ψ_i'(w) ⊗ H_j(q^(l+r) ζ w)`, where `H_j` is the logarithm of `Ψ_{j,0} Ψ_j(w)` on the cut
plane, along any closed curves that enclose the poles of the first module and no point `w` with
`q^(l+r) ζ w` on a cut. -/
theorem toMatrix_stepOperator_eq_exp (l : ℕ) (c : I → I → LaurentPolynomial ℤ)
    {H : I → ℂ → Matrix n n ℂ} (hH : ∀ j, IsLogarithm (slitSet (psiPoles C q W j))
      (fun w => toMatrix bW bW (phiOp C q W 1 j 0 * psiField C q W j w)) (H j))
    {ζ : ℂ} (hζ : ζ ≠ 0) (hγ : Encloses γ (poleSet C q V) {w | ∃ i j, ∃ r ∈ (c i j).coeff.support,
      (q : ℂ) ^ (l + r) * ζ * w ∉ slitSet (psiPoles C q W j)}) :
    toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (stepOperator C q V W l c ζ) =
      NormedSpace.exp (-∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
        contourIntegral γ fun w =>
          matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) w ⊗ₖ
            H j ((q : ℂ) ^ (l + r) * ζ * w)) := by
  have : FiniteDimensional ℂ V := bV.finiteDimensional_of_finite
  have : FiniteDimensional ℂ W := bW.finiteDimensional_of_finite
  have hv := qPow_pow_four_ne_one (C := C) hq
  set T := toMatrixAlgEquiv (bV.tensorProduct bW)
  set N : ℕ → Matrix (m × n) (m × n) ℂ := fun k => T (logStepCoeff C q V W l c k)
  have hexp : ∀ k, T (expCoeff (logStepCoeff C q V W l c) k) = expCoeff N k :=
    map_expCoeff T.toAlgHom _
  have hNsum : ∀ k, N k = ∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
      ((k : ℂ) * ((q : ℂ) ^ (l + r)) ^ k) • (toMatrix bV bV (logModeOp C q V 1 i k) ⊗ₖ
        toMatrix bW bW (logModeOp C q W (-1) j k)) := fun k => by
    simp only [N, logStepCoeff_eq_sum, map_sum, map_smul, ← TensorProduct.toMatrix_map]
    rfl
  set F : ℂ → Matrix (m × n) (m × n) ℂ := fun x =>
    -∑ i, ∑ j, ∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) •
      contourIntegral γ fun w => matrixLogDeriv (fun w => toMatrix bV bV (psiField C q V i w)) w ⊗ₖ
        H j ((q : ℂ) ^ (l + r) * x * w)
  open scoped Matrix.Norms.Operator in
  have hF : ∀ y ∈ segment ℝ 0 ζ, AnalyticAt ℂ F y := fun y hy => by
    refine (Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun r hr => AnalyticAt.fun_const_smul
        (analyticAt_contourIntegral bV hV hq hγ i fun k u => (hH j).analyticAt _ ?_)).fun_neg
    have h1 : (q : ℂ) ^ (l + r) * ζ * γ k u ∈ slitSet (psiPoles C q W j) := by
      by_contra h
      exact hγ.notMem k u (.inr ⟨i, j, r, hr, h⟩)
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hy
    refine Eq.mp (congrArg (· ∈ slitSet (psiPoles C q W j)) ?_)
      (starConvex_slitSet (finite_psiPoles hW (hv j)).2 h1 hs ht hst)
    simp only [smul_zero, zero_add, Complex.real_smul]
    ring
  open scoped Matrix.Norms.Operator in
  have hF0 : ∀ᶠ x in 𝓝 0, HasSum (fun k => x ^ (k + 1) • N (k + 1)) (F x) := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_all_finset (c i j).coeff.support).2 fun r _ =>
        eventually_hasSum_contourIntegral bV bW hV hq hγ i j ((q : ℂ) ^ (l + r))
          ((hH j).eventually_hasSum hW bW hv)] with x hx
    have h : HasSum (fun k => x ^ k • N k) (F x) :=
      (hasSum_sum fun i (_ : i ∈ univ) => hasSum_sum fun j (_ : j ∈ univ) => hasSum_sum fun r hr =>
        (hx i j r hr).const_smul ((c i j).coeff r : ℂ)).neg.congr_fun fun k => by
          simp only [hNsum, smul_sum, smul_neg, sum_neg_distrib, neg_neg, smul_comm (x ^ k)]
    have h' := (hasSum_nat_add_iff' 1).2 h
    rwa [sum_range_one, show N 0 = 0 by simp [N, logStepCoeff], smul_zero, sub_zero] at h'
  open scoped Matrix.Norms.Operator in
  have key := (one_add_value_inv_eq_exp (N := N)
    (fun j k => (commute_logStepCoeff hV hW l c j k).map T) (by
      simp only [← hexp]
      exact (exists_isGeneratingPoly_expCoeff_step hV hW hq l c).imp fun g hg =>
        ⟨hg.1, (GTL.isGeneratingPoly_map_iff (L := T.toLinearMap) T.injective g _).2 hg.2⟩)
    hζ hF hF0).2
  simp only [← hexp] at key
  have h : toMatrix (bV.tensorProduct bW) (bV.tensorProduct bW) (stepOperator C q V W l c ζ) =
      1 + RationalSeries.value (fun k => T (expCoeff (logStepCoeff C q V W l c) (k + 1))) ζ⁻¹ :=
    ((map_add T 1 _).trans (congrArg (· + _) (map_one T))).trans
      (congrArg (1 + ·) (GTL.value_map (L := T.toLinearMap) T.injective _ _).symm)
  exact h.trans key

include hV hW hq in
/-- **There are such curves** when no `q^(l+r) ζ p`, `p` a pole of the first module, is on a cut:
the small circles round the poles. -/
theorem eventually_encloses_poleSet [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (l : ℕ)
    (c : I → I → LaurentPolynomial ℤ) {ζ : ℂ} (hζ : ∀ p ∈ poleSet C q V, ∀ i j,
      ∀ r ∈ (c i j).coeff.support, (q : ℂ) ^ (l + r) * ζ * p ∈ slitSet (psiPoles C q W j)) :
    ∃ A : Finset ℂ, ↑A = poleSet C q V ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Encloses (fun p : A => circlePath (p : ℂ) ε) (poleSet C q V)
        {w | ∃ i j, ∃ r ∈ (c i j).coeff.support,
          (q : ℂ) ^ (l + r) * ζ * w ∉ slitSet (psiPoles C q W j)} := by
  have hv := qPow_pow_four_ne_one (C := C) hq
  obtain ⟨A, hA⟩ := (finite_poleSet hV hv).1.exists_finset_coe
  have e : {w | ∃ i j, ∃ r ∈ (c i j).coeff.support,
      (q : ℂ) ^ (l + r) * ζ * w ∉ slitSet (psiPoles C q W j)} =
        ⋃ i, ⋃ j, ⋃ r ∈ (c i j).coeff.support, (fun w => (q : ℂ) ^ (l + r) * ζ * w) ⁻¹'
          (slitSet (psiPoles C q W j))ᶜ := by
    ext w
    simp
  refine ⟨A, hA, hA ▸ eventually_encloses ?_ (Set.disjoint_left.2 ?_)⟩
  · rw [e]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      (finite_toSet _).isClosed_biUnion fun r _ => ((isOpen_slitSet (finite_psiPoles hW (hv j)).2
        (finite_psiPoles hW (hv j)).1).isClosed_compl).preimage (continuous_const_mul _)
  · rintro p hp ⟨i, j, r, hr, h⟩
    exact h (hζ p (hA ▸ hp) i j r hr)

end QuantumGroup.QuantumAffine.ContourStep
