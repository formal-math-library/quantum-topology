import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Lemmas.Lie.PresentationLift
import Canon.Lemmas.Virasoro.JointSpectrum
import Canon.Lemmas.Virasoro.OscillatorPair
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The free boson with both chiralities: levels, characters, the representation

On the Fock space `ℂ[x₁, x₂, …]` the monomials are eigenvectors of `L 0` with eigenvalue the level
`∑ (i + 1) s i` plus `μ² / 2` (`Virasoro.Oscillator.L_zero_monomial`).  On the tensor product of
two Fock spaces the pairs of monomials form a basis of joint eigenvectors of `L 0 ⊗ 1` and
`1 ⊗ L 0` (`Virasoro.Oscillator.pairBasis`), and two copies of any Lie algebra presented by
generators `L_n`, `C` and relators that the oscillator operators satisfy act on it, the first copy
on the first factor and the second on the second (`Virasoro.Oscillator.pairRep`).

The generating series `∑ x ^ level s` over all monomials converges for `0 ≤ x < 1`
(`Virasoro.Oscillator.summable_pow_level`); sums of exponentials over pairs of monomials factor
into two such series (`Virasoro.Oscillator.tsum_cexp_level`).  Hence a sum over the joint spectrum
of two combinations of `L 0 ⊗ 1`, `1 ⊗ L 0` and the identity, weighted by the dimensions of the
joint generalised eigenspaces and by an exponential, is an exponential times two such series
(`Virasoro.Oscillator.tsum_finrank_maxGenEigenspace_inf_mul_fock`).

Two copies of the Virasoro algebra act on the tensor product of two Fock spaces
(`Virasoro.Oscillator.exists_lieModule_fock_tensor_fock`).
-/

noncomputable section

namespace Virasoro.Oscillator

open MvPolynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The level of a monomial `∏ x_{i+1}^{s i}` of the Fock space: the sum of `(i + 1) s i`. -/
def level (s : ℕ →₀ ℕ) : ℕ := s.sum fun i k => (i + 1) * k

/-- The derivation `D 0` multiplies the variable `X i` of the Fock space by `i + 1`. -/
theorem D_zero_X (i : ℕ) : D 0 (X i : Fock) = ((i : ℂ) + 1) • (X i : Fock) := by
  have h := D_zero_x ((i : ℤ) + 1)
  rw [x_natCast_add_one] at h
  rw [h]
  push_cast
  rfl

/-- The monomials are eigenvectors of the first order part of `L 0`, with the level as
eigenvalue. -/
theorem D_zero_monomial (s : ℕ →₀ ℕ) :
    D 0 (monomial s (1 : ℂ)) = (level s : ℂ) • monomial s (1 : ℂ) := by
  have hD : D 0 = mkDerivation ℂ fun i : ℕ => ((i : ℂ) + 1) • (X i : Fock) := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [D_zero_X, mkDerivation_X]
  rw [hD, mkDerivation_monomial, one_smul, level, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : s i ≠ 0 := Finsupp.mem_support_iff.1 hi
  rw [smul_eq_mul, mul_smul_comm, X, monomial_mul, Finsupp.sub_add_single_one_cancel hi', mul_one,
    smul_monomial, smul_monomial, smul_eq_mul, smul_eq_mul, mul_one]
  congr 1
  push_cast
  ring

/-- The monomials are eigenvectors of `L 0`: the eigenvalue is the level plus `μ² / 2`. -/
theorem L_zero_monomial (μ : ℂ) (s : ℕ →₀ ℕ) :
    L μ 0 (monomial s (1 : ℂ)) = ((level s : ℂ) + μ ^ 2 / 2) • monomial s (1 : ℂ) := by
  rw [L_zero, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, add_smul]
  congr 1
  exact D_zero_monomial s

/-- The basis of the tensor product of two Fock spaces by pairs of monomials. -/
def pairBasis : Module.Basis ((ℕ →₀ ℕ) × (ℕ →₀ ℕ)) ℂ (Fock ⊗[ℂ] Fock) :=
  (basisMonomials ℕ ℂ).tensorProduct (basisMonomials ℕ ℂ)

/-- The vector of `pairBasis` at a pair of exponents is the tensor product of the two monomials with
these exponents. -/
theorem pairBasis_apply (i : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    pairBasis i = monomial i.1 (1 : ℂ) ⊗ₜ[ℂ] monomial i.2 (1 : ℂ) := by
  rw [pairBasis, Module.Basis.tensorProduct_apply']
  rfl

/-- The operator `L_0` of momentum `μ` on the first factor multiplies the vector of `pairBasis` at
`i` by the level of `i.1` plus `μ² / 2`. -/
theorem rTensor_L_zero_pairBasis (μ : ℂ) (i : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    (L μ 0).rTensor Fock (pairBasis i) = ((level i.1 : ℂ) + μ ^ 2 / 2) • pairBasis i := by
  rw [pairBasis_apply, LinearMap.rTensor_tmul, L_zero_monomial, smul_tmul']

/-- The operator `L_0` of momentum `ν` on the second factor multiplies the vector of `pairBasis` at
`i` by the level of `i.2` plus `ν² / 2`. -/
theorem lTensor_L_zero_pairBasis (ν : ℂ) (i : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    (L ν 0).lTensor Fock (pairBasis i) = ((level i.2 : ℂ) + ν ^ 2 / 2) • pairBasis i := by
  rw [pairBasis_apply, LinearMap.lTensor_tmul, L_zero_monomial, tmul_smul]

section Rep

/-- Operators acting on the first factor commute with operators acting on the second. -/
theorem lie_rTensorAlgHom_lTensorAlgHom (a b : Module.End ℂ Fock) :
    ⁅Module.End.rTensorAlgHom ℂ Fock Fock a, Module.End.lTensorAlgHom ℂ Fock Fock b⁆ = 0 := by
  have h : a.rTensor Fock * b.lTensor Fock = b.lTensor Fock * a.rTensor Fock := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  exact sub_eq_zero.2 h

variable (μ ν : ℂ) (s : Set (FreeLieAlgebra ℂ (Option ℤ))) (hs : ∀ y ∈ s, freeRep μ y = 0)
  (hs' : ∀ y ∈ s, freeRep ν y = 0)

/-- The representation of two copies of the Lie algebra with generators `L_n`, `C` and relators
`s` on the tensor product of two Fock spaces: the first copy acts on the first factor with
momentum `μ`, the second copy on the second factor with momentum `ν`. -/
def pairRep :
    (FreeLieAlgebra ℂ (Option ℤ) ⧸ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) s) ×
      (FreeLieAlgebra ℂ (Option ℤ) ⧸ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) s)
        →ₗ⁅ℂ⁆ Module.End ℂ (Fock ⊗[ℂ] Fock) :=
  LieHom.coprodOfLieEqZero
    ((Module.End.rTensorAlgHom ℂ Fock Fock).toLieHom.comp (quotLieSpanLift s (freeRep μ) hs))
    ((Module.End.lTensorAlgHom ℂ Fock Fock).toLieHom.comp (quotLieSpanLift s (freeRep ν) hs'))
    fun x y => lie_rTensorAlgHom_lTensorAlgHom (quotLieSpanLift s (freeRep μ) hs x)
      (quotLieSpanLift s (freeRep ν) hs' y)

/-- An element of the first copy acts through `pairRep` by its operator of momentum `μ` on the first
factor. -/
theorem pairRep_inl (x : FreeLieAlgebra ℂ (Option ℤ)) :
    pairRep μ ν s hs hs' (LieSubmodule.Quotient.mk x, 0) = (freeRep μ x).rTensor Fock := by
  have h : pairRep μ ν s hs hs' (LieSubmodule.Quotient.mk x, 0) = (freeRep μ x).rTensor Fock +
      Module.End.lTensorAlgHom ℂ Fock Fock (quotLieSpanLift s (freeRep ν) hs' 0) := rfl
  rw [h, map_zero, map_zero, add_zero]

/-- An element of the second copy acts through `pairRep` by its operator of momentum `ν` on the
second factor. -/
theorem pairRep_inr (x : FreeLieAlgebra ℂ (Option ℤ)) :
    pairRep μ ν s hs hs' (0, LieSubmodule.Quotient.mk x) = (freeRep ν x).lTensor Fock := by
  have h : pairRep μ ν s hs hs' (0, LieSubmodule.Quotient.mk x) =
      Module.End.rTensorAlgHom ℂ Fock Fock (quotLieSpanLift s (freeRep μ) hs 0) +
        (freeRep ν x).lTensor Fock := rfl
  rw [h, map_zero, map_zero, zero_add]

end Rep

/-! ### The generating series of the levels -/

/-- The level of a monomial is at least `(i + 1) * s i` for each variable `i`. -/
theorem mul_le_level (s : ℕ →₀ ℕ) (i : ℕ) : (i + 1) * s i ≤ level s := by
  by_cases hi : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => (j + 1) * s j) (fun j _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.1 hi, mul_zero]
    exact Nat.zero_le _

/-- The level of a monomial whose variables have indices below `N` is the sum of `(i + 1) * s i`
over `i < N`. -/
theorem level_eq_sum_range (s : ℕ →₀ ℕ) {N : ℕ} (hN : s.support ⊆ Finset.range N) :
    level s = ∑ i ∈ Finset.range N, (i + 1) * s i :=
  Finsupp.sum_of_support_subset s hN _ fun _ _ => mul_zero _

/-- A finite product of finite geometric sums in `x`, `x²`, … is bounded independently of the
number of factors and of their lengths. -/
theorem prod_sum_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N M : ℕ) :
    ∏ i : Fin N, ∑ k ∈ Finset.range M, (x ^ ((i : ℕ) + 1)) ^ k ≤
      Real.exp (x * (1 - x)⁻¹ * (1 - x)⁻¹) := by
  have hx : 0 < 1 - x := by linarith
  have hfac : ∀ i : Fin N, ∑ k ∈ Finset.range M, (x ^ ((i : ℕ) + 1)) ^ k ≤
      Real.exp (x ^ ((i : ℕ) + 1) * (1 - x)⁻¹) := by
    intro i
    have hy0 : 0 ≤ x ^ ((i : ℕ) + 1) := pow_nonneg h0 _
    have hyx : x ^ ((i : ℕ) + 1) ≤ x := by
      calc x ^ ((i : ℕ) + 1) ≤ x ^ 1 := pow_le_pow_of_le_one h0 h1.le (by omega)
        _ = x := pow_one x
    have hy1 : x ^ ((i : ℕ) + 1) < 1 := lt_of_le_of_lt hyx h1
    have hy : 0 < 1 - x ^ ((i : ℕ) + 1) := by linarith
    calc ∑ k ∈ Finset.range M, (x ^ ((i : ℕ) + 1)) ^ k
        ≤ ∑' k : ℕ, (x ^ ((i : ℕ) + 1)) ^ k :=
          (summable_geometric_of_lt_one hy0 hy1).sum_le_tsum _ fun k _ => pow_nonneg hy0 k
      _ = (1 - x ^ ((i : ℕ) + 1))⁻¹ := tsum_geometric_of_lt_one hy0 hy1
      _ ≤ x ^ ((i : ℕ) + 1) * (1 - x)⁻¹ + 1 := by
          rw [inv_eq_one_div, div_le_iff₀ hy]
          have h3 : x ^ ((i : ℕ) + 1) * (1 - x)⁻¹ * (1 - x) = x ^ ((i : ℕ) + 1) := by
            field_simp
          have h4 : 0 ≤ x ^ ((i : ℕ) + 1) * (1 - x)⁻¹ := mul_nonneg hy0 (inv_nonneg.2 hx.le)
          nlinarith
      _ ≤ Real.exp (x ^ ((i : ℕ) + 1) * (1 - x)⁻¹) := Real.add_one_le_exp _
  calc ∏ i : Fin N, ∑ k ∈ Finset.range M, (x ^ ((i : ℕ) + 1)) ^ k
      ≤ ∏ i : Fin N, Real.exp (x ^ ((i : ℕ) + 1) * (1 - x)⁻¹) :=
        Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun k _ =>
          pow_nonneg (pow_nonneg h0 _) k) fun i _ => hfac i
    _ = Real.exp (∑ i : Fin N, x ^ ((i : ℕ) + 1) * (1 - x)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (x * (1 - x)⁻¹ * (1 - x)⁻¹) := by
        rw [Real.exp_le_exp, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hx.le)
        rw [Fin.sum_univ_eq_sum_range (fun i => x ^ (i + 1)) N]
        simp_rw [pow_succ']
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ h0
        calc ∑ i ∈ Finset.range N, x ^ i ≤ ∑' i : ℕ, x ^ i :=
              (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun k _ => pow_nonneg h0 k
          _ = (1 - x)⁻¹ := tsum_geometric_of_lt_one h0 h1

/-- The generating series of the levels converges for `0 ≤ x < 1`. -/
theorem summable_pow_level {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun s : ℕ →₀ ℕ => x ^ level s := by
  refine summable_of_sum_le (c := Real.exp (x * (1 - x)⁻¹ * (1 - x)⁻¹))
    (fun s => pow_nonneg h0 _) fun F => ?_
  set T := ∑ s ∈ F, level s with hT
  have hle : ∀ s ∈ F, level s ≤ T := fun s hs =>
    Finset.single_le_sum (f := level) (fun _ _ => Nat.zero_le _) hs
  have hsupp : ∀ s ∈ F, s.support ⊆ Finset.range (T + 1) := by
    intro s hs i hi
    have h2 := mul_le_level s i
    have h3 : 1 ≤ s i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have h4 := hle s hs
    rw [Finset.mem_range]
    nlinarith
  have hval : ∀ s ∈ F, ∀ i, s i < T + 1 := by
    intro s hs i
    have h2 := mul_le_level s i
    have h4 := hle s hs
    nlinarith
  let φ : (ℕ →₀ ℕ) → Fin (T + 1) → ℕ := fun s i => s i
  have hinj : Set.InjOn φ F := by
    intro s hs s' hs' h
    ext i
    by_cases hi : i < T + 1
    · exact congrFun h ⟨i, hi⟩
    · have e1 : s i = 0 := by
        by_contra hne
        exact hi (Finset.mem_range.1 (hsupp s hs (Finsupp.mem_support_iff.2 hne)))
      have e2 : s' i = 0 := by
        by_contra hne
        exact hi (Finset.mem_range.1 (hsupp s' hs' (Finsupp.mem_support_iff.2 hne)))
      rw [e1, e2]
  have hterm : ∀ s ∈ F, x ^ level s = ∏ i : Fin (T + 1), (x ^ ((i : ℕ) + 1)) ^ φ s i := by
    intro s hs
    rw [level_eq_sum_range s (hsupp s hs), ← Finset.prod_pow_eq_pow_sum,
      Fin.prod_univ_eq_prod_range (fun i => (x ^ (i + 1)) ^ s i) (T + 1)]
    exact Finset.prod_congr rfl fun i _ => pow_mul x _ _
  calc ∑ s ∈ F, x ^ level s
      = ∑ s ∈ F, ∏ i : Fin (T + 1), (x ^ ((i : ℕ) + 1)) ^ φ s i := Finset.sum_congr rfl hterm
    _ = ∑ t ∈ F.image φ, ∏ i : Fin (T + 1), (x ^ ((i : ℕ) + 1)) ^ t i :=
        (Finset.sum_image (f := fun t : Fin (T + 1) → ℕ =>
          ∏ i : Fin (T + 1), (x ^ ((i : ℕ) + 1)) ^ t i) hinj).symm
    _ ≤ ∑ t ∈ Fintype.piFinset fun _ : Fin (T + 1) => Finset.range (T + 1),
          ∏ i : Fin (T + 1), (x ^ ((i : ℕ) + 1)) ^ t i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ =>
          Finset.prod_nonneg fun i _ => pow_nonneg (pow_nonneg h0 _) _
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (hval s hs i)
    _ = ∏ i : Fin (T + 1), ∑ k ∈ Finset.range (T + 1), (x ^ ((i : ℕ) + 1)) ^ k :=
        (Finset.prod_univ_sum (fun _ : Fin (T + 1) => Finset.range (T + 1))
          fun i k => (x ^ ((i : ℕ) + 1)) ^ k).symm
    _ ≤ Real.exp (x * (1 - x)⁻¹ * (1 - x)⁻¹) := prod_sum_pow_le h0 h1 _ _

/-- The generating series of the levels is positive for `0 ≤ x < 1`. -/
theorem tsum_pow_level_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    0 < ∑' s : ℕ →₀ ℕ, x ^ level s :=
  (summable_pow_level h0 h1).tsum_pos (fun s => pow_nonneg h0 _) 0 (by simp [level])

/-- The generating series of the levels at a real `x`, summed in `ℂ`, is the real sum seen in `ℂ`.
-/
theorem tsum_ofReal_pow_level (x : ℝ) :
    ∑' s : ℕ →₀ ℕ, (x : ℂ) ^ level s = ((∑' s : ℕ →₀ ℕ, x ^ level s : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  simp

/-- The generating series of the levels converges absolutely at a complex `z` with `‖z‖ < 1`. -/
theorem summable_norm_pow_level {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun s : ℕ →₀ ℕ => ‖z ^ level s‖ := by
  simp_rw [norm_pow]
  exact summable_pow_level (norm_nonneg z) hz

/-- The exponential of `U * n + W * m + K` is `exp K * (exp U) ^ n * (exp W) ^ m`. -/
theorem cexp_level (U W K : ℂ) (n m : ℕ) :
    Complex.exp (U * n + W * m + K) = Complex.exp K * Complex.exp U ^ n * Complex.exp W ^ m := by
  rw [Complex.exp_add, Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    mul_comm U, mul_comm W]
  ring

/-- Exponentials that are linear in the two levels of a pair of monomials are summable when
both coefficients have negative real part. -/
theorem summable_cexp_level {U W : ℂ} (hU : U.re < 0) (hW : W.re < 0) (K : ℂ) :
    Summable fun i : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) =>
      Complex.exp (U * level i.1 + W * level i.2 + K) := by
  have hU' : ‖Complex.exp U‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hU
  have hW' : ‖Complex.exp W‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hW
  simp_rw [cexp_level]
  refine summable_mul_of_summable_norm
    (f := fun s : ℕ →₀ ℕ => Complex.exp K * Complex.exp U ^ level s)
    (g := fun s : ℕ →₀ ℕ => Complex.exp W ^ level s) ?_ (summable_norm_pow_level hW')
  simp_rw [norm_mul]
  exact (summable_norm_pow_level hU').mul_left _

/-- The sum of exponentials that are linear in the two levels of a pair of monomials is a
product of two generating series of the levels. -/
theorem tsum_cexp_level {U W : ℂ} (hU : U.re < 0) (hW : W.re < 0) (K : ℂ) :
    ∑' i : (ℕ →₀ ℕ) × (ℕ →₀ ℕ), Complex.exp (U * level i.1 + W * level i.2 + K) =
      Complex.exp K * (∑' s : ℕ →₀ ℕ, Complex.exp U ^ level s) *
        ∑' s : ℕ →₀ ℕ, Complex.exp W ^ level s := by
  have hU' : ‖Complex.exp U‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hU
  have hW' : ‖Complex.exp W‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hW
  simp_rw [cexp_level]
  have hf : Summable fun s : ℕ →₀ ℕ => ‖Complex.exp K * Complex.exp U ^ level s‖ := by
    simp_rw [norm_mul]
    exact (summable_norm_pow_level hU').mul_left _
  rw [← tsum_mul_tsum_of_summable_norm hf (summable_norm_pow_level hW'), tsum_mul_left]

/-! ### Sums over the joint spectrum of the zero modes -/

/-- A sum over the joint spectrum of two combinations `F`, `G` of `L 0 ⊗ 1`, `1 ⊗ L 0` and the
identity on the tensor product of two Fock spaces, weighted by the dimensions of the joint
generalised eigenspaces: if the weight at the joint eigenvalue of the pair of monomials of levels
`m`, `n` is `exp (U m + W n + K)` with `Re U < 0` and `Re W < 0`, the sum is `exp K` times the
product of the generating series of the levels at `exp U` and at `exp W`. -/
theorem tsum_finrank_maxGenEigenspace_inf_mul_fock (μ ν : ℂ)
    {F G : Module.End ℂ (Fock ⊗[ℂ] Fock)} {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (hF : F = a₁ • (L μ 0).rTensor Fock + a₂ • (L ν 0).lTensor Fock + a₃ • 1)
    (hG : G = b₁ • (L μ 0).rTensor Fock + b₂ • (L ν 0).lTensor Fock + b₃ • 1)
    (w : ℂ × ℂ → ℂ) {U W : ℂ} (hU : U.re < 0) (hW : W.re < 0) (K : ℂ)
    (hw : ∀ m n : ℕ, w (a₁ * (m + μ ^ 2 / 2) + a₂ * (n + ν ^ 2 / 2) + a₃,
      b₁ * (m + μ ^ 2 / 2) + b₂ * (n + ν ^ 2 / 2) + b₃) = Complex.exp (U * m + W * n + K)) :
    ∑' p : ℂ × ℂ,
        (Module.finrank ℂ ↥(F.maxGenEigenspace p.1 ⊓ G.maxGenEigenspace p.2) : ℂ) * w p =
      Complex.exp K * (∑' s : ℕ →₀ ℕ, Complex.exp U ^ level s) *
        ∑' s : ℕ →₀ ℕ, Complex.exp W ^ level s := by
  have hf : ∀ i, F (pairBasis i) = (a₁ * ((level i.1 : ℂ) + μ ^ 2 / 2) +
      a₂ * ((level i.2 : ℂ) + ν ^ 2 / 2) + a₃) • pairBasis i := by
    intro i
    rw [hF]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      rTensor_L_zero_pairBasis, lTensor_L_zero_pairBasis]
    module
  have hg : ∀ i, G (pairBasis i) = (b₁ * ((level i.1 : ℂ) + μ ^ 2 / 2) +
      b₂ * ((level i.2 : ℂ) + ν ^ 2 / 2) + b₃) • pairBasis i := by
    intro i
    rw [hG]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      rTensor_L_zero_pairBasis, lTensor_L_zero_pairBasis]
    module
  rw [Module.End.tsum_finrank_maxGenEigenspace_inf_mul pairBasis hf hg w
    (by simp_rw [hw]; exact summable_cexp_level hU hW K)]
  simp_rw [hw]
  exact tsum_cexp_level hU hW K

/-- The generating series of the levels at `exp U`, when `U` differs from `-2π` by a multiple
of `2πi`, is the series at the real number `e^{-2π}`. -/
theorem tsum_cexp_pow_level_of_eq {U : ℂ} (k : ℤ)
    (hU : U = -(2 * Real.pi) + k * (2 * Real.pi * Complex.I)) :
    ∑' s : ℕ →₀ ℕ, Complex.exp U ^ level s =
      ((∑' s : ℕ →₀ ℕ, Real.exp (-(2 * Real.pi)) ^ level s : ℝ) : ℂ) := by
  rw [hU, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← tsum_ofReal_pow_level,
    Complex.ofReal_exp]
  push_cast
  rfl

/-- The generating series of the levels at `e^{-2π}` is positive. -/
theorem tsum_exp_neg_two_pi_pow_level_pos :
    0 < ∑' s : ℕ →₀ ℕ, Real.exp (-(2 * Real.pi)) ^ level s :=
  tsum_pow_level_pos (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by have := Real.pi_pos; linarith))

/-- The sum of `tsum_finrank_maxGenEigenspace_inf_mul_fock` when both `U` and `W` differ from
`-2π` by multiples of `2πi`: it is `exp K` times the square of the generating series of the
levels at `e^{-2π}`. -/
theorem tsum_finrank_maxGenEigenspace_inf_mul_fock_of_int (μ ν : ℂ)
    {F G : Module.End ℂ (Fock ⊗[ℂ] Fock)} {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ}
    (hF : F = a₁ • (L μ 0).rTensor Fock + a₂ • (L ν 0).lTensor Fock + a₃ • 1)
    (hG : G = b₁ • (L μ 0).rTensor Fock + b₂ • (L ν 0).lTensor Fock + b₃ • 1)
    (w : ℂ × ℂ → ℂ) (k l : ℤ) (K : ℂ)
    (hw : ∀ m n : ℕ, w (a₁ * (m + μ ^ 2 / 2) + a₂ * (n + ν ^ 2 / 2) + a₃,
      b₁ * (m + μ ^ 2 / 2) + b₂ * (n + ν ^ 2 / 2) + b₃) =
        Complex.exp ((-(2 * Real.pi) + k * (2 * Real.pi * Complex.I)) * m +
          (-(2 * Real.pi) + l * (2 * Real.pi * Complex.I)) * n + K)) :
    ∑' p : ℂ × ℂ,
        (Module.finrank ℂ ↥(F.maxGenEigenspace p.1 ⊓ G.maxGenEigenspace p.2) : ℂ) * w p =
      Complex.exp K * ((∑' s : ℕ →₀ ℕ, Real.exp (-(2 * Real.pi)) ^ level s : ℝ) : ℂ) ^ 2 := by
  have hre : ∀ j : ℤ, (-(2 * Real.pi) + j * (2 * Real.pi * Complex.I) : ℂ).re < 0 := by
    intro j
    have h : (-(2 * Real.pi) + j * (2 * Real.pi * Complex.I) : ℂ).re = -(2 * Real.pi) := by simp
    rw [h]
    have := Real.pi_pos
    linarith
  rw [tsum_finrank_maxGenEigenspace_inf_mul_fock μ ν hF hG w (hre k) (hre l) K hw,
    tsum_cexp_pow_level_of_eq k rfl, tsum_cexp_pow_level_of_eq l rfl]
  ring

/-! ### The action of two copies of the Virasoro algebra -/

/-- The free boson with both chiralities: two copies of the Virasoro algebra act on the tensor
product of two Fock spaces, the first copy on the first factor by the oscillator operators of
momentum `μ`, the second copy on the second factor by those of momentum `ν`, and both central
elements act as the identity. -/
theorem exists_lieModule_fock_tensor_fock (μ ν : ℂ) :
    ∃ (_ : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock))
      (_ : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (Fock ⊗[ℂ] Fock)),
      (∀ (n : ℤ) (v : Fock ⊗[ℂ] Fock),
        ⁅((VirasoroAlgebra.L n, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
          (L μ n).rTensor Fock v) ∧
      (∀ (n : ℤ) (v : Fock ⊗[ℂ] Fock),
        ⁅((0, VirasoroAlgebra.L n) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
          (L ν n).lTensor Fock v) ∧
      (∀ v : Fock ⊗[ℂ] Fock,
        ⁅((VirasoroAlgebra.C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = v) ∧
      ∀ v : Fock ⊗[ℂ] Fock,
        ⁅((0, VirasoroAlgebra.C) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = v := by
  let ρ : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (Fock ⊗[ℂ] Fock) :=
    pairRep μ ν VirasoroAlgebra.relations (freeRep_eq_zero_of_mem μ) (freeRep_eq_zero_of_mem ν)
  refine ⟨LieRingModule.compLieHom (Fock ⊗[ℂ] Fock) ρ, LieModule.compLieHom (Fock ⊗[ℂ] Fock) ρ,
    fun n v => ?_, fun n v => ?_, fun v => ?_, fun v => ?_⟩
  · change ρ (VirasoroAlgebra.L n, 0) v = _
    exact congrArg (fun f : Module.End ℂ (Fock ⊗[ℂ] Fock) => f v)
      ((pairRep_inl μ ν VirasoroAlgebra.relations _ _ (FreeLieAlgebra.of ℂ (some n))).trans
        (by rw [freeRep_some]))
  · change ρ (0, VirasoroAlgebra.L n) v = _
    exact congrArg (fun f : Module.End ℂ (Fock ⊗[ℂ] Fock) => f v)
      ((pairRep_inr μ ν VirasoroAlgebra.relations _ _ (FreeLieAlgebra.of ℂ (some n))).trans
        (by rw [freeRep_some]))
  · have h : ρ (VirasoroAlgebra.C, 0) = 1 :=
      (pairRep_inl μ ν VirasoroAlgebra.relations _ _ (FreeLieAlgebra.of ℂ none)).trans
        (by rw [freeRep_none]; exact LinearMap.rTensor_id _ _)
    change ρ (VirasoroAlgebra.C, 0) v = _
    rw [h, Module.End.one_apply]
  · have h : ρ (0, VirasoroAlgebra.C) = 1 :=
      (pairRep_inr μ ν VirasoroAlgebra.relations _ _ (FreeLieAlgebra.of ℂ none)).trans
        (by rw [freeRep_none]; exact LinearMap.lTensor_id _ _)
    change ρ (0, VirasoroAlgebra.C) v = _
    rw [h, Module.End.one_apply]

end Virasoro.Oscillator
