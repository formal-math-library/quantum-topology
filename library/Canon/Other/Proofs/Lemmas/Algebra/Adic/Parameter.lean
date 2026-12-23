import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Completeness for the parameter of formal power series

A module over `k[[ℏ]]` is `ℏ`-adically complete when it is separated and every series in `ℏ` has a
sum in it. Series with coefficients in an algebra and free modules of finite rank are examples.
-/

open PowerSeries

noncomputable section

namespace Canon

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]

/-- Membership in the `N`-th power of the parameter times the module. -/
theorem mem_parameter_pow_smul_top {N : ℕ} {x : M} :
    x ∈ (Ideal.span {(X : PowerSeries k)} ^ N • ⊤ : Submodule (PowerSeries k) M) ↔
      ∃ y, x = (X : PowerSeries k) ^ N • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

/-- A module with no element but `0` divisible by every power of the parameter, in which every
series in the parameter has a sum, is `ℏ`-adically complete. -/
theorem isAdicComplete_of_separated_of_sums
    (hsep : ∀ x : M, (∀ N : ℕ, ∃ y, x = (X : PowerSeries k) ^ N • y) → x = 0)
    (hsum : ∀ z : ℕ → M, ∃ s, ∀ N, ∃ y,
      s - ∑ n ∈ Finset.range N, (X : PowerSeries k) ^ n • z n = (X : PowerSeries k) ^ N • y) :
    IsAdicComplete (Ideal.span {(X : PowerSeries k)}) M where
  haus' x hx := hsep x fun N ↦ by
    simpa using mem_parameter_pow_smul_top.1 (SModEq.sub_mem.1 (hx N))
  prec' f hf := by
    choose z hz using fun n : ℕ ↦
      mem_parameter_pow_smul_top.1 (SModEq.sub_mem.1 (hf n.le_succ).symm)
    obtain ⟨s, hs⟩ := hsum z
    refine ⟨f 0 + s, fun N ↦ ?_⟩
    obtain ⟨y, hy⟩ := hs N
    refine SModEq.sub_mem.2 (mem_parameter_pow_smul_top.2 ⟨-y, ?_⟩)
    rw [smul_neg, ← hy, ← Finset.sum_congr rfl fun n _ ↦ hz n, Finset.sum_range_sub f]
    abel

/-- Every series in `X` with coefficients in power series has a sum. -/
theorem exists_sum_of_series {A : Type*} [CommRing A] (z : ℕ → PowerSeries A) :
    ∃ s, ∀ N, (X : PowerSeries A) ^ N ∣ s - ∑ n ∈ Finset.range N, X ^ n * z n := by
  refine ⟨mk fun m ↦ ∑ n ∈ Finset.range (m + 1), coeff (m - n) (z n),
    fun N ↦ X_pow_dvd_iff.2 fun m hm ↦ ?_⟩
  simp only [map_sub, map_sum, coeff_mk, coeff_X_pow_mul', sub_eq_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The power series over an algebra over `k` are complete as a module over `k[[ℏ]]`. -/
theorem isAdicComplete_powerSeries (A : Type*) [CommRing A] [Algebra k A] :
    IsAdicComplete (Ideal.span {(X : PowerSeries k)}) (PowerSeries A) := by
  have key : ∀ (N : ℕ) (y : PowerSeries A), (X : PowerSeries k) ^ N • y = X ^ N * y := fun N y ↦ by
    rw [Algebra.smul_def, map_pow]
    congr 2
    rw [PowerSeries.algebraMap_apply'', map_X]
  refine isAdicComplete_of_separated_of_sums (fun x hx ↦ PowerSeries.ext fun m ↦ ?_) fun z ↦ ?_
  · obtain ⟨y, rfl⟩ := hx (m + 1)
    simp [key, coeff_X_pow_mul']
  · obtain ⟨s, hs⟩ := exists_sum_of_series z
    exact ⟨s, fun N ↦ by obtain ⟨y, hy⟩ := hs N; exact ⟨y, by simp only [key, hy]⟩⟩

/-- Free modules of finite rank over `k[[ℏ]]` are complete. -/
theorem isAdicComplete_of_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (PowerSeries k) M) :
    IsAdicComplete (Ideal.span {(X : PowerSeries k)}) M := by
  refine isAdicComplete_of_separated_of_sums
    (fun x hx ↦ b.ext_elem fun σ ↦ PowerSeries.ext fun m ↦ ?_) fun z ↦ ?_
  · obtain ⟨y, rfl⟩ := hx (m + 1)
    simp [coeff_X_pow_mul']
  · choose s hs using fun σ ↦ exists_sum_of_series fun n ↦ b.repr (z n) σ
    refine ⟨∑ σ, s σ • b σ, fun N ↦ ?_⟩
    choose y hy using fun σ ↦ hs σ N
    refine ⟨∑ σ, y σ • b σ, b.ext_elem fun σ ↦ ?_⟩
    have := hy σ
    classical
    simp [b.repr_self, Finsupp.single_apply, this]

end Canon

end
