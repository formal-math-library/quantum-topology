import Canon.Models.QuantumSl2H.Header

noncomputable section

open TensorProduct PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace Completed

section Generic

variable (B : Type*) [Ring B] [Algebra ℚ B]

/-- `B⟦h⟧` as a `ℚ⟦h⟧`-algebra, `ℚ⟦h⟧` acting coefficientwise through `ℚ → B`. -/
abbrev psAlgebra : Algebra ℚ⟦X⟧ B⟦X⟧ :=
  (PowerSeries.map (algebraMap ℚ B)).toAlgebra' fun c x => by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, PowerSeries.coeff_map, Prod.snd_swap, Algebra.commutes]

attribute [local instance] psAlgebra

variable {B}

theorem smul_def' (c : ℚ⟦X⟧) (y : B⟦X⟧) : c • y = PowerSeries.map (algebraMap ℚ B) c * y :=
  rfl

theorem X_pow_smul (n : ℕ) (y : B⟦X⟧) : (X ^ n : ℚ⟦X⟧) • y = X ^ n * y := by
  rw [smul_def', map_pow, map_X]

theorem coeff_smul_C (c : ℚ⟦X⟧) (b : B) (k : ℕ) :
    coeff k (c • C b) = algebraMap ℚ B (coeff k c) * b := by
  rw [smul_def', coeff_mul_C, coeff_map]

/-- `m ∈ hⁿ M` iff `m = hⁿ m'`. -/
theorem mem_pow_smul_top {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] {n : ℕ} {m : M} :
    m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M) ↔ ∃ m', m = (X ^ n : ℚ⟦X⟧) • m' := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

theorem pow_smul_mem {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] {n k : ℕ} (h : n ≤ k)
    (m : M) : (X ^ k : ℚ⟦X⟧) • m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M) := by
  rw [mem_pow_smul_top]
  exact ⟨(X ^ (k - n) : ℚ⟦X⟧) • m, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]⟩

/-- `y ∈ hⁿ B⟦h⟧` iff the coefficients of `y` below `n` vanish. -/
theorem mem_pow_smul_top_iff {n : ℕ} {y : B⟦X⟧} :
    y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧) ↔ ∀ k < n, coeff k y = 0 := by
  rw [mem_pow_smul_top, ← X_pow_dvd_iff]
  simp only [X_pow_smul, Dvd.dvd]

theorem coeff_eq_of_sub_mem {n : ℕ} {y z : B⟦X⟧}
    (h : y - z ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧)) {k : ℕ} (hk : k < n) :
    coeff k y = coeff k z := by
  rw [mem_pow_smul_top_iff] at h
  simpa [sub_eq_zero] using h k hk

/-- `B⟦h⟧` is h-adically complete. -/
theorem isAdicComplete : IsAdicComplete 𝔥 B⟦X⟧ where
  haus' y hy := by
    ext k
    have := hy (k + 1)
    rw [SModEq.zero, mem_pow_smul_top_iff] at this
    simpa using this k (by omega)
  prec' f hf := by
    refine ⟨mk fun k => coeff k (f (k + 1)), fun {n} => ?_⟩
    rw [SModEq.sub_mem, mem_pow_smul_top_iff]
    intro k hk
    have := hf (show k + 1 ≤ n by omega)
    rw [SModEq.sub_mem] at this
    rw [map_sub, coeff_mk, ← coeff_eq_of_sub_mem this (Nat.lt_succ_self k), sub_self]

/-- The truncation `Σ_{k<n} hᵏ j(yₖ)` of `y ∈ B⟦h⟧`, through `j : B → M`. -/
def part {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] (j : B →+ M) (n : ℕ) (y : B⟦X⟧) : M :=
  ∑ k ∈ Finset.range n, (X ^ k : ℚ⟦X⟧) • j (coeff k y)

theorem part_add {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] (j : B →+ M) (n : ℕ)
    (y z : B⟦X⟧) : part j n (y + z) = part j n y + part j n z := by
  simp [part, Finset.sum_add_distrib]

theorem part_congr {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] (j : B →+ M) {n : ℕ}
    {y z : B⟦X⟧} (h : y - z ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧)) :
    part j n y = part j n z :=
  Finset.sum_congr rfl fun k hk => by
    rw [coeff_eq_of_sub_mem h (Finset.mem_range.1 hk)]

theorem part_succ_sub {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] (j : B →+ M) (n : ℕ)
    (y : B⟦X⟧) : part j n y - part j (n + 1) y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M) := by
  rw [part, part, Finset.sum_range_succ, sub_add_cancel_left]
  exact neg_mem (pow_smul_mem le_rfl _)

/-- `Σ_{i,j<n} g i j - Σ_{k<n} Σ_{i+j=k} g i j` is a sum of terms with `i + j ≥ n`. -/
theorem sum_sq_sub_sum_antidiagonal_mem {P : Type*} [AddCommGroup P] (S : AddSubgroup P)
    (g : ℕ → ℕ → P) (n : ℕ) (hg : ∀ i j, n ≤ i + j → g i j ∈ S) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g i j) -
      ∑ k ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, g p.1 p.2 ∈ S := by
  set s := Finset.range n ×ˢ Finset.range n
  have h1 : ∑ k ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, g p.1 p.2 =
      ∑ p ∈ s with p.1 + p.2 < n, g p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter fun p => p.1 + p.2 < n)
      (t := Finset.range n) (g := fun p => p.1 + p.2) (by simp)]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_range] at hk
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, s, Finset.mem_product,
      Finset.mem_range]
    omega
  rw [← Finset.sum_product', h1, ← Finset.sum_filter_add_sum_filter_not s
    (fun p => p.1 + p.2 < n), add_sub_cancel_left]
  exact AddSubgroup.sum_mem _ fun p hp => hg _ _ (by simp at hp; omega)

variable (B) in
/-- An approximation of the `ℚ⟦h⟧`-module `M` by `B⟦h⟧`: a linear `φ : M → B⟦h⟧` and an
additive `j : B → M` with `φ ∘ j = C` and `m ≡ Σ_{k<n} hᵏ j(φ(m)ₖ)` mod `hⁿ`. -/
structure Approx (M : Type*) [AddCommGroup M] [Module ℚ⟦X⟧ M] where
  /-- The comparison map `M → B⟦h⟧`. -/
  toFun : M →ₗ[ℚ⟦X⟧] B⟦X⟧
  /-- The constant terms `B → M`. -/
  incl : B →+ M
  incl_smul : ∀ (q : ℚ) (b : B), incl (q • b) = (C q : ℚ⟦X⟧) • incl b
  toFun_incl : ∀ b, toFun (incl b) = C b
  sub_part_mem : ∀ n m, m - part incl n (toFun m) ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ M)

end Generic

end Completed

end UhSl2
