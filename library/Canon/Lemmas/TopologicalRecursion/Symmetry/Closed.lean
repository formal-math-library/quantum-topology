/-
The one-form given by the recursion for the numbers of the topological recursion is closed.
-/
import Canon.Lemmas.TopologicalRecursion.Symmetry.Quadratic
import Canon.Lemmas.TopologicalRecursion.Symmetry.Residues
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Closedness of the recursion

The numbers of the topological recursion are the derivatives of one polynomial `Ω` in times `x j`
and in `ħ`, if the right-hand sides of their recursion are.  Up to the order to which `Ω` solves the
recursion its right-hand sides have symmetric derivatives.

## Main definition

* `TopologicalRecursion.Symmetry.step`: the right-hand side of the recursion for the derivatives.

## Main result

* `TopologicalRecursion.Symmetry.pderiv_step_sub_mem`: its derivatives are symmetric.
-/

noncomputable section

namespace TopologicalRecursion.Symmetry

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] (c : ι → PowerSeries ℂ) (β : ι × ℕ → ι × ℕ → ℂ)

/-- The right-hand side of the recursion for the derivative of `Ω` in the time `i`.  The variable
`none` is `ħ`, and only the times of index below `M` occur. -/
def step (M : ℕ) (Ω : MvPolynomial (Option (ι × ℕ)) ℂ) (i : ι × ℕ) :
    MvPolynomial (Option (ι × ℕ)) ℂ :=
  C (mode c i (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (i.1, 0) (i.1, 0)))) *
    X none +
  ∑ j ∈ Finset.univ ×ˢ Finset.range M, ∑ l ∈ Finset.univ ×ˢ Finset.range M,
    (C (mode c i (field β j i.1 * field β l i.1)) *
        (X none * pderiv (some j) (pderiv (some l) Ω) + pderiv (some j) Ω * pderiv (some l) Ω) +
      2 * C (mode c i (field β j i.1 * dual l i.1)) * (pderiv (some j) Ω * X (some l)) +
      C (mode c i (dual j i.1 * dual l i.1)) * (X (some j) * X (some l)))

/-- The derivative of `step` at `Ω` in the direction `f`. -/
def stepDeriv (M : ℕ) (Ω : MvPolynomial (Option (ι × ℕ)) ℂ) (i : ι × ℕ)
    (f : MvPolynomial (Option (ι × ℕ)) ℂ) : MvPolynomial (Option (ι × ℕ)) ℂ :=
  linearised (univ ×ˢ range M) (fun j l => mode c i (field β j i.1 * field β l i.1))
    (fun j l => mode c i (field β j i.1 * dual l i.1)) Ω f

/-- The even part at `a` of the one-form given by the derivatives of `Ω` and the times, all with
their values at `v`. -/
def current (M : ℕ) (Ω : MvPolynomial (Option (ι × ℕ)) ℂ) (v : Option (ι × ℕ) → ℂ) (a : ι) :
    LaurentSeries ℂ :=
  ∑ j ∈ univ ×ˢ range M, (HahnSeries.C (eval v (pderiv (some j) Ω)) * field β j a +
    HahnSeries.C (v (some j)) * dual j a)

/-- The series whose residues are the values at `v` of the right-hand sides `step`. -/
def stress (M : ℕ) (Ω : MvPolynomial (Option (ι × ℕ)) ℂ) (v : Option (ι × ℕ) → ℂ) (a : ι) :
    LaurentSeries ℂ :=
  HahnSeries.C (v none) *
      (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (a, 0) (a, 0)) +
        ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
          HahnSeries.C (eval v (pderiv (some j) (pderiv (some l) Ω))) *
            (field β j a * field β l a)) +
    current β M Ω v a * current β M Ω v a

variable {c β} {M₀ M : ℕ} {Ω : MvPolynomial (Option (ι × ℕ)) ℂ}

theorem mode_mul_current (i : ι × ℕ) (v : Option (ι × ℕ) → ℂ) (f : LaurentSeries ℂ) :
    mode c i (f * current β M Ω v i.1) = ∑ l ∈ univ ×ˢ range M,
      (mode c i (f * field β l i.1) * eval v (pderiv (some l) Ω) +
        mode c i (f * dual l i.1) * v (some l)) := by
  rw [current, mul_sum, mode_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_add, mode_add, mul_left_comm, mode_C_mul, mul_left_comm, mode_C_mul, mul_comm,
    mul_comm (v _)]

theorem mode_current_mul_current (i : ι × ℕ) (v : Option (ι × ℕ) → ℂ) :
    mode c i (current β M Ω v i.1 * current β M Ω v i.1) =
      ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
        (mode c i (field β j i.1 * field β l i.1) *
            (eval v (pderiv (some j) Ω) * eval v (pderiv (some l) Ω)) +
          2 * mode c i (field β j i.1 * dual l i.1) *
            (eval v (pderiv (some j) Ω) * v (some l)) +
          mode c i (dual j i.1 * dual l i.1) * (v (some j) * v (some l))) := by
  have h : ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
      mode c i (field β l i.1 * dual j i.1) * (eval v (pderiv (some l) Ω) * v (some j)) =
      ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
        mode c i (field β j i.1 * dual l i.1) * (eval v (pderiv (some j) Ω) * v (some l)) :=
    sum_comm
  have h1 : ∀ j ∈ (univ : Finset ι) ×ˢ range M,
      mode c i (current β M Ω v i.1 * field β j i.1) * eval v (pderiv (some j) Ω) +
        mode c i (current β M Ω v i.1 * dual j i.1) * v (some j) =
      ∑ l ∈ univ ×ˢ range M, (mode c i (field β j i.1 * field β l i.1) *
            (eval v (pderiv (some j) Ω) * eval v (pderiv (some l) Ω)) +
          mode c i (field β j i.1 * dual l i.1) * (eval v (pderiv (some j) Ω) * v (some l)) +
          mode c i (dual j i.1 * dual l i.1) * (v (some j) * v (some l))) +
        ∑ l ∈ univ ×ˢ range M,
          mode c i (field β l i.1 * dual j i.1) * (eval v (pderiv (some l) Ω) * v (some j)) :=
    fun j _ => by
      rw [mul_comm _ (field β j i.1), mul_comm _ (dual j i.1), mode_mul_current, mode_mul_current,
        sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_comm (dual j i.1) (field β l i.1)]
      ring
  rw [mode_mul_current, sum_congr rfl h1, sum_add_distrib, h, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

theorem eval_step (v : Option (ι × ℕ) → ℂ) (i : ι × ℕ) :
    eval v (step c β M Ω i) = mode c i (stress β M Ω v i.1) := by
  rw [stress, mode_add, mode_C_mul, mode_add, mode_sum, mode_current_mul_current, mul_add, mul_sum,
    add_assoc, ← sum_add_distrib, step, map_add, map_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
  · rw [map_mul, eval_C, eval_X, mul_comm]
  · rw [map_sum, mode_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [mode_C_mul]
    simp only [map_add, map_mul, eval_C, eval_X, map_ofNat]
    ring

theorem step_eq_quadratic (i : ι × ℕ) : step c β M Ω i = quadratic (univ ×ˢ range M)
    (mode c i (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (i.1, 0) (i.1, 0))))
    (fun j l => mode c i (field β j i.1 * field β l i.1))
    (fun j l => mode c i (field β j i.1 * dual l i.1))
    (fun j l => mode c i (dual j i.1 * dual l i.1)) Ω :=
  rfl

theorem eval_drift (i j : ι × ℕ) (v : Option (ι × ℕ) → ℂ) :
    eval v (drift (univ ×ˢ range M) (fun j l => mode c i (field β j i.1 * field β l i.1))
      (fun j l => mode c i (field β j i.1 * dual l i.1)) Ω j) =
        mode c i (field β j i.1 * current β M Ω v i.1) := by
  rw [mode_mul_current, drift, map_sum]
  simp only [map_add, map_mul, eval_C, eval_X]

theorem eval_drift_dual (i j : ι × ℕ) (v : Option (ι × ℕ) → ℂ) :
    eval v (drift (univ ×ˢ range M) (fun j l => mode c i (field β l i.1 * dual j i.1))
      (fun j l => mode c i (dual j i.1 * dual l i.1)) Ω j) =
        mode c i (dual j i.1 * current β M Ω v i.1) := by
  rw [mode_mul_current, drift, map_sum]
  simp only [map_add, map_mul, eval_C, eval_X, mul_comm (field β _ i.1)]

/-- The commutator of two steps of the recursion. -/
theorem eval_stepDeriv_sub (v : Option (ι × ℕ) → ℂ) (i k : ι × ℕ) :
    eval v (stepDeriv c β M Ω i (step c β M Ω k) - stepDeriv c β M Ω k (step c β M Ω i)) =
      4 * exchange c β M i k (current β M Ω v i.1) (current β M Ω v k.1) +
        4 * v none * (∑ j ∈ univ ×ˢ range M, ∑ m ∈ univ ×ˢ range M,
          eval v (pderiv (some j) (pderiv (some m) Ω)) *
            exchange c β M i k (field β j i.1) (field β m k.1)) +
        2 * v none * ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
          (mode c i (field β j i.1 * field β l i.1) * mode c k (dual j k.1 * dual l k.1) -
            mode c k (field β j k.1 * field β l k.1) * mode c i (dual j i.1 * dual l i.1)) := by
  classical
  have h : ∑ j ∈ univ ×ˢ range M, ∑ m ∈ univ ×ˢ range M,
      eval v (pderiv (some j) (pderiv (some m) Ω)) * ∑ l ∈ univ ×ˢ range M,
        (mode c i (field β j i.1 * field β l i.1) * mode c k (field β m k.1 * dual l k.1) -
          mode c k (field β j k.1 * field β l k.1) * mode c i (field β m i.1 * dual l i.1)) =
      ∑ j ∈ univ ×ˢ range M, ∑ m ∈ univ ×ˢ range M,
        eval v (pderiv (some j) (pderiv (some m) Ω)) *
          exchange c β M i k (field β j i.1) (field β m k.1) := by
    have h1 : ∑ j ∈ univ ×ˢ range M, ∑ m ∈ univ ×ˢ range M,
        eval v (pderiv (some j) (pderiv (some m) Ω)) * ∑ l ∈ univ ×ˢ range M,
          mode c k (field β j k.1 * field β l k.1) * mode c i (field β m i.1 * dual l i.1) =
        ∑ j ∈ univ ×ˢ range M, ∑ m ∈ univ ×ˢ range M,
          eval v (pderiv (some j) (pderiv (some m) Ω)) * ∑ l ∈ univ ×ˢ range M,
            mode c i (dual l i.1 * field β j i.1) * mode c k (field β l k.1 * field β m k.1) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
      rw [pderiv_pderiv_swap]
      refine congrArg _ (sum_congr rfl fun l _ => ?_)
      rw [mul_comm (dual l i.1), mul_comm (field β l k.1), mul_comm]
    simp only [exchange, sum_sub_distrib, mul_sub, h1]
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => sum_congr rfl fun m _ =>
      congrArg _ (sum_congr rfl fun l _ => ?_)) rfl
    rw [mul_comm (dual l k.1), mul_comm (field β l i.1)]
  rw [step_eq_quadratic, step_eq_quadratic, stepDeriv, stepDeriv, linearised_quadratic_sub
    (fun j l => by rw [mul_comm]) (fun j l => by rw [mul_comm]) (fun j l => by rw [mul_comm])
    fun j l => by rw [mul_comm]]
  simp only [map_add, map_mul, map_sum, map_sub, eval_C, eval_X, eval_drift, eval_drift_dual,
    map_ofNat, h]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ ?_) rfl) rfl
  exact sum_congr rfl fun j _ => congrArg _ (mul_comm _ _)

section

variable (hΩ : ∀ j : ι × ℕ, M₀ ≤ j.2 → pderiv (some j) Ω = 0)
include hΩ

theorem current_mem_orderGE (v : Option (ι × ℕ) → ℂ) (a : ι) :
    current β M Ω v a ∈ orderGE (-M₀) := by
  refine Submodule.sum_mem _ fun j _ => Submodule.add_mem _ ?_
    (C_mul_mem_orderGE _ (orderGE_antitone (by omega) (dual_mem_orderGE j a)))
  rcases le_or_gt M₀ j.2 with h | h
  · rw [hΩ j h, map_zero, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · exact C_mul_mem_orderGE _ (orderGE_antitone (by omega) (field_mem_orderGE j a))

theorem coeff_current (hM : M₀ < M) (v : Option (ι × ℕ) → ℂ) (a : ι) (n : ℕ) :
    (current β M Ω v a).coeff (-n - 1) = (2 * n + 1) * eval v (pderiv (some (a, n)) Ω) := by
  have h1 : ∀ j : ι × ℕ, (HahnSeries.C (eval v (pderiv (some j) Ω)) * field β j a +
      HahnSeries.C (v (some j)) * dual j a).coeff (-n - 1) =
      (field β j a).coeff (-n - 1) * eval v (pderiv (some j) Ω) := fun j => by
    rw [HahnSeries.coeff_add, C_mul_mem_orderGE _ (dual_mem_orderGE j a) _ (by omega), add_zero,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
  rw [current, HahnSeries.coeff_sum, sum_congr rfl fun j _ => h1 j, sum_eq_single (a, n)]
  · rw [field, if_pos rfl, HahnSeries.coeff_add, HahnSeries.coeff_single_same,
      ofPowerSeries_mem_orderGE _ _ (by omega), add_zero]
  · intro j _ hj
    rw [field, HahnSeries.coeff_add, ofPowerSeries_mem_orderGE _ _ (by omega), add_zero]
    split_ifs with h
    · rw [HahnSeries.coeff_single_of_ne fun h' => hj (Prod.ext h (by dsimp only; omega)), zero_mul]
    · rw [HahnSeries.coeff_zero, zero_mul]
  · intro h
    rw [hΩ _ (by simp at h; omega), map_zero, mul_zero]

/-- The coefficients of the times in the derivatives of the right-hand sides. -/
theorem mode_dual_mul_current_sub (hM : M₀ < M) (v : Option (ι × ℕ) → ℂ) (a : ι) {m m' L : ℕ}
    (hm : 0 < m + m') (hL : M₀ ≤ L) :
    mode c (a, m) (dual (a, m') a * current β M Ω v a) -
        mode c (a, m') (dual (a, m) a * current β M Ω v a) =
      -∑ l ∈ range L, structureConstant c a m m' l *
        eval v (pderiv (some (a, l + (m + m' - 1))) Ω) := by
  have h1 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m)
  have h2 : (2 * (m' : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * m')
  rw [mode_dual_mul (a, m), mode_dual_mul (a, m'), show (-(m' : ℤ) - m) = -m - m' by ring,
    ← sub_mul, coeff_ofPowerSeries_mul _ (current_mem_orderGE hΩ v a) (L := L) (by omega), mul_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [show -(m : ℤ) - m' - l = -((l + (m + m' - 1) : ℕ) : ℤ) - 1 by omega, coeff_current hΩ hM,
    structureConstant]
  field_simp
  ring

theorem eval_pderiv_step (hM : M₀ < M) (v : Option (ι × ℕ) → ℂ) (i k : ι × ℕ) :
    eval v (pderiv (some k) (step c β M Ω i)) =
      eval v (stepDeriv c β M Ω i (pderiv (some k) Ω)) +
        2 * mode c i (dual k i.1 * current β M Ω v i.1) := by
  classical
  rw [step_eq_quadratic, pderiv_quadratic (fun j l => by rw [mul_comm]) fun j l => by rw [mul_comm],
    map_add, stepDeriv]
  split_ifs with hk
  · rw [map_mul, eval_drift_dual, map_ofNat]
  · rw [mode_eq_zero (mul_mem_orderGE (dual_mem_orderGE k i.1) (current_mem_orderGE hΩ v i.1))
      (by simp at hk; omega), map_zero, mul_zero]

omit [Fintype ι] in
theorem pderiv_pderiv_eq_zero {j l : ι × ℕ} (h : M₀ ≤ j.2 ∨ M₀ ≤ l.2) :
    pderiv (some j) (pderiv (some l) Ω) = 0 := by
  rcases h with h | h
  · rw [pderiv_pderiv_swap, hΩ j h, map_zero]
  · rw [hΩ l h, map_zero]

theorem stepDeriv_sub_of_ne (hβ : ∀ i j, β i j = β j i) (hM : M₀ < M) {i k : ι × ℕ}
    (h : i.1 ≠ k.1) :
    stepDeriv c β M Ω i (step c β M Ω k) - stepDeriv c β M Ω k (step c β M Ω i) = 0 := by
  refine MvPolynomial.funext fun v => ?_
  rw [eval_stepDeriv_sub, sum_mode_mul_mode_of_ne hβ (by omega) h, exchange_of_ne hβ
    (current_mem_orderGE hΩ v _) (current_mem_orderGE hΩ v _) hM h,
    sum_eq_zero fun j _ => sum_eq_zero fun l _ => ?_]
  · simp
  · by_cases h' : M₀ ≤ j.2 ∨ M₀ ≤ l.2
    · rw [pderiv_pderiv_eq_zero hΩ h', map_zero, zero_mul]
    · rw [exchange_of_ne hβ (orderGE_antitone (by omega) (field_mem_orderGE j _))
        (orderGE_antitone (by omega) (field_mem_orderGE l _)) hM h, mul_zero]

theorem stepDeriv_sub (hβ : ∀ i j, β i j = β j i) (hM : M₀ < M) (a : ι) {m m' : ℕ} (hm : m ≠ m') :
    stepDeriv c β M Ω (a, m) (step c β M Ω (a, m')) -
        stepDeriv c β M Ω (a, m') (step c β M Ω (a, m)) =
      2 * ∑ l ∈ range (2 * M), C (structureConstant c a m m' l) *
        step c β M Ω (a, l + (m + m' - 1)) := by
  refine MvPolynomial.funext fun v => ?_
  have h0 := current_mem_orderGE (β := β) (M := M) hΩ v a
  have h1 := exchange_add_exchange (c := c) (a := a) hβ (by omega : 0 < m + m') h0 h0 hM
    (by omega : 2 * M₀ < 2 * M)
  have h2 := sum_mode_mul_mode (c := c) (β := β) (by omega : 0 < M) (a := a) hm
    (by omega : 1 < 2 * M)
  have h3 : 2 * ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
      eval v (pderiv (some j) (pderiv (some l) Ω)) *
        exchange c β M (a, m) (a, m') (field β j a) (field β l a) =
      ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
        eval v (pderiv (some j) (pderiv (some l) Ω)) *
          bracket c a m m' (2 * M) (field β j a * field β l a) := by
    have h4 : ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
        eval v (pderiv (some j) (pderiv (some l) Ω)) *
          exchange c β M (a, m) (a, m') (field β l a) (field β j a) =
        ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
          eval v (pderiv (some j) (pderiv (some l) Ω)) *
            exchange c β M (a, m) (a, m') (field β j a) (field β l a) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [pderiv_pderiv_swap]
    rw [two_mul]
    nth_rw 2 [← h4]
    simp only [← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    by_cases h : M₀ ≤ j.2 ∨ M₀ ≤ l.2
    · rw [pderiv_pderiv_eq_zero hΩ h, map_zero, zero_mul, zero_mul]
    · rw [exchange_add_exchange hβ (by omega) (orderGE_antitone (by omega) (field_mem_orderGE j a))
        (orderGE_antitone (by omega) (field_mem_orderGE l a)) hM (L := 2 * M) (by omega)]
  have h5 : bracket c a m m' (2 * M) (stress β M Ω v a) = v none * (bracket c a m m' (2 * M)
      (HahnSeries.single (-1) (1 / 4) + HahnSeries.single 0 (β (a, 0) (a, 0))) +
        ∑ j ∈ univ ×ˢ range M, ∑ l ∈ univ ×ˢ range M,
          eval v (pderiv (some j) (pderiv (some l) Ω)) *
            bracket c a m m' (2 * M) (field β j a * field β l a)) +
      bracket c a m m' (2 * M) (current β M Ω v a * current β M Ω v a) := by
    rw [stress, bracket_add, bracket_C_mul, bracket_add]
    simp only [bracket_sum, bracket_C_mul]
  rw [eval_stepDeriv_sub, h2]
  simp only [map_mul, map_sum, eval_C, map_ofNat, eval_step]
  rw [← bracket]
  linear_combination 2 * h1 + 2 * v none * h3 - 2 * h5

end

/-- **The recursion is closed.**  If `Ω` solves the recursion up to elements of `P`, then the
derivatives of its right-hand sides are symmetric up to elements of `P`. -/
theorem pderiv_step_sub_mem (hβ : ∀ i j, β i j = β j i) {M₀ M : ℕ} (hM : M₀ < M)
    {Ω : MvPolynomial (Option (ι × ℕ)) ℂ} (hΩ : ∀ j : ι × ℕ, M₀ ≤ j.2 → pderiv (some j) Ω = 0)
    {P : Submodule ℂ (MvPolynomial (Option (ι × ℕ)) ℂ)}
    (h1 : ∀ f ∈ P, ∀ j l, X none * pderiv (some j) (pderiv (some l) f) ∈ P)
    (h2 : ∀ f ∈ P, ∀ j l, X (some l) * pderiv (some j) f ∈ P)
    (h3 : ∀ f ∈ P, ∀ j l, pderiv (some l) Ω * pderiv (some j) f ∈ P)
    (h : ∀ i, pderiv (some i) Ω - step c β M Ω i ∈ P) (i k : ι × ℕ) :
    pderiv (some k) (step c β M Ω i) - pderiv (some i) (step c β M Ω k) ∈ P := by
  have h4 : ∀ i k, stepDeriv c β M Ω i (pderiv (some k) Ω) - stepDeriv c β M Ω i (step c β M Ω k) ∈
      P := fun i k => by
    rw [stepDeriv, stepDeriv, ← linearised_sub]
    exact linearised_mem (h1 _ (h k)) (h2 _ (h k)) (h3 _ (h k))
  by_cases hik : i.1 = k.1
  · obtain ⟨a, m⟩ := i
    obtain ⟨a', m'⟩ := k
    obtain rfl : a = a' := hik
    rcases eq_or_ne m m' with rfl | hm
    · rw [sub_self]
      exact P.zero_mem
    have h5 : pderiv (some (a, m')) (step c β M Ω (a, m)) -
        pderiv (some (a, m)) (step c β M Ω (a, m')) =
        (stepDeriv c β M Ω (a, m) (pderiv (some (a, m')) Ω) -
          stepDeriv c β M Ω (a, m) (step c β M Ω (a, m'))) -
        (stepDeriv c β M Ω (a, m') (pderiv (some (a, m)) Ω) -
          stepDeriv c β M Ω (a, m') (step c β M Ω (a, m))) -
        2 * ∑ l ∈ range (2 * M), C (structureConstant c a m m' l) *
          (pderiv (some (a, l + (m + m' - 1))) Ω - step c β M Ω (a, l + (m + m' - 1))) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← stepDeriv_sub hΩ hβ hM a hm]
      refine MvPolynomial.funext fun v => ?_
      have h6 := mode_dual_mul_current_sub (c := c) (β := β) hΩ hM v a (by omega : 0 < m + m')
        (by omega : M₀ ≤ 2 * M)
      simp only [map_sub, map_mul, map_sum, eval_C, map_ofNat, eval_pderiv_step hΩ hM]
      linear_combination 2 * h6
    have h7 : ∑ l ∈ range (2 * M), C (structureConstant c a m m' l) *
        (pderiv (some (a, l + (m + m' - 1))) Ω - step c β M Ω (a, l + (m + m' - 1))) ∈ P :=
      P.sum_mem fun l _ => by
        rw [C_mul']
        exact P.smul_mem _ (h _)
    rw [h5, two_mul]
    exact P.sub_mem (P.sub_mem (h4 _ _) (h4 _ _)) (P.add_mem h7 h7)
  · have h5 : pderiv (some k) (step c β M Ω i) - pderiv (some i) (step c β M Ω k) =
        (stepDeriv c β M Ω i (pderiv (some k) Ω) - stepDeriv c β M Ω i (step c β M Ω k)) -
        (stepDeriv c β M Ω k (pderiv (some i) Ω) - stepDeriv c β M Ω k (step c β M Ω i)) := by
      rw [sub_sub_sub_comm, stepDeriv_sub_of_ne hΩ hβ hM hik, sub_zero]
      refine MvPolynomial.funext fun v => ?_
      rw [map_sub, map_sub, eval_pderiv_step hΩ hM, eval_pderiv_step hΩ hM,
        mode_dual_mul_of_ne (Ne.symm hik), mode_dual_mul_of_ne hik, mul_zero, add_zero, add_zero]
    rw [h5]
    exact P.sub_mem (h4 _ _) (h4 _ _)

end TopologicalRecursion.Symmetry
