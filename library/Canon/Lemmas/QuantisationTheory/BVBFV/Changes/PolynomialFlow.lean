/-
Flows of order-raising operators that depend polynomially on a parameter.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Flows of order-raising operators

Functions with values in Laurent series carry an order, twice the power plus a weight of the
argument.  For operators `τ i` that raise the order, at each step only finitely many by less than
that step, the equation `dU/dt = ∑ t ^ i τ i U` is solved by a series in `t` that is a polynomial
at each order.  A family `Ω j` with `(j + 1) Ω (j + 1) = ∑ [τ i, Ω m]` over `i + m = j`, that is
with `dΩ/dt = [τ, Ω]`, is carried by this flow from time zero to time `t`.

## Main definitions

* `QuantisationTheory.BVBFV.flowTerm`: the coefficients of the series in `t`.

## Main results

* `QuantisationTheory.BVBFV.exists_polynomialFlow`: the flow exists.
* `QuantisationTheory.BVBFV.isOrderSum_intertwine`: it carries a family of operators.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open Finset

variable {α : Type*}

/-- The order of every coefficient of `F` is at least `c`. -/
def HasOrderAtLeast (wt : α → ℤ) (c : ℤ) (F : α → LaurentSeries ℂ) : Prop :=
  ∀ l e, 2 * e + wt l < c → (F l).coeff e = 0

/-- `S` is the sum of the family `G`, coefficient by coefficient. -/
def IsOrderSum (G : ℕ → α → LaurentSeries ℂ) (S : α → LaurentSeries ℂ) : Prop :=
  ∀ l e, (Function.support fun k => (G k l).coeff e).Finite ∧
    (S l).coeff e = ∑ᶠ k, (G k l).coeff e

/-- The coefficient of `t ^ k` of the flow of `∑ t ^ i τ i` starting at `F`. -/
def flowTerm (τ : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ) (F : α → LaurentSeries ℂ) :
    ℕ → α → LaurentSeries ℂ
  | 0 => F
  | k + 1 => (HahnSeries.C ((k + 1 : ℂ)⁻¹) : LaurentSeries ℂ) •
      ∑ i : Fin (k + 1), τ i (flowTerm τ F (k - i))
  termination_by k => k
  decreasing_by omega

section Bounds

variable {wt : α → ℤ} {c c' : ℤ} {F G : α → LaurentSeries ℂ}

theorem HasOrderAtLeast.mono (h : HasOrderAtLeast wt c F) (hc : c' ≤ c) :
    HasOrderAtLeast wt c' F :=
  fun l e he => h l e (he.trans_le hc)

theorem hasOrderAtLeast_zero : HasOrderAtLeast wt c (0 : α → LaurentSeries ℂ) :=
  fun _ _ _ => rfl

theorem HasOrderAtLeast.sub (h : HasOrderAtLeast wt c F) (h' : HasOrderAtLeast wt c G) :
    HasOrderAtLeast wt c (F - G) := fun l e he => by
  rw [Pi.sub_apply, HahnSeries.coeff_sub, h l e he, h' l e he, sub_zero]

theorem HasOrderAtLeast.const_smul (h : HasOrderAtLeast wt c F) (a : ℂ) :
    HasOrderAtLeast wt c ((HahnSeries.C a : LaurentSeries ℂ) • F) := fun l e he => by
  rw [Pi.smul_apply, smul_eq_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, h l e he,
    smul_zero]

theorem HasOrderAtLeast.sum {β : Type*} {s : Finset β} {K : β → α → LaurentSeries ℂ}
    (h : ∀ b ∈ s, HasOrderAtLeast wt c (K b)) : HasOrderAtLeast wt c (∑ b ∈ s, K b) :=
  fun l e he => by
    rw [Finset.sum_apply, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun b hb => h b hb l e he

theorem coeff_const_smul (a : ℂ) (F : α → LaurentSeries ℂ) (l : α) (e : ℤ) :
    (((HahnSeries.C a : LaurentSeries ℂ) • F) l).coeff e = a * (F l).coeff e := by
  rw [Pi.smul_apply, smul_eq_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem IsOrderSum.eq {K : ℕ → α → LaurentSeries ℂ} {S S' : α → LaurentSeries ℂ}
    (h : IsOrderSum K S) (h' : IsOrderSum K S') : S = S' := by
  funext l
  ext e
  rw [(h l e).2, (h' l e).2]

theorem IsOrderSum.hasOrderAtLeast {K : ℕ → α → LaurentSeries ℂ} {S : α → LaurentSeries ℂ}
    (h : IsOrderSum K S) (hK : ∀ k, HasOrderAtLeast wt c (K k)) : HasOrderAtLeast wt c S :=
  fun l e he => by
    rw [(h l e).2]
    exact finsum_eq_zero_of_forall_eq_zero fun k => hK k l e he

/-- The remainder of an order sum after finitely many terms has the bound of the tail. -/
theorem IsOrderSum.hasOrderAtLeast_sub_sum {K : ℕ → α → LaurentSeries ℂ}
    {S : α → LaurentSeries ℂ} (h : IsOrderSum K S) {m : ℕ}
    (hK : ∀ k ≥ m, HasOrderAtLeast wt c (K k)) :
    HasOrderAtLeast wt c (S - ∑ k ∈ range m, K k) := fun l e he => by
  rw [Pi.sub_apply, HahnSeries.coeff_sub, (h l e).2, Finset.sum_apply, HahnSeries.coeff_sum,
    finsum_eq_finsetSum_of_support_subset (s := range m) _ fun k hk => ?_, sub_self]
  exact mem_coe.2 (mem_range.2 (not_le.1 fun hm => hk (hK k hm l e he)))

/-- A family of growing order has a sum. -/
theorem exists_isOrderSum {K : ℕ → α → LaurentSeries ℂ}
    (hc : ∀ k, HasOrderAtLeast wt c (K k))
    (hK : ∀ d : ℕ, ∃ m, ∀ k ≥ m, HasOrderAtLeast wt (c + d) (K k)) :
    ∃ S, IsOrderSum K S := by
  have hfin : ∀ l e, (Function.support fun k => (K k l).coeff e).Finite := fun l e => by
    obtain ⟨m, hm⟩ := hK (2 * e + wt l - c + 1).toNat
    refine (range m).finite_toSet.subset fun k hk => ?_
    exact mem_coe.2 (mem_range.2 (not_le.1 fun h => hk (hm k h l e (by omega))))
  have hbdd : ∀ l, BddBelow (Function.support fun e => ∑ᶠ k, (K k l).coeff e) := fun l =>
    ⟨(c - wt l) / 2, fun e he => not_lt.1 fun hlt =>
      he (finsum_eq_zero_of_forall_eq_zero fun k => hc k l e (by omega))⟩
  exact ⟨fun l => HahnSeries.ofSuppBddBelow _ (hbdd l), fun l e => ⟨hfin l e, rfl⟩⟩

end Bounds

/-- Operators on `R` that commute with Laurent series and change the order by at least `r`, only
finitely many by less than any given step. -/
structure IsOrderFamily (wt : α → ℤ) (R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ))
    (r : ℤ) (T : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ) : Prop where
  mem : ∀ i, ∀ F ∈ R, T i F ∈ R
  map_add : ∀ i, ∀ F ∈ R, ∀ G ∈ R, T i (F + G) = T i F + T i G
  map_smul : ∀ i (z : LaurentSeries ℂ), ∀ F ∈ R, T i (z • F) = z • T i F
  shift : ∀ i, ∀ F ∈ R, ∀ c, HasOrderAtLeast wt c F → HasOrderAtLeast wt (c + r) (T i F)
  eventually : ∀ d : ℕ, ∃ m, ∀ i ≥ m, ∀ F ∈ R, ∀ c, HasOrderAtLeast wt c F →
    HasOrderAtLeast wt (c + r + d) (T i F)

section Family

variable {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)} {r : ℤ}
  {T : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ}

theorem IsOrderFamily.map_zero (h : IsOrderFamily wt R r T) (i : ℕ) : T i 0 = 0 := by
  have := h.map_add i 0 R.zero_mem 0 R.zero_mem
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem IsOrderFamily.map_sum (h : IsOrderFamily wt R r T) (i : ℕ) {β : Type*} (s : Finset β)
    {K : β → α → LaurentSeries ℂ} (hK : ∀ b ∈ s, K b ∈ R) :
    T i (∑ b ∈ s, K b) = ∑ b ∈ s, T i (K b) := by
  induction s using Finset.cons_induction with
  | empty => simp [h.map_zero]
  | cons b s hb ih =>
    rw [sum_cons, sum_cons, h.map_add i _ (hK b (mem_cons_self b s)) _
      (R.sum_mem fun x hx => hK x (mem_cons_of_mem hx)), ih fun x hx => hK x (mem_cons_of_mem hx)]

theorem IsOrderFamily.map_sub (h : IsOrderFamily wt R r T) (i : ℕ) {F G : α → LaurentSeries ℂ}
    (hF : F ∈ R) (hG : G ∈ R) : T i (F - G) = T i F - T i G := by
  refine eq_sub_of_add_eq ?_
  rw [← h.map_add i _ (R.sub_mem hF hG) _ hG, sub_add_cancel]

/-- A member of the family reads the sum of a family of growing order term by term, up to each
order. -/
theorem IsOrderFamily.coeff_eq_sum (h : IsOrderFamily wt R r T) (i : ℕ)
    {K : ℕ → α → LaurentSeries ℂ} {S : α → LaurentSeries ℂ} (hS : IsOrderSum K S) (hSR : S ∈ R)
    (hK : ∀ k, K k ∈ R) {m : ℕ} {c : ℤ} (hm : ∀ k ≥ m, HasOrderAtLeast wt c (K k)) (l : α) (e : ℤ)
    (he : 2 * e + wt l < c + r) :
    (T i S l).coeff e = ∑ k ∈ range m, (T i (K k) l).coeff e := by
  have hsum := R.sum_mem (t := range m) fun k _ => hK k
  have h0 := h.shift i _ (R.sub_mem hSR hsum) c (hS.hasOrderAtLeast_sub_sum hm) l e he
  rw [h.map_sub i hSR hsum, h.map_sum i _ fun k _ => hK k, Pi.sub_apply,
    HahnSeries.coeff_sub, sub_eq_zero, Finset.sum_apply, HahnSeries.coeff_sum] at h0
  exact h0

end Family

/-- The antidiagonals of a rectangle outside which `b` vanishes exhaust it. -/
theorem sum_range_antidiagonal {A : Type*} [CommRing A] (f : ℕ → A) (b : ℕ → ℕ → A) {N K : ℕ}
    (hb : ∀ i k, i + k < N + K → (N ≤ i ∨ K ≤ k) → b i k = 0) :
    ∑ j ∈ range (N + K), f j * ∑ i ∈ range (j + 1), b i (j - i) =
      ∑ i ∈ range N, ∑ k ∈ range K, f (i + k) * b i k := by
  have hsigma := Finset.sum_sigma' (range (N + K)) (fun j => range (j + 1))
    fun j i => f j * b i (j - i)
  simp only [← Finset.mul_sum] at hsigma
  rw [hsigma, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hx hne
    dsimp only at hne ⊢
    simp only [mem_sigma, mem_range] at hx
    simp only [mem_product, mem_range] at hne ⊢
    by_contra hcon
    exact hne (by rw [hb i (j - i) (by omega) (by omega), mul_zero])
  · rintro ⟨j, i⟩ hx _ ⟨j', i'⟩ hx' _ heq
    simp only [mem_sigma, mem_range] at hx hx'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, h⟩ := heq
    obtain rfl : j = j' := by omega
    rfl
  · rintro ⟨i, k⟩ hx hne
    simp only [mem_product, mem_range] at hx
    exact ⟨⟨i + k, i⟩, by simp only [mem_sigma, mem_range]; omega,
      by simpa using hne, by simp⟩
  · rintro ⟨j, i⟩ hx _
    simp only [mem_sigma, mem_range] at hx
    dsimp only at hx ⊢
    rw [Nat.add_sub_cancel' (by omega)]

section Flow

variable {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)}
  {τ : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ} {F : α → LaurentSeries ℂ} {c : ℤ}

theorem flowTerm_zero : flowTerm τ F 0 = F := by
  rw [flowTerm]

/-- The recursion of the coefficients. -/
theorem succ_smul_flowTerm (k : ℕ) :
    (HahnSeries.C (k + 1 : ℂ) : LaurentSeries ℂ) • flowTerm τ F (k + 1) =
      ∑ i ∈ range (k + 1), τ i (flowTerm τ F (k - i)) := by
  rw [flowTerm, smul_smul, ← map_mul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero k), map_one,
    one_smul, Fin.sum_univ_eq_sum_range fun i => τ i (flowTerm τ F (k - i))]

variable (hτ : IsOrderFamily wt R 1 τ)
include hτ

theorem flowTerm_mem (hF : F ∈ R) (k : ℕ) : flowTerm τ F k ∈ R := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rwa [flowTerm_zero]
    | k + 1 =>
      rw [flowTerm]
      exact R.smul_mem _ (R.sum_mem fun i _ => hτ.mem _ _ (ih _ (by omega)))

theorem hasOrderAtLeast_flowTerm (hF : F ∈ R) (hc : HasOrderAtLeast wt c F) (k : ℕ) :
    HasOrderAtLeast wt c (flowTerm τ F k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rwa [flowTerm_zero]
    | k + 1 =>
      rw [flowTerm]
      exact (HasOrderAtLeast.sum fun i _ => (hτ.shift _ _ (flowTerm_mem hτ hF _) c
        (ih _ (by omega))).mono (by omega)).const_smul _

/-- The coefficients of high powers of `t` have high order. -/
theorem exists_hasOrderAtLeast_flowTerm (hF : F ∈ R) (hc : HasOrderAtLeast wt c F) (d : ℕ) :
    ∃ m, ∀ k ≥ m, HasOrderAtLeast wt (c + d) (flowTerm τ F k) := by
  induction d with
  | zero => exact ⟨0, fun k _ => by simpa using hasOrderAtLeast_flowTerm hτ hF hc k⟩
  | succ d ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨N, hN⟩ := hτ.eventually d
    refine ⟨N + m + 1, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [flowTerm]
    refine (HasOrderAtLeast.sum fun i _ => ?_).const_smul _
    by_cases hi : N ≤ (i : ℕ)
    · exact (hN _ hi _ (flowTerm_mem hτ hF _) c (hasOrderAtLeast_flowTerm hτ hF hc _)).mono
        (by omega)
    · exact (hτ.shift _ _ (flowTerm_mem hτ hF _) (c + d) (hm _ (by omega))).mono (by omega)

/-- The terms of the series at time `t` have a sum. -/
theorem exists_isOrderSum_flow (hF : F ∈ R) (hc : HasOrderAtLeast wt c F) (t : ℂ) :
    ∃ S, IsOrderSum (fun k => (HahnSeries.C (t ^ k) : LaurentSeries ℂ) • flowTerm τ F k) S :=
  exists_isOrderSum (fun k => (hasOrderAtLeast_flowTerm hτ hF hc k).const_smul _) fun d =>
    (exists_hasOrderAtLeast_flowTerm hτ hF hc d).imp fun _ hm k hk => (hm k hk).const_smul _

end Flow

section Existence

variable {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)}
  {τ : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ}

/-- **The flow of an order-raising polynomial family exists**, on a set of bounded functions that
contains the sums of its families of growing order. -/
theorem exists_polynomialFlow (hτ : IsOrderFamily wt R 1 τ)
    (hR : ∀ F ∈ R, ∃ c, HasOrderAtLeast wt c F)
    (hsum : ∀ (K : ℕ → α → LaurentSeries ℂ) (c : ℤ), (∀ k, K k ∈ R) →
      (∀ k, HasOrderAtLeast wt c (K k)) →
      (∀ d : ℕ, ∃ m, ∀ k ≥ m, HasOrderAtLeast wt (c + d) (K k)) →
      ∀ S, IsOrderSum K S → S ∈ R) :
    ∃ U : ℝ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ, ∀ F ∈ R,
      U 0 F = F ∧ ∀ t : ℝ, U t F ∈ R ∧
        IsOrderSum (fun k => (HahnSeries.C ((t : ℂ) ^ k) : LaurentSeries ℂ) • flowTerm τ F k)
          (U t F) ∧
        ∀ l e, (Function.support fun i => (t : ℂ) ^ i * (τ i (U t F) l).coeff e).Finite ∧
          HasDerivAt (fun s => (U s F l).coeff e)
            (∑ᶠ i, (t : ℂ) ^ i * (τ i (U t F) l).coeff e) t := by
  classical
  let U : ℝ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ := fun t F =>
    if h : ∃ S, IsOrderSum (fun k => (HahnSeries.C ((t : ℂ) ^ k) : LaurentSeries ℂ) •
      flowTerm τ F k) S then h.choose else 0
  refine ⟨U, fun F hF => ?_⟩
  obtain ⟨c, hc⟩ := hR F hF
  have hU : ∀ t : ℝ, IsOrderSum (fun k => (HahnSeries.C ((t : ℂ) ^ k) : LaurentSeries ℂ) •
      flowTerm τ F k) (U t F) := fun t => by
    simp only [U, dif_pos (exists_isOrderSum_flow hτ hF hc (t : ℂ))]
    exact (exists_isOrderSum_flow hτ hF hc (t : ℂ)).choose_spec
  have hmem : ∀ t : ℝ, U t F ∈ R := fun t =>
    hsum _ c (fun k => R.smul_mem _ (flowTerm_mem hτ hF k))
      (fun k => (hasOrderAtLeast_flowTerm hτ hF hc k).const_smul _)
      (fun d => (exists_hasOrderAtLeast_flowTerm hτ hF hc d).imp
        fun _ hm k hk => (hm k hk).const_smul _) _ (hU t)
  refine ⟨?_, fun t => ⟨hmem t, hU t, fun l e => ?_⟩⟩
  · funext l
    ext e
    rw [((hU 0) l e).2, finsum_eq_single _ 0 fun k hk => by simp [zero_pow hk],
      coeff_const_smul, flowTerm_zero, pow_zero, one_mul]
  set d := (2 * e + wt l - c + 1).toNat with hd
  obtain ⟨m, hm⟩ := exists_hasOrderAtLeast_flowTerm hτ hF hc d
  obtain ⟨N, hN⟩ := hτ.eventually d
  set b : ℕ → ℕ → ℂ := fun i k => (τ i (flowTerm τ F k) l).coeff e with hb
  have hb0 : ∀ i k, i + k < N + m → (N ≤ i ∨ m ≤ k) → b i k = 0 := by
    rintro i k - (hi | hk)
    · exact hN i hi _ (flowTerm_mem hτ hF k) c (hasOrderAtLeast_flowTerm hτ hF hc k) l e
        (by omega)
    · exact hτ.shift i _ (flowTerm_mem hτ hF k) (c + d) (hm k hk) l e (by omega)
  have htail : ∀ i ≥ N, (τ i (U t F) l).coeff e = 0 := fun i hi =>
    hN i hi _ (hmem t) c ((hU t).hasOrderAtLeast fun k =>
      (hasOrderAtLeast_flowTerm hτ hF hc k).const_smul _) l e (by omega)
  have hsupp : (Function.support fun i => (t : ℂ) ^ i * (τ i (U t F) l).coeff e) ⊆
      ↑(range N) := fun i hi =>
    mem_coe.2 (mem_range.2 (not_le.1 fun h => hi (by simp [htail i h])))
  refine ⟨(range N).finite_toSet.subset hsupp, ?_⟩
  have hval : ∀ s : ℝ, (U s F l).coeff e =
      ∑ k ∈ range (N + m + 1), (s : ℂ) ^ k * (flowTerm τ F k l).coeff e := fun s => by
    rw [((hU s) l e).2, finsum_eq_finsetSum_of_support_subset (s := range (N + m + 1)) _
      fun k hk => mem_coe.2 (mem_range.2 (not_le.1 fun h => hk ?_))]
    · exact sum_congr rfl fun k _ => coeff_const_smul _ _ _ _
    · simp [hm k (by omega) l e (by omega)]
  have hderiv : HasDerivAt
      (fun s : ℝ => ∑ k ∈ range (N + m + 1), (s : ℂ) ^ k * (flowTerm τ F k l).coeff e)
      (∑ k ∈ range (N + m + 1), (k : ℂ) * (t : ℂ) ^ (k - 1) * (flowTerm τ F k l).coeff e) t :=
    HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow k (t : ℂ)).comp_ofReal).mul_const _
  rw [funext hval, finsum_eq_finsetSum_of_support_subset _ hsupp]
  convert hderiv using 1
  have hrec : ∀ j : ℕ, ((j : ℂ) + 1) * (flowTerm τ F (j + 1) l).coeff e =
      ∑ i ∈ range (j + 1), b i (j - i) := fun j => by
    rw [← coeff_const_smul, succ_smul_flowTerm, Finset.sum_apply, HahnSeries.coeff_sum]
  rw [Finset.sum_range_succ' _ (N + m)]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl fun (j : ℕ) _ => show ((j : ℂ) + 1) * (t : ℂ) ^ j *
      (flowTerm τ F (j + 1) l).coeff e = (t : ℂ) ^ j * ∑ i ∈ range (j + 1), b i (j - i) by
    rw [← hrec]; ring, sum_range_antidiagonal (fun j => (t : ℂ) ^ j) b hb0]
  refine sum_congr rfl fun i _ => ?_
  rw [hτ.coeff_eq_sum i (hU t) (hmem t) (fun k => R.smul_mem _ (flowTerm_mem hτ hF k))
    (fun k hk => (hm k hk).const_smul _) l e (by omega), Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hτ.map_smul i _ _ (flowTerm_mem hτ hF k), coeff_const_smul, pow_add, mul_assoc]

end Existence

section Intertwining

variable {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)}
  {τ Ω : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ} {r : ℤ} {F : α → LaurentSeries ℂ}

/-- The coefficients of the flow of `Ω 0 F` are those of the family applied to the flow of `F`. -/
theorem flowTerm_intertwine (hτ : IsOrderFamily wt R 1 τ) (hΩ : IsOrderFamily wt R r Ω)
    (hcomm : ∀ j : ℕ, ∀ G ∈ R, (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • Ω (j + 1) G =
      ∑ i ∈ range (j + 1), (τ i (Ω (j - i) G) - Ω (j - i) (τ i G)))
    (hF : F ∈ R) (p : ℕ) :
    flowTerm τ (Ω 0 F) p = ∑ m ∈ range (p + 1), Ω m (flowTerm τ F (p - m)) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  match p with
  | 0 => simp [flowTerm_zero]
  | p + 1 =>
    have hne : (HahnSeries.C (p + 1 : ℂ) : LaurentSeries ℂ) ≠ 0 :=
      HahnSeries.C_ne_zero (Nat.cast_add_one_ne_zero p)
    apply smul_right_injective (α → LaurentSeries ℂ) hne
    simp only
    set g := flowTerm τ F with hg
    have hgR : ∀ k, g k ∈ R := flowTerm_mem hτ hF
    rw [succ_smul_flowTerm, Finset.smul_sum]
    calc ∑ i ∈ range (p + 1), τ i (flowTerm τ (Ω 0 F) (p - i))
        = ∑ i ∈ range (p + 1), ∑ m ∈ range (p - i + 1), τ i (Ω m (g (p - i - m))) :=
          sum_congr rfl fun i hi => by
            rw [ih _ (by have := mem_range.1 hi; omega),
              hτ.map_sum i _ fun m _ => hΩ.mem m _ (hgR _)]
      _ = (∑ m ∈ range (p + 1), ∑ i ∈ range (m + 1),
            (τ i (Ω (m - i) (g (p - m))) - Ω (m - i) (τ i (g (p - m))))) +
          ∑ m ∈ range (p + 1), ∑ i ∈ range (p - m + 1), Ω m (τ i (g (p - m - i))) := by
        have hswap : ∀ f : ℕ → ℕ → α → LaurentSeries ℂ,
            ∑ i ∈ range (p + 1), ∑ m ∈ range (p - i + 1), f i m =
              ∑ q ∈ range (p + 1), ∑ i ∈ range (q + 1), f i (q - i) := fun f => by
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_bij' (fun x _ => ⟨x.1 + x.2, x.1⟩) (fun y _ => ⟨y.2, y.1 - y.2⟩)
            ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨a, b⟩ hab <;>
            simp only [mem_sigma, mem_range] at hab ⊢
          · omega
          · omega
          · rw [Nat.add_sub_cancel_left]
          · rw [Nat.add_sub_cancel' (by omega)]
          · rw [Nat.add_sub_cancel_left]
        rw [hswap fun i m => τ i (Ω m (g (p - i - m))),
          hswap fun m i => Ω m (τ i (g (p - m - i))), ← Finset.sum_add_distrib]
        refine sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_range_reflect (fun m => Ω m (τ (q - m) (g (p - m - (q - m))))) (q + 1),
          ← Finset.sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        rw [show p - i - (q - i) = p - q by omega, show q + 1 - 1 - i = q - i by omega,
          show q - (q - i) = i by omega, show p - (q - i) - i = p - q by omega, sub_add_cancel]
      _ = ∑ m ∈ range (p + 1 + 1),
          (HahnSeries.C (p + 1 : ℂ) : LaurentSeries ℂ) • Ω m (g (p + 1 - m)) := by
        have hA : ∀ m ∈ range (p + 1), (∑ i ∈ range (m + 1),
            (τ i (Ω (m - i) (g (p - m))) - Ω (m - i) (τ i (g (p - m))))) =
            (HahnSeries.C (m + 1 : ℂ) : LaurentSeries ℂ) • Ω (m + 1) (g (p - m)) :=
          fun m _ => (hcomm m _ (hgR _)).symm
        have hB : ∀ m ∈ range (p + 1), (∑ i ∈ range (p - m + 1), Ω m (τ i (g (p - m - i)))) =
            (HahnSeries.C ((p - m : ℕ) + 1 : ℂ) : LaurentSeries ℂ) • Ω m (g (p + 1 - m)) :=
          fun m hm => by
            rw [← hΩ.map_sum m _ fun i _ => hτ.mem i _ (hgR _), ← succ_smul_flowTerm,
              hΩ.map_smul m _ _ (hgR _), show p - m + 1 = p + 1 - m from by
                have := mem_range.1 hm; omega]
        have hsplit : ∀ m ∈ range (p + 1 + 1),
            (HahnSeries.C (p + 1 : ℂ) : LaurentSeries ℂ) • Ω m (g (p + 1 - m)) =
              (HahnSeries.C (m : ℂ) : LaurentSeries ℂ) • Ω m (g (p + 1 - m)) +
                (HahnSeries.C ((p + 1 - m : ℕ) : ℂ) : LaurentSeries ℂ) • Ω m (g (p + 1 - m)) :=
          fun m hm => by
            funext l
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← add_mul, ← map_add, ← Nat.cast_add, Nat.add_sub_cancel'
              (Nat.lt_succ_iff.1 (mem_range.1 hm)), Nat.cast_add, Nat.cast_one]
        rw [sum_congr rfl hA, sum_congr rfl hB, sum_congr rfl hsplit, Finset.sum_add_distrib,
          Finset.sum_range_succ' (n := p + 1), Finset.sum_range_succ (n := p + 1) (f := fun m =>
            (HahnSeries.C ((p + 1 - m : ℕ) : ℂ) : LaurentSeries ℂ) • Ω m (g (p + 1 - m)))]
        simp only [Nat.cast_zero, map_zero, zero_smul, add_zero, Nat.sub_self,
          Nat.reduceSubDiff, Nat.cast_add, Nat.cast_one]
        refine congrArg _ (sum_congr rfl fun m hm => ?_)
        rw [Nat.cast_sub (Nat.le_of_lt (mem_range.1 hm)),
          Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hm))]
        push_cast
        ring_nf

/-- **The flow carries the family**: its sum at time `t` takes the flow of `F` to that of
`Ω 0 F`. -/
theorem isOrderSum_intertwine (hτ : IsOrderFamily wt R 1 τ) (hΩ : IsOrderFamily wt R r Ω)
    (hcomm : ∀ j : ℕ, ∀ G ∈ R, (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • Ω (j + 1) G =
      ∑ i ∈ range (j + 1), (τ i (Ω (j - i) G) - Ω (j - i) (τ i G)))
    (hF : F ∈ R) {c : ℤ} (hc : HasOrderAtLeast wt c F) {t : ℂ} {S S' : α → LaurentSeries ℂ}
    (hS : IsOrderSum (fun k => (HahnSeries.C (t ^ k) : LaurentSeries ℂ) • flowTerm τ F k) S)
    (hSR : S ∈ R)
    (hS' : IsOrderSum (fun k => (HahnSeries.C (t ^ k) : LaurentSeries ℂ) •
      flowTerm τ (Ω 0 F) k) S') :
    IsOrderSum (fun m => (HahnSeries.C (t ^ m) : LaurentSeries ℂ) • Ω m S) S' := by
  intro l e
  set g := flowTerm τ F with hg
  have hgR : ∀ k, g k ∈ R := flowTerm_mem hτ hF
  set d := (2 * e + wt l - c - r + 1).toNat with hd
  obtain ⟨m, hm⟩ := exists_hasOrderAtLeast_flowTerm hτ hF hc d
  obtain ⟨N, hN⟩ := hΩ.eventually d
  have htail : ∀ i ≥ N, (Ω i S l).coeff e = 0 := fun i hi => hN i hi _ hSR c
    (hS.hasOrderAtLeast fun k => (hasOrderAtLeast_flowTerm hτ hF hc k).const_smul _) l e (by omega)
  have hsupp : (Function.support fun i =>
      (((HahnSeries.C (t ^ i) : LaurentSeries ℂ) • Ω i S) l).coeff e) ⊆ ↑(range N) :=
    fun i hi => mem_coe.2 (mem_range.2 (not_le.1 fun h => hi (by
      simp [htail i h])))
  refine ⟨(range N).finite_toSet.subset hsupp, ?_⟩
  set b : ℕ → ℕ → ℂ := fun i k => (Ω i (g k) l).coeff e with hb
  have hb0 : ∀ i k, (N ≤ i ∨ m ≤ k) → b i k = 0 := by
    rintro i k (hi | hk)
    · exact hN i hi _ (hgR k) c (hasOrderAtLeast_flowTerm hτ hF hc k) l e (by omega)
    · exact hΩ.shift i _ (hgR k) (c + d) (hm k hk) l e (by omega)
  have hterm : ∀ p, (((HahnSeries.C (t ^ p) : LaurentSeries ℂ) •
      flowTerm τ (Ω 0 F) p) l).coeff e = t ^ p * ∑ i ∈ range (p + 1), b i (p - i) := fun p => by
    rw [coeff_const_smul, flowTerm_intertwine hτ hΩ hcomm hF, Finset.sum_apply,
      HahnSeries.coeff_sum]
  rw [(hS' l e).2, finsum_eq_finsetSum_of_support_subset _ hsupp,
    finsum_eq_finsetSum_of_support_subset (s := range (N + m)) _ fun p hp =>
      mem_coe.2 (mem_range.2 (not_le.1 fun h => hp ?_)),
    sum_congr rfl fun p _ => hterm p,
    sum_range_antidiagonal (fun p => t ^ p) b fun i k _ h => hb0 i k h]
  · refine sum_congr rfl fun i _ => ?_
    rw [coeff_const_smul, hΩ.coeff_eq_sum i hS hSR (fun k => R.smul_mem _ (hgR k))
      (fun k hk => (hm k hk).const_smul _) l e (by omega), Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hΩ.map_smul i _ _ (hgR k), coeff_const_smul, pow_add, mul_assoc]
  · simp only
    rw [hterm, sum_eq_zero fun i hi => hb0 i (p - i) (by
      have := mem_range.1 hi; omega), mul_zero]

end Intertwining

end QuantisationTheory.BVBFV
