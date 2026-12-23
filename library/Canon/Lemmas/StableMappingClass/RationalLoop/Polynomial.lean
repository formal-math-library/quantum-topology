import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.Rat
import Mathlib.LinearAlgebra.Lagrange

/-!
# Sequences with vanishing differences

A sequence in a rational vector space whose differences of order `D + 1` vanish is a polynomial
of degree at most `D` in the index. Its coefficients are fixed combinations of the first `D + 1`
values.

## Main definitions

* `StableMappingClass.RationalLoop.IsPolySeq`: vanishing of the differences of order `D + 1`.
* `StableMappingClass.RationalLoop.seqCoeff`: the coefficients of a sequence.

## Main results

* `StableMappingClass.RationalLoop.IsPolySeq.eq_sum`: the expansion in powers.
* `StableMappingClass.RationalLoop.seqCoeff_one_diag`: the linear coefficient of a diagonal.
-/

open Polynomial Finset

namespace StableMappingClass.RationalLoop

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The differences of order `D + 1` of a sequence vanish. -/
def IsPolySeq (D : ℕ) (u : ℕ → V) : Prop :=
  ∀ n, (fwdDiff 1)^[D + 1] u n = 0

/-- The interpolation polynomials at the first `D + 1` natural numbers. -/
noncomputable abbrev nodeBasis (D i : ℕ) : ℚ[X] :=
  Lagrange.basis (range (D + 1)) (fun i : ℕ => (i : ℚ)) i

/-- The coefficient in degree `r` of the interpolation of a sequence. -/
noncomputable def seqCoeff (D r : ℕ) (u : ℕ → V) : V :=
  ∑ i ∈ range (D + 1), (nodeBasis D i).coeff r • u i

/-- A polynomial is the interpolation of its values. -/
theorem sum_eval_nodeBasis {D : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ D) :
    ∑ i ∈ range (D + 1), C (p.eval (i : ℚ)) * nodeBasis D i = p := by
  have h := Lagrange.eq_interpolate (s := range (D + 1)) (v := fun i : ℕ => (i : ℚ))
    Nat.cast_injective.injOn (f := p)
    (by
      rw [card_range]
      exact (degree_le_of_natDegree_le hp).trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self D)))
  rw [Lagrange.interpolate_apply] at h
  exact h.symm

/-- Interpolation extracts the coefficients of powers. -/
theorem seqCoeff_pow {D s : ℕ} (hs : s ≤ D) (r : ℕ) (c : V) :
    seqCoeff D r (fun n => (n : ℚ) ^ s • c) = if r = s then c else 0 := by
  have h := congrArg (fun p => p.coeff r) (sum_eval_nodeBasis (p := (X : ℚ[X]) ^ s)
    ((natDegree_X_pow_le s).trans hs))
  simp only [finsetSum_coeff, coeff_C_mul, eval_pow, eval_X, coeff_X_pow] at h
  simp only [seqCoeff, smul_smul, mul_comm _ ((_ : ℚ) ^ s), ← Finset.sum_smul, h]
  split <;> simp

/-- Interpolation commutes with sums. -/
theorem seqCoeff_sum {ι : Type*} (D r : ℕ) (t : Finset ι) (u : ι → ℕ → V) :
    seqCoeff D r (fun n => ∑ j ∈ t, u j n) = ∑ j ∈ t, seqCoeff D r (u j) := by
  simp only [seqCoeff, Finset.smul_sum]
  exact Finset.sum_comm

/-- Interpolation commutes with linear maps. -/
theorem map_seqCoeff (l : V →ₗ[ℚ] W) (D r : ℕ) (u : ℕ → V) :
    l (seqCoeff D r u) = seqCoeff D r fun n => l (u n) := by
  simp [seqCoeff, map_sum, map_smul]

/-- The coefficients of a sum of powers. -/
theorem seqCoeff_powers {D D' : ℕ} (hD : D ≤ D') (r : ℕ) (c : ℕ → V) :
    seqCoeff D' r (fun n => ∑ s ∈ range (D + 1), (n : ℚ) ^ s • c s) =
      if r ≤ D then c r else 0 := by
  rw [seqCoeff_sum, Finset.sum_congr rfl fun s hs => seqCoeff_pow
    ((Nat.lt_succ_iff.1 (mem_range.1 hs)).trans hD) r (c s), Finset.sum_ite_eq]
  simp

namespace IsPolySeq

variable {D : ℕ} {u : ℕ → V}

/-- A sequence with vanishing differences is a combination of binomial coefficients. -/
theorem eq_sum_choose (h : IsPolySeq D u) (n : ℕ) :
    u n = ∑ k ∈ range (D + 1), (n.choose k : ℚ) • (fwdDiff 1)^[k] u 0 := by
  have e : u n = ∑ k ∈ range (n + 1), n.choose k • (fwdDiff 1)^[k] u 0 := by
    simpa using shift_eq_sum_fwdDiff_iter (1 : ℕ) u n 0
  simp only [← Nat.cast_smul_eq_nsmul ℚ] at e
  rw [e]
  have hz : ∀ k, D + 1 ≤ k → (fwdDiff 1)^[k] u 0 = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm, Function.iterate_add_apply,
      show (fwdDiff 1)^[D + 1] u = (0 : ℕ → V) from funext h]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, show fwdDiff 1 (0 : ℕ → V) = 0 from
        funext fun _ => sub_zero (0 : V)]
      exact ih (by omega)
  obtain hn | hn := le_total n D
  · refine Finset.sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hk), Nat.cast_zero, zero_smul]
  · refine (Finset.sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm
    rw [hz k (by simpa using hk), smul_zero]

/-- A sequence with vanishing differences is a combination of powers of the index. -/
theorem eq_sum (h : IsPolySeq D u) (n : ℕ) :
    u n = ∑ r ∈ range (D + 1), (n : ℚ) ^ r • seqCoeff D r u := by
  let Δ : ℕ → V := fun k => (fwdDiff 1)^[k] u 0
  let p : ℕ → ℚ[X] := fun k => C (k.factorial : ℚ)⁻¹ * descPochhammer ℚ k
  have hp : ∀ k m : ℕ, (p k).eval (m : ℚ) = (m.choose k : ℚ) := by
    intro k m
    rw [eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div ℚ, inv_mul_eq_div]
  have hdeg : ∀ k ∈ range (D + 1), (p k).natDegree ≤ D := fun k hk =>
    (natDegree_C_mul_le _ _).trans (by
      rw [descPochhammer_natDegree]; exact Nat.lt_succ_iff.1 (mem_range.1 hk))
  have hu : ∀ m : ℕ, u m = ∑ r ∈ range (D + 1),
      (m : ℚ) ^ r • ∑ k ∈ range (D + 1), (p k).coeff r • Δ k := by
    intro m
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, h.eq_sum_choose m]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_smul, ← hp k m,
      eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg k hk))]
    exact congrArg (· • Δ k) (Finset.sum_congr rfl fun r _ => mul_comm _ _)
  refine (hu n).trans (Finset.sum_congr rfl fun r hr => ?_)
  rw [show u = _ from funext hu, seqCoeff_powers le_rfl,
    if_pos (Nat.lt_succ_iff.1 (mem_range.1 hr))]

/-- The constant coefficient is the value at zero. -/
theorem seqCoeff_zero (h : IsPolySeq D u) : seqCoeff D 0 u = u 0 := by
  rw [h.eq_sum 0, Finset.sum_eq_single 0 (fun r _ hr => by simp [zero_pow hr]) (by simp)]
  simp

/-- The coefficients of the sequence of the multiples of the index. -/
theorem seqCoeff_mul (h : IsPolySeq D u) (k r : ℕ) :
    seqCoeff D r (fun n => u (n * k)) =
      if r ≤ D then (k : ℚ) ^ r • seqCoeff D r u else 0 := by
  rw [← seqCoeff_powers (le_refl D) r fun s => (k : ℚ) ^ s • seqCoeff D s u]
  refine congrArg (seqCoeff D r) (funext fun n => (h.eq_sum (n * k)).trans ?_)
  exact Finset.sum_congr rfl fun s _ => by rw [Nat.cast_mul, mul_pow, smul_smul]

/-- A sequence which vanishes on the multiples of a positive integer vanishes. -/
theorem eq_zero (h : IsPolySeq D u) {k : ℕ} (hk : 0 < k) (hu : ∀ n, u (n * k) = 0) (n : ℕ) :
    u n = 0 := by
  rw [h.eq_sum n]
  refine Finset.sum_eq_zero fun r hr => ?_
  have e := h.seqCoeff_mul k r
  rw [show (fun n => u (n * k)) = fun _ => (0 : V) from funext hu,
    if_pos (Nat.lt_succ_iff.1 (mem_range.1 hr))] at e
  rw [(smul_eq_zero_iff_right (pow_ne_zero r (Nat.cast_ne_zero.2 hk.ne'))).1
    (e.symm.trans (by simp [seqCoeff])), smul_zero]

end IsPolySeq

/-- The linear coefficient of the diagonal of a polynomial array is the sum of those of the two
axes. -/
theorem seqCoeff_one_diag {D : ℕ} (F : ℕ → ℕ → V) (h₁ : ∀ b, IsPolySeq D fun a => F a b)
    (h₂ : ∀ a, IsPolySeq D (F a)) (h : IsPolySeq D fun n => F n n) :
    seqCoeff D 1 (fun n => F n n) =
      seqCoeff D 1 (fun a => F a 0) + seqCoeff D 1 (fun b => F 0 b) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hz : ∀ u : ℕ → V, seqCoeff 0 1 u = 0 := fun u => by
      simp [seqCoeff, nodeBasis, coeff_one]
    rw [hz, hz, hz, add_zero]
  let c : ℕ → ℕ → V := fun r t => seqCoeff D r fun a => seqCoeff D t (F a)
  have hF : ∀ a b : ℕ, F a b = ∑ t ∈ range (D + 1), ∑ r ∈ range (D + 1),
      ((b : ℚ) ^ t * (a : ℚ) ^ r) • c r t := by
    intro a b
    rw [(h₂ a).eq_sum b]
    refine Finset.sum_congr rfl fun t _ => ?_
    have ht : IsPolySeq D fun a => seqCoeff D t (F a) := by
      intro m
      simp only [seqCoeff]
      rw [show (fun a => ∑ i ∈ range (D + 1), (nodeBasis D i).coeff t • F a i) =
        ∑ i ∈ range (D + 1), (nodeBasis D i).coeff t • (fun a => F a i) by
          ext a; simp, fwdDiff_iter_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [fwdDiff_iter_const_smul, Pi.smul_apply, h₁ i m, smul_zero]
    rw [ht.eq_sum a, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => smul_smul _ _ _
  have hd : seqCoeff D 1 (fun n => F n n) = seqCoeff (D + D) 1 (fun n => F n n) := by
    conv_rhs => rw [show (fun n => F n n) = _ from funext h.eq_sum]
    rw [seqCoeff_powers (Nat.le_add_left D D), if_pos (show 1 ≤ D from hD)]
  have he : seqCoeff (D + D) 1 (fun n => F n n) = c 1 0 + c 0 1 := by
    simp only [hF, ← pow_add]
    rw [seqCoeff_sum, Finset.sum_eq_add_of_mem 0 1 (by simp) (by simp [hD]) zero_ne_one
      fun t ht ht' => ?_]
    · simp only [seqCoeff_sum]
      rw [Finset.sum_eq_single_of_mem 1 (by simp [hD]) fun r hr hr' => ?_,
        Finset.sum_eq_single_of_mem 0 (by simp) fun r hr hr' => ?_]
      · rw [seqCoeff_pow (by omega), seqCoeff_pow (by omega), if_pos (by omega),
          if_pos (by omega)]
      all_goals
        simp only [mem_range] at hr
        rw [seqCoeff_pow (by omega), if_neg (by omega)]
    · rw [seqCoeff_sum]
      simp only [mem_range] at ht
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [mem_range] at hr
      rw [seqCoeff_pow (by omega), if_neg (by omega)]
  rw [hd, he]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg (seqCoeff D 1) (funext fun a => (h₂ a).seqCoeff_zero)
  · have hb : IsPolySeq D fun b => F 0 b := h₂ 0
    show seqCoeff D 0 (fun a => seqCoeff D 1 (F a)) = _
    calc seqCoeff D 0 (fun a => seqCoeff D 1 (F a))
        = ∑ i ∈ range (D + 1), (nodeBasis D i).coeff 1 • seqCoeff D 0 (fun a => F a i) := by
          simp only [seqCoeff, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [mul_comm]
      _ = seqCoeff D 1 (fun b => F 0 b) :=
          Finset.sum_congr rfl fun i _ => by rw [(h₁ i).seqCoeff_zero]

end StableMappingClass.RationalLoop
