import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Integral circulations of finite graphs

A circulation on a finite graph, with loops and multiple edges allowed, is an integer function on
the edges with equal total flow into and out of each vertex.  It is a sum of simple cycles, each
traversing an edge only in the direction of the flow on it.  We prove this in the form used for
linear functions: a function on edges that vanishes on all these cycles vanishes on the
circulation.

## Main results

* `LowDimensionalTopology.sum_zsmul_eq_zero_of_forall_simple_cycle`
-/

open Finset Function

namespace LowDimensionalTopology

variable {V E G : Type*} [Fintype E] [DecidableEq V]

/-- The net flow of `z` into `v`, as one sum over the edges. -/
private theorem sum_mul_incidence (src tgt : E → V) (z : E → ℤ) (v : V) :
    ∑ e, z e * ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)) =
      (∑ e with tgt e = v, z e) - ∑ e with src e = v, z e := by
  simp [mul_sub, sum_sub_distrib, sum_filter]

/-- A sum weighted by the signed indicator of a cycle is the signed sum round the cycle. -/
private theorem sum_cycle_indicator {A : Type*} [AddCommGroup A] {n : ℕ} (c : Fin n → E)
    (z : E → ℤ) [DecidableEq E] (f : E → A) :
    ∑ e, (∑ i, if c i = e then (z e).sign else 0) • f e = ∑ i, (z (c i)).sign • f (c i) := by
  simp only [sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  simp

/-- A nonzero circulation contains a simple cycle directed by the signs of the flow. -/
theorem exists_simple_cycle_of_circulation (src tgt : E → V) (z : E → ℤ)
    (hz : ∀ v, ∑ e with tgt e = v, z e = ∑ e with src e = v, z e) (h : ∃ e, z e ≠ 0) :
    ∃ (n : ℕ) (c : Fin (n + 1) → E), Injective c ∧
      Injective (fun i ↦ if 0 < z (c i) then src (c i) else tgt (c i)) ∧
      (∀ i, z (c i) ≠ 0) ∧
      ∀ i, (if 0 < z (c i) then tgt (c i) else src (c i)) =
        (if 0 < z (c (i + 1)) then src (c (i + 1)) else tgt (c (i + 1))) := by
  classical
  set tail : E → V := fun e ↦ if 0 < z e then src e else tgt e with htail
  set head : E → V := fun e ↦ if 0 < z e then tgt e else src e with hhead
  have exit : ∀ e, z e ≠ 0 → ∃ e', z e' ≠ 0 ∧ tail e' = head e := by
    intro e he
    by_contra! hno
    have key : ∀ e', 0 ≤ z e' * ((if tgt e' = head e then 1 else 0) -
        (if src e' = head e then 1 else 0)) := by
      intro e'
      rcases eq_or_ne (z e') 0 with h0 | h0
      · simp [h0]
      have := hno e' h0
      by_cases hp : 0 < z e'
      · simp only [htail, hp, if_true] at this
        split_ifs <;> omega
      · simp only [htail, hp, if_false] at this
        split_ifs <;> first | omega | contradiction
    have h0 := (sum_mul_incidence src tgt z (head e)).trans (sub_eq_zero.2 (hz _))
    have := (sum_eq_zero_iff_of_nonneg fun e' _ ↦ key e').1 h0 e (mem_univ e)
    have hloop := hno e he
    by_cases hp : 0 < z e
    · simp only [htail, hhead, hp, if_true] at hloop this
      simp [hloop, he] at this
    · simp only [htail, hhead, hp, if_false] at hloop this
      simp [hloop, he] at this
  obtain ⟨e₀, he₀⟩ := h
  -- Choose one exit for each vertex which has one.
  let out : V → E := fun v ↦
    if hv : ∃ e', z e' ≠ 0 ∧ tail e' = v then hv.choose else e₀
  let next : E → E := fun e ↦ out (head e)
  have hnext : ∀ e, z e ≠ 0 → z (next e) ≠ 0 ∧ tail (next e) = head e := fun e he ↦ by
    simp only [next, out, dif_pos (exit e he)]
    exact (exit e he).choose_spec
  have hiter : ∀ k, z (next^[k] e₀) ≠ 0 := fun k ↦ by
    induction k with
    | zero => simpa
    | succ k ih => rw [iterate_succ_apply']; exact (hnext _ ih).1
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦ next^[k] e₀
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  set x := next^[a] e₀ with hx
  have hper : x ∈ periodicPts next := ⟨b - a, by omega, by
    show next^[b - a] x = x
    rw [hx, ← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact hab.symm⟩
  set n := minimalPeriod next x - 1 with hn
  have hp : n + 1 = minimalPeriod next x := by
    have := minimalPeriod_pos_of_mem_periodicPts hper
    omega
  let c : Fin (n + 1) → E := fun i ↦ next^[i] x
  have hc : ∀ i, z (c i) ≠ 0 := fun i ↦ by
    simpa [c, hx, ← iterate_add_apply] using hiter (i + a)
  have hsucc : ∀ i : Fin (n + 1), c (i + 1) = next (c i) := fun i ↦ by
    simp only [c, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hp,
      iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hinj : Injective c := fun i j hij ↦ Fin.ext <|
    (iterate_eq_iterate_iff_of_lt_minimalPeriod (hp ▸ i.isLt) (hp ▸ j.isLt)).1 hij
  refine ⟨n, c, hinj, fun i j hij ↦ hinj ?_, hc, fun i ↦ ?_⟩
  · have hout : ∀ i, c i = out (tail (c i)) := fun i ↦ by
      rw [show c i = next (c (i - 1)) by rw [← hsucc, sub_add_cancel],
        (hnext _ (hc _)).2]
    rw [hout i, hout j]
    exact congrArg out hij
  · rw [hsucc]
    exact (hnext _ (hc i)).2.symm

/-- If a function on the edges of a finite graph has sum zero round every simple cycle that
follows the signs of an integral circulation, then its sum weighted by the circulation is zero. -/
theorem sum_zsmul_eq_zero_of_forall_simple_cycle [AddCommGroup G] (src tgt : E → V) (z : E → ℤ)
    (g : E → G) (hz : ∀ v, ∑ e with tgt e = v, z e = ∑ e with src e = v, z e)
    (hg : ∀ (n : ℕ) (c : Fin (n + 1) → E) (forward : Fin (n + 1) → Bool), Injective c →
      Injective (fun i ↦ if forward i then src (c i) else tgt (c i)) →
      (∀ i, (if forward i then tgt (c i) else src (c i)) =
        (if forward (i + 1) then src (c (i + 1)) else tgt (c (i + 1)))) →
      (∀ i, if forward i then 0 < z (c i) else z (c i) < 0) →
      ∑ i, (if forward i then g (c i) else -g (c i)) = 0) :
    ∑ e, z e • g e = 0 := by
  classical
  induction hN : ∑ e, (z e).natAbs using Nat.strong_induction_on generalizing z with
  | _ N ih =>
  by_cases h : ∃ e, z e ≠ 0
  swap
  · push Not at h
    simp [h]
  obtain ⟨n, c, hinj, htail, hne, hjoin⟩ := exists_simple_cycle_of_circulation src tgt z hz h
  -- `d` is the cycle with the signs of `z`.
  set d : E → ℤ := fun e ↦ ∑ i, if c i = e then (z e).sign else 0 with hd
  have hdc : ∀ i, d (c i) = (z (c i)).sign := fun i ↦ by simp [hd, hinj.eq_iff]
  have hd0 : ∀ e, e ∉ Set.range c → d e = 0 := fun e he ↦
    sum_eq_zero fun i _ ↦ if_neg fun hi ↦ he ⟨i, hi⟩
  have hcycle : ∀ v, ∑ e with tgt e = v, d e = ∑ e with src e = v, d e := fun v ↦ by
    rw [← sub_eq_zero, ← sum_mul_incidence]
    have h₁ := sum_cycle_indicator c z fun e ↦
      (if tgt e = v then (1 : ℤ) else 0) - (if src e = v then 1 else 0)
    simp only [smul_eq_mul] at h₁
    rw [h₁]
    have h₂ : ∀ i, (z (c i)).sign * ((if tgt (c i) = v then 1 else 0) -
        (if src (c i) = v then 1 else 0)) =
          (if (if 0 < z (c i) then tgt (c i) else src (c i)) = v then (1 : ℤ) else 0) -
            (if (if 0 < z (c i) then src (c i) else tgt (c i)) = v then 1 else 0) := fun i ↦ by
      rcases lt_or_gt_of_ne (hne i) with hi | hi
      · simp [Int.sign_eq_neg_one_of_neg hi, hi.le.not_gt]
      · simp [Int.sign_eq_one_of_pos hi, hi]
    simp only [h₂, sum_sub_distrib, hjoin]
    exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) fun i ↦
      if (if 0 < z (c i) then src (c i) else tgt (c i)) = v then (1 : ℤ) else 0)
  have hsplit : ∑ e, z e • g e = ∑ e, (z - d) e • g e + ∑ i, (z (c i)).sign • g (c i) := by
    rw [← sum_cycle_indicator c z g, ← sum_add_distrib]
    simp [d, sub_smul]
  have hforward : ∀ i, (if decide (0 < z (c i)) then 0 < z (c i) else z (c i) < 0) := fun i ↦ by
    rcases lt_or_gt_of_ne (hne i) with hi | hi <;> simp [hi, hi.le]
  have hround : ∑ i, (z (c i)).sign • g (c i) = 0 := by
    rw [← hg n c (fun i ↦ decide (0 < z (c i))) hinj (by simpa using htail) (by simpa using hjoin)
      hforward]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases lt_or_gt_of_ne (hne i) with hi | hi
    · simp [Int.sign_eq_neg_one_of_neg hi, hi.le.not_gt]
    · simp [Int.sign_eq_one_of_pos hi, hi]
  have hsign : ∀ e, (0 < (z - d) e → 0 < z e) ∧ ((z - d) e < 0 → z e < 0) ∧
      ((z - d) e).natAbs ≤ (z e).natAbs := fun e ↦ by
    by_cases he : e ∈ Set.range c
    · obtain ⟨i, rfl⟩ := he
      rcases lt_or_gt_of_ne (hne i) with hi | hi <;>
        simp [hdc, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hi] <;> omega
    · simp [hd0 e he]
  rw [hsplit, hround, add_zero]
  refine ih _ ?_ (z - d) (fun v ↦ ?_) (fun m c' fw h₁ h₂ h₃ h₄ ↦ hg m c' fw h₁ h₂ h₃ fun i ↦ ?_)
    rfl
  · rw [← hN]
    refine sum_lt_sum (fun e _ ↦ (hsign e).2.2) ⟨c 0, mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne (hne 0) with hi | hi <;>
      simp [hdc, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hi] <;> omega
  · simp [sum_sub_distrib, hz v, hcycle v]
  · have := h₄ i
    split <;> rename_i hf <;> simp only [hf] at this
    · exact (hsign _).1 (by simpa using this)
    · exact (hsign _).2.1 (by simpa using this)

end LowDimensionalTopology
