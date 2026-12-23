/-
Alternating functions of tuples of points and their coboundaries.
-/
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Alternating cochains

A cochain that changes by the sign of a reordering is a function on tuples of points.  Its
coboundary alternates again, so it vanishes on tuples with a repetition, and the value on a tuple
with a point in front expresses a homotopy.

## Main results

* `SimplicialCochain.IsAlternating.coboundary`: coboundaries alternate.
* `SimplicialCochain.IsAlternating.eq_zero`: values at degenerate tuples vanish.
* `SimplicialCochain.coboundary_cons`: the coboundary at a tuple with a point in front.
-/

noncomputable section

open Finset Equiv

namespace SimplicialCochain

variable {E F : Type*} {n : ℕ}

/-- The function changes by the sign of a reordering of its tuple. -/
def IsAlternating (φ : (Fin n → E) → ℝ) : Prop :=
  ∀ (v : Fin n → E) (π : Perm (Fin n)), φ (v ∘ π) = ((Perm.sign π : ℤ) : ℝ) * φ v

variable (E n) in
/-- The simplicial coboundary: the alternating sum over the tuples with one entry omitted. -/
def coboundary : ((Fin (n + 1) → E) → ℝ) →ₗ[ℝ] ((Fin (n + 2) → E) → ℝ) where
  toFun φ u := ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * φ (u ∘ i.succAbove)
  map_add' φ ψ := by ext u; simp [mul_add, sum_add_distrib]
  map_smul' c φ := by ext u; simp [mul_sum, mul_left_comm]

theorem coboundary_apply (φ : (Fin (n + 1) → E) → ℝ) (u : Fin (n + 2) → E) :
    coboundary E n φ u = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * φ (u ∘ i.succAbove) :=
  rfl

/-- An alternating function vanishes on tuples with a repetition. -/
theorem IsAlternating.eq_zero {φ : (Fin n → E) → ℝ} (hφ : IsAlternating φ) {v : Fin n → E}
    (hv : ¬Function.Injective v) : φ v = 0 := by
  obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.1 hv
  have e : v ∘ swap i j = v := funext fun x => by
    rcases eq_or_ne x i with rfl | hi
    · simp [h]
    rcases eq_or_ne x j with rfl | hj
    · simp [h]
    · simp [swap_apply_of_ne_of_ne hi hj]
  have h2 := hφ v (swap i j)
  rw [e, Perm.sign_swap hij] at h2
  simp at h2
  linarith

theorem IsAlternating.comp {φ : (Fin n → F) → ℝ} (hφ : IsAlternating φ) (f : E → F) :
    IsAlternating fun v : Fin n → E => φ (f ∘ v) :=
  fun v π => hφ (f ∘ v) π

/-- A function that is invariant under reordering times an alternating one alternates. -/
theorem IsAlternating.indicator {φ : (Fin n → E) → ℝ} (hφ : IsAlternating φ)
    {P : (Fin n → E) → Prop} [DecidablePred P]
    (hP : ∀ (v : Fin n → E) (π : Perm (Fin n)), P (v ∘ π) ↔ P v) :
    IsAlternating fun v => if P v then φ v else 0 := fun v π => by
  by_cases h : P v
  · simp [h, (hP v π).2 h, hφ v π]
  · simp [h, mt (hP v π).1 h]

/-- A reordering of a tuple and omission of one entry is an omission and a reordering, with signs
that agree. -/
theorem exists_perm_succAbove (π : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ ρ : Perm (Fin n), (⇑π ∘ i.succAbove = (π i).succAbove ∘ ⇑ρ) ∧
      ((Perm.sign ρ : ℤ) : ℝ) * (-1) ^ (i : ℕ) =
        ((Perm.sign π : ℤ) : ℝ) * (-1) ^ ((π i : Fin (n + 1)) : ℕ) := by
  set σ : Perm (Fin (n + 1)) := (π i).cycleRange * π * i.cycleRange⁻¹ with hσ
  have h0 : σ 0 = 0 := by
    simp [hσ, Perm.mul_apply, Perm.inv_def, Fin.cycleRange_symm_zero, Fin.cycleRange_self]
  set p := (Perm.decomposeFin σ).1 with hp
  set ρ := (Perm.decomposeFin σ).2 with hρ
  have hdec : Perm.decomposeFin.symm (p, ρ) = σ := by simp [hp, hρ]
  have hp0 : p = 0 := by
    have := Perm.decomposeFin_symm_apply_zero p ρ
    rw [hdec, h0] at this
    exact this.symm
  refine ⟨ρ, funext fun j => ?_, ?_⟩
  · have hj : σ j.succ = (ρ j).succ := by
      rw [← hdec, hp0, Perm.decomposeFin_symm_apply_succ]
      simp
    show π (i.succAbove j) = (π i).succAbove (ρ j)
    rw [← Fin.cycleRange_symm_succ, ← Fin.cycleRange_symm_succ (π i), ← hj, hσ]
    simp [Perm.mul_apply, Perm.inv_def]
  · have hs : Perm.sign ρ = Perm.sign σ := by
      rw [← hdec, hp0, Perm.decomposeFin.symm_sign]
      simp
    rw [hs, hσ, map_mul, map_mul, map_inv, Fin.sign_cycleRange, Fin.sign_cycleRange]
    rcases Nat.even_or_odd (i : ℕ) with hi | hi <;>
      rcases Nat.even_or_odd ((π i : Fin (n + 1)) : ℕ) with hk | hk <;>
        simp [hi.neg_one_pow, hk.neg_one_pow]

/-- The coboundary of an alternating function alternates. -/
theorem IsAlternating.coboundary {φ : (Fin (n + 1) → E) → ℝ} (hφ : IsAlternating φ) :
    IsAlternating (coboundary E n φ) := fun u π => by
  rw [coboundary_apply, coboundary_apply, mul_sum]
  refine Fintype.sum_equiv π _ _ fun i => ?_
  obtain ⟨ρ, hρ, hs⟩ := exists_perm_succAbove π i
  rw [Function.comp_assoc, hρ, ← Function.comp_assoc, hφ, ← mul_assoc, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ (i : ℕ)), hs]

/-- The value with a point in front alternates in the other points. -/
theorem IsAlternating.cons {φ : (Fin (n + 1) → E) → ℝ} (hφ : IsAlternating φ) (z : E) :
    IsAlternating fun v : Fin n → E => φ (Fin.cons z v) := fun v π => by
  have e : (Fin.cons z (v ∘ π) : Fin (n + 1) → E) =
      (Fin.cons z v : Fin (n + 1) → E) ∘ Perm.decomposeFin.symm (0, π) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Perm.decomposeFin_symm_apply_zero]
    · simp [Perm.decomposeFin_symm_apply_succ]
  show φ (Fin.cons z (v ∘ π)) = _
  rw [e, hφ, Perm.decomposeFin.symm_sign]
  simp

/-- Putting a point in front of a tuple without the entry at `p` is putting it at `p`. -/
theorem IsAlternating.apply_cons_succAbove {φ : (Fin (n + 1) → E) → ℝ} (hφ : IsAlternating φ)
    (z : E) (h : Fin (n + 1) → E) (p : Fin (n + 1)) :
    (-1 : ℝ) ^ (p : ℕ) * φ (Fin.cons z (h ∘ p.succAbove)) = φ (Function.update h p z) := by
  have e : (Fin.cons z (h ∘ p.succAbove) : Fin (n + 1) → E) =
      Function.update h p z ∘ ⇑p.cycleRange.symm := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [Fin.cycleRange_symm_zero]
    · simp [Fin.cycleRange_symm_succ, Fin.succAbove_ne]
  rw [e, hφ, Perm.sign_symm, Fin.sign_cycleRange]
  rcases Nat.even_or_odd (p : ℕ) with hp | hp <;> simp [hp.neg_one_pow]

/-- The coboundary at a tuple with `z` in front: the value at the tuple less the coboundary of
the values with `z` in front. -/
theorem coboundary_cons (φ : (Fin (n + 2) → E) → ℝ) (z : E) (h : Fin (n + 2) → E) :
    coboundary E (n + 1) φ (Fin.cons z h) =
      φ h - coboundary E n (fun v => φ (Fin.cons z v)) h := by
  rw [coboundary_apply, coboundary_apply, Fin.sum_univ_succ, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp [Fin.succAbove_zero]
  · refine sum_congr rfl fun i _ => ?_
    have e : ((Fin.cons z h : Fin (n + 3) → E) ∘ i.succ.succAbove) =
        Fin.cons z (h ∘ i.succAbove) := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · simp [Fin.succ_succAbove_succ]
    rw [e, Fin.val_succ, pow_succ]
    ring

/-- The coboundary of a coboundary vanishes. -/
theorem coboundary_coboundary : ∀ {n : ℕ} (ψ : (Fin (n + 1) → E) → ℝ) (u : Fin (n + 3) → E),
    coboundary E (n + 1) (coboundary E n ψ) u = 0
  | 0, ψ, u => by
    show ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) *
        ∑ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) * ψ ((u ∘ i.succAbove) ∘ j.succAbove) = 0
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Function.comp_assoc]
    have h : ∀ (e e' : Fin 1 → Fin 3), e 0 = e' 0 → ψ (u ∘ e) = ψ (u ∘ e') := fun e e' he => by
      rw [show e = e' from funext fun i => by rw [Subsingleton.elim i 0, he]]
    rw [h ((0 : Fin 3).succAbove ∘ (0 : Fin 2).succAbove) ![2] rfl,
      h ((0 : Fin 3).succAbove ∘ (1 : Fin 2).succAbove) ![1] rfl,
      h ((1 : Fin 3).succAbove ∘ (0 : Fin 2).succAbove) ![2] rfl,
      h ((1 : Fin 3).succAbove ∘ (1 : Fin 2).succAbove) ![0] rfl,
      h ((2 : Fin 3).succAbove ∘ (0 : Fin 2).succAbove) ![1] rfl,
      h ((2 : Fin 3).succAbove ∘ (1 : Fin 2).succAbove) ![0] rfl]
    norm_num
    linarith
  | n + 1, ψ, u => by
    obtain ⟨z, h, rfl⟩ : ∃ z h, u = Fin.cons z h := ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    have e : (fun v => coboundary E (n + 1) ψ (Fin.cons z v)) =
        ψ - coboundary E n (fun v => ψ (Fin.cons z v)) := funext fun v => coboundary_cons ψ z v
    rw [coboundary_cons, e, map_sub, Pi.sub_apply, coboundary_coboundary (n := n), sub_zero,
      sub_self]

end SimplicialCochain
