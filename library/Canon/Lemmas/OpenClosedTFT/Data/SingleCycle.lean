/-
Boundary cycles under gluing of intervals of two surfaces.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Gluing two boundary cycles into one

Taking a point out of a permutation keeps the other points of a cycle on one cycle. Gluing an
interval of one cycle to an interval of another gives a single cycle, and no window unless both
cycles consist of the glued interval alone.

## Main statements

* `OpenClosedTFT.SurfaceDatum.sameCycle_bypass`.
* `OpenClosedTFT.SurfaceDatum.sameCycle_gluedSucc_sum`: two cycles glue to one.
* `OpenClosedTFT.SurfaceDatum.newWindows_sum_eq_zero`.
* `OpenClosedTFT.SurfaceDatum.exists_finRotate_conj`: a single cycle is a rotation.
-/

open Equiv

namespace OpenClosedTFT.SurfaceDatum

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Taking a point out of a cycle leaves the other points on one cycle. -/
theorem sameCycle_bypass [Finite α] (π : Perm α) {a x y : α} (h : π.SameCycle x y) (hx : x ≠ a)
    (hy : y ≠ a) : (bypass π a).SameCycle x y := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  clear h
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    match i with
    | 0 => exact ⟨0, by simpa using hi⟩
    | j + 1 =>
      rw [pow_succ, Perm.mul_apply] at hi
      by_cases h : π x = a
      · match j with
        | 0 => exact absurd (hi.symm.trans h) hy
        | l + 1 =>
          rw [pow_succ, Perm.mul_apply, h] at hi
          have ha : π a ≠ a := fun he => hx (π.injective (h.trans he.symm))
          have h' := ih l (by omega) ha hi
          rw [← bypass_of_apply_eq π h] at h'
          exact Perm.sameCycle_apply_left.1 h'
      · have h' := ih j (by omega) h hi
        rw [← bypass_of_apply_ne π h hx] at h'
        exact Perm.sameCycle_apply_left.1 h'

variable (σ : Perm α) (τ : Perm β) (a : α) (b : β)

/-- Off the glued interval, the joined successor is the old one on the first surface. -/
theorem jump_sum_inl {u : α} (h : u ≠ a) :
    jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b) (Sum.inl u) = Sum.inl (σ u) := by
  simp [jump, swap_apply_of_ne_of_ne, h]

/-- Off the glued interval, the joined successor is the old one on the second surface. -/
theorem jump_sum_inr {v : β} (h : v ≠ b) :
    jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b) (Sum.inr v) = Sum.inr (τ v) := by
  simp [jump, swap_apply_of_ne_of_ne, h]

variable [Finite α] [Finite β]

/-- Two single cycles are joined to one. -/
theorem sameCycle_jump_sum (hσ : ∀ u, σ.SameCycle u a) (hτ : ∀ v, τ.SameCycle v b) (x y : α ⊕ β) :
    (jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b)).SameCycle x y := by
  suffices h : ∀ z, (jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b)).SameCycle z (Sum.inl a) from
    (h x).trans (h y).symm
  have hl : ∀ (i : ℕ) (u : α), (σ ^ i) u = a →
      (jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b)).SameCycle (Sum.inl u) (Sum.inl a) := by
    intro i
    induction i with
    | zero => intro u hu; exact ⟨0, by simpa using hu⟩
    | succ i ih =>
      intro u hu
      by_cases h : u = a
      · exact ⟨0, by simp [h]⟩
      · rw [pow_succ, Perm.mul_apply] at hu
        have h' := ih _ hu
        rw [← jump_sum_inl σ τ a b h] at h'
        exact Perm.sameCycle_apply_left.1 h'
  have hr : ∀ (i : ℕ) (v : β), (τ ^ i) v = b →
      (jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b)).SameCycle (Sum.inr v) (Sum.inr b) := by
    intro i
    induction i with
    | zero => intro v hv; exact ⟨0, by simpa using hv⟩
    | succ i ih =>
      intro v hv
      by_cases h : v = b
      · exact ⟨0, by simp [h]⟩
      · rw [pow_succ, Perm.mul_apply] at hv
        have h' := ih _ hv
        rw [← jump_sum_inr σ τ a b h] at h'
        exact Perm.sameCycle_apply_left.1 h'
  rintro (u | v)
  · obtain ⟨i, hi⟩ := (hσ u).exists_nat_pow_eq
    exact hl i u hi
  · obtain ⟨i, hi⟩ := (hτ v).exists_nat_pow_eq
    obtain ⟨j, hj⟩ := (hσ (σ a)).exists_nat_pow_eq
    refine (hr i v hi).trans (Perm.sameCycle_apply_left.1 ?_)
    have hb : jump (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b) (Sum.inr b) = Sum.inl (σ a) := by
      simp [jump]
    rw [hb]
    exact hl j _ hj

/-- Gluing two single cycles leaves the other intervals on a single cycle. -/
theorem sameCycle_gluedSucc_sum (hσ : ∀ u, σ.SameCycle u a) (hτ : ∀ v, τ.SameCycle v b)
    {x y : α ⊕ β} (hx : x ≠ Sum.inl a ∧ x ≠ Sum.inr b) (hy : y ≠ Sum.inl a ∧ y ≠ Sum.inr b) :
    (gluedSucc (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b)).SameCycle x y :=
  sameCycle_bypass _ (sameCycle_bypass _ (sameCycle_jump_sum σ τ a b hσ hτ x y) hx.1 hy.1) hx.2 hy.2

omit [Finite α] [Finite β] in
/-- Gluing two cycles makes no window unless both are fixed points. -/
theorem newWindows_sum_eq_zero (h : σ a ≠ a ∨ τ b ≠ b) :
    newWindows (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b) = 0 := by
  by_cases hσ : σ a = a
  · have hτ := h.resolve_left (not_not.2 hσ)
    simp [newWindows, bypass, jump, hσ, hτ]
  · simp [newWindows, bypass, jump, swap_apply_def, hσ]

omit [Finite α] [Finite β] in
/-- Gluing two cycles of length one makes one window. -/
theorem newWindows_sum_eq_one (hσ : σ a = a) (hτ : τ b = b) :
    newWindows (Perm.sumCongr σ τ) (Sum.inl a) (Sum.inr b) = 1 := by
  simp [newWindows, bypass, jump, hσ, hτ]

omit [DecidableEq α] [DecidableEq β] [Finite β] in
/-- A permutation with a single cycle is a rotation. -/
theorem exists_finRotate_conj (σ : Perm α) [Nonempty α] (h : ∀ x y, σ.SameCycle x y) :
    ∃ f : Fin (Nat.card α) ≃ α, f.permCongr (finRotate _) = σ := by
  classical
  let a := Classical.arbitrary α
  obtain ⟨p, hp⟩ : ∃ p, p = Function.minimalPeriod σ a := ⟨_, rfl⟩
  have hper : a ∈ Function.periodicPts σ :=
    Function.Injective.mem_periodicPts σ.injective a
  have hp0 : 0 < p := hp ▸ Function.minimalPeriod_pos_of_mem_periodicPts hper
  let g : Fin p → α := fun i => σ^[i] a
  have hinj : Function.Injective g := fun i j hij => Fin.ext <|
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hp ▸ i.2) (hp ▸ j.2)).1 hij
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨i, hi⟩ := (h a x).exists_nat_pow_eq
    refine ⟨⟨i % p, Nat.mod_lt _ hp0⟩, ?_⟩
    show σ^[i % p] a = x
    rw [hp, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hi]
  have hcard : Nat.card α = p := by
    rw [← Nat.card_eq_of_bijective g ⟨hinj, hsurj⟩, Nat.card_fin]
  rw [hcard]
  have hbij : Function.Bijective g := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective g hbij, Equiv.ext fun x => ?_⟩
  obtain ⟨i, rfl⟩ := hsurj x
  rw [Equiv.permCongr_apply, Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
  show σ^[(finRotate (m + 1) i : ℕ)] a = σ (σ^[i] a)
  rw [finRotate_apply, Fin.val_add_one, ← Function.iterate_succ_apply' σ i a]
  split_ifs with hi
  · rw [hi, Fin.val_last, show m.succ = Function.minimalPeriod σ a from hp,
      Function.iterate_minimalPeriod, Function.iterate_zero_apply]
  · rfl

end OpenClosedTFT.SurfaceDatum
