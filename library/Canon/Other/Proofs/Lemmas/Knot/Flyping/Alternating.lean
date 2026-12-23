import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The chain of two involutions through a fixed point

Two involutions of a finite set, one without fixed points, join a fixed point of the other to
exactly one more fixed point, along a chain that can be coloured alternately.
-/

namespace Canon.Flyping

open Function

/-- Through a fixed point `e` of the involution `ρ`, the class for `ρ` and a fixed point free
involution `μ` has a sign that `μ` changes and `ρ` keeps, and has one more fixed point of `ρ`. -/
theorem exists_alternating {X : Type*} [Finite X] {μ ρ : X → X} (hμ : Involutive μ)
    (hne : ∀ x, μ x ≠ x) (hρ : Involutive ρ) {e : X} (he : ρ e = e) :
    ∃ t : X → ℤ, (∀ x, t (μ x) = -t x) ∧ (∀ x, t (ρ x) = t x) ∧
      (∀ x, t x ≠ 0 ↔ Relation.EqvGen (fun a b => μ a = b ∨ ρ a = b) e x) ∧
      (∀ x, t x ≠ 0 → t x = 1 ∨ t x = -1) ∧
      ∃ e', e' ≠ e ∧ ρ e' = e' ∧ t e' ≠ 0 ∧ ∀ x, ρ x = x → t x ≠ 0 → x = e ∨ x = e' := by
  classical
  set π : Equiv.Perm X := hρ.toPerm * hμ.toPerm with hπ
  have happ : ∀ x, π x = ρ (μ x) := fun x => rfl
  set g : ℤ → X := fun i => (π ^ i) e with hg
  have hstep : ∀ i, g (i + 1) = ρ (μ (g i)) := fun i => by
    rw [← happ, hg]; simp only [add_comm i 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hneg : ∀ i, ρ (g i) = g (-i) := fun i => by
    have hconj : hρ.toPerm * π * hρ.toPerm⁻¹ = π⁻¹ := by
      refine eq_inv_of_mul_eq_one_left (Equiv.ext fun x => ?_)
      simp [π, hρ _, hμ _, Equiv.Perm.inv_def]
    have h := congrArg (fun p : Equiv.Perm X => (p ^ i) e) hconj
    simp only [conj_zpow, inv_zpow'] at h
    simp only [hg, zpow_neg]
    simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, he] using h
  have hmate : ∀ i, μ (g i) = g (-(i + 1)) := fun i => by
    rw [← hneg, hstep, hρ]
  set m := MulAction.period π e
  have hiff : ∀ i j, g i = g j ↔ (m : ℤ) ∣ i - j := fun i j => by
    rw [← MulAction.zpow_smul_eq_iff_period_dvd (G := Equiv.Perm X), Equiv.Perm.smul_def]
    conv_rhs => rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply]
    rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := by
    rcases Nat.even_or_odd' m with ⟨k, h | h⟩
    · exact ⟨k, h⟩
    · refine absurd ((hiff (-((k : ℤ) + 1)) k).2 ⟨-1, by rw [h]; push_cast; ring⟩) ?_
      rw [← hmate]
      exact hne _
  have hk0 : 0 < k := by
    obtain ⟨n, hn0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite π)
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · have hd := (hiff (n : ℤ) 0).1 (by simp [hg, zpow_natCast, hn])
      rw [hk, h0] at hd
      simp at hd
      omega
    · exact h0
  set t : X → ℤ := fun x => if h : ∃ i, g i = x then (if Even h.choose then 1 else -1) else 0
    with ht
  have htg : ∀ i, t (g i) = if Even i then 1 else -1 := fun i => by
    have h : ∃ j, g j = g i := ⟨i, rfl⟩
    obtain ⟨q, hq⟩ := (hiff _ _).1 h.choose_spec
    have hev : Even h.choose ↔ Even i := by
      rw [show h.choose = i + 2 * ((k : ℤ) * q) by rw [hk] at hq; push_cast at hq; linarith]
      simp [Int.even_add]
    simp [ht, dif_pos h, hev]
  have hsupp : ∀ x, t x ≠ 0 ↔ ∃ i, g i = x := fun x => by
    refine ⟨fun h => by_contra fun hc => h (dif_neg hc), ?_⟩
    rintro ⟨i, rfl⟩
    rw [htg]
    split_ifs <;> simp
  have hout : ∀ {x}, (¬∃ i, g i = x) → t x = 0 := fun h => dif_neg h
  refine ⟨t, fun x => ?_, fun x => ?_, fun x => (hsupp x).trans ⟨?_, fun h => ?_⟩, fun x hx => ?_,
    g k, ?_, ?_, (hsupp _).2 ⟨_, rfl⟩, fun x hx hx' => ?_⟩
  · by_cases h : ∃ i, g i = x
    · obtain ⟨i, rfl⟩ := h
      rw [hmate, htg, htg]
      rcases Int.even_or_odd i with hi | hi <;> simp [hi, Int.not_even_iff_odd.2, parity_simps]
    · rw [hout h, hout, neg_zero]
      rintro ⟨i, hi⟩
      exact h ⟨-(i + 1), by rw [← hmate, hi, hμ]⟩
  · by_cases h : ∃ i, g i = x
    · obtain ⟨i, rfl⟩ := h
      rw [hneg, htg, htg]
      simp
    · rw [hout h, hout]
      rintro ⟨i, hi⟩
      exact h ⟨-i, by rw [← hneg, hi, hρ]⟩
  · rintro ⟨i, rfl⟩
    induction i using Int.induction_on with
    | zero => simpa [hg] using Relation.EqvGen.refl e
    | succ i ih =>
      rw [hstep]
      exact ih.trans _ _ _ ((Relation.EqvGen.rel _ _ (.inl rfl)).trans _ _ _
        (.rel _ _ (.inr rfl)))
    | pred i ih =>
      refine ih.trans _ _ _ (Relation.EqvGen.symm _ _ ?_)
      have := hstep (-(i : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [this]
      exact (Relation.EqvGen.rel _ _ (.inl rfl)).trans _ _ _ (.rel _ _ (.inr rfl))
  · have key : ∀ a b, Relation.EqvGen (fun a b => μ a = b ∨ ρ a = b) a b →
        ((∃ i, g i = a) ↔ ∃ i, g i = b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · exact ⟨fun ⟨i, hi⟩ => ⟨-(i + 1), by rw [← hmate, hi]⟩,
            fun ⟨i, hi⟩ => ⟨-(i + 1), by rw [← hmate, hi, hμ]⟩⟩
        · exact ⟨fun ⟨i, hi⟩ => ⟨-i, by rw [← hneg, hi]⟩,
            fun ⟨i, hi⟩ => ⟨-i, by rw [← hneg, hi, hρ]⟩⟩
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ i₁ i₂ => exact i₁.trans i₂
    exact (key e x h).1 ⟨0, by simp [hg]⟩
  · obtain ⟨i, rfl⟩ := (hsupp x).1 hx
    rw [htg]
    split_ifs <;> simp
  · intro h
    obtain ⟨q, hq⟩ := (hiff (k : ℤ) 0).1 (by simpa [hg] using h)
    rw [hk] at hq
    push_cast at hq
    rcases le_or_gt q 0 with hq0 | hq0 <;> nlinarith
  · rw [hneg]
    exact (hiff _ _).2 ⟨-1, by rw [hk]; push_cast; ring⟩
  · obtain ⟨i, rfl⟩ := (hsupp x).1 hx'
    rw [hneg] at hx
    obtain ⟨q, hq⟩ := (hiff _ _).1 hx
    rw [hk] at hq
    push_cast at hq
    have hi : i = -((k : ℤ) * q) := by linarith
    obtain ⟨p, hp | hp⟩ := Int.even_or_odd' (-q)
    · left
      refine Eq.trans ((hiff i 0).2 ⟨p, ?_⟩) (by simp [hg])
      rw [hk]; push_cast
      linear_combination hi + (k : ℤ) * hp
    · right
      refine (hiff i k).2 ⟨p, ?_⟩
      rw [hk]; push_cast
      linear_combination hi + (k : ℤ) * hp

end Canon.Flyping
