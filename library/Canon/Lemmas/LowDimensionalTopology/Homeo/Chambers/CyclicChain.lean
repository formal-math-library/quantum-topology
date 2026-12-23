/-
A connected family of members with two sides each, glued side to side, is one cycle.
-/
import Mathlib.Data.Finite.Prod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Ring

/-!
# Cyclic chains

Members with two sides each, of two kinds, are glued along their sides, every side to one of a
member of the other kind.  When no proper part is closed under the gluing they form one cycle,
which is numbered by the integers modulo its even length.

## Main results

* `LowDimensionalTopology.Chambers.exists_cycle_of_glue`: the numbering.

This file contains auxiliary lemmas only.
-/

open Function

namespace LowDimensionalTopology.Chambers

/-- **A connected gluing of members with two sides is one cycle.**  The numbering starts at a
member of the first kind and `o i` is the side towards the member before. -/
theorem exists_cycle_of_glue {κ : Type*} [Finite κ] [Nonempty κ] (kind : κ → Bool)
    (glue : κ × Bool → κ × Bool) (hinv : Involutive glue)
    (hkind : ∀ x, kind (glue x).1 = !kind x.1)
    (hconn : ∀ s : Set κ, s.Nonempty → (∀ x, x.1 ∈ s → (glue x).1 ∈ s) → ∀ k, k ∈ s) :
    ∃ (L : ℕ) (e : ℤ → κ) (o : ℤ → Bool), 0 < L ∧
      (∀ i, e (i + (2 * L : ℕ)) = e i ∧ o (i + (2 * L : ℕ)) = o i) ∧
      (∀ i j, e i = e j ↔ ((2 * L : ℕ) : ℤ) ∣ i - j) ∧ Surjective e ∧
      (∀ i, kind (e i) = true ↔ Even i) ∧
      ∀ i, glue (e i, !o i) = (e (i + 1), o (i + 1)) := by
  classical
  let g : Equiv.Perm (κ × Bool) := hinv.toPerm
  let a : Equiv.Perm (κ × Bool) := (Equiv.refl κ).prodCongr (Involutive.toPerm not Bool.not_not)
  let σ : Equiv.Perm (κ × Bool) := g * a
  have hσ : ∀ x, σ x = glue (x.1, !x.2) := fun _ => rfl
  have ha : ∀ y, a y = (y.1, !y.2) := fun _ => rfl
  have haa : ∀ x, a (a x) = x := fun x => by simp [ha]
  have hane : ∀ x, a x ≠ x := fun x h => by
    have := congrArg Prod.snd h
    simp [ha] at this
  obtain ⟨k₀, hk₀⟩ : ∃ k, kind k = true := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    cases h : kind k with
    | true => exact ⟨k, h⟩
    | false => exact ⟨(glue (k, false)).1, by rw [hkind, h]; rfl⟩
  set x₀ : κ × Bool := (k₀, false)
  set P := minimalPeriod σ x₀
  have hper : σ^[P] x₀ = x₀ := isPeriodicPt_minimalPeriod _ _
  have hP : 0 < P := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x₀)
  let x : ℤ → κ × Bool := fun i => (σ ^ i) x₀
  have hsucc : ∀ i, σ (x i) = x (i + 1) := fun i => by
    show σ ((σ ^ i) x₀) = (σ ^ (i + 1)) x₀
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
  have hxP : (σ ^ (P : ℤ)) x₀ = x₀ := by rwa [zpow_natCast, Equiv.Perm.coe_pow]
  have hperiod : ∀ i, x (i + P) = x i := fun i => by
    show (σ ^ (i + P)) x₀ = (σ ^ i) x₀
    rw [zpow_add, Equiv.Perm.mul_apply, hxP]
  have heq : ∀ i j, x i = x j ↔ (P : ℤ) ∣ i - j := fun i j => by
    have h1 : x i = x j ↔ (σ ^ (i - j)) x₀ = x₀ := by
      show (σ ^ i) x₀ = (σ ^ j) x₀ ↔ _
      rw [show i = j + (i - j) by ring, zpow_add, Equiv.Perm.mul_apply,
        (σ ^ j).injective.eq_iff]
      simp
    rw [h1]
    refine ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
    · rw [← Int.emod_add_mul_ediv (i - j) P, zpow_add, Equiv.Perm.mul_apply, zpow_mul,
        Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hxP] at h
      have h0 := Int.emod_nonneg (i - j) (show (P : ℤ) ≠ 0 by omega)
      have hlt := Int.emod_lt_of_pos (i - j) (show (0 : ℤ) < P by omega)
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hm, zpow_natCast, Equiv.Perm.coe_pow] at h
      by_contra hdvd
      have hm0 : m ≠ 0 := fun h' => hdvd (Int.dvd_of_emod_eq_zero (by rw [hm, h']; rfl))
      have := IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero hm0) h
      omega
    · rw [hc, zpow_mul]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hxP c
  have hkindx : ∀ i, kind (x i).1 = true ↔ Even i := fun i => by
    induction i using Int.induction_on with
    | zero => simpa [x, x₀] using hk₀
    | succ n ih =>
      rw [← hsucc, hσ, hkind, Bool.not_eq_true', Int.even_add_one, ← ih, Bool.not_eq_true]
    | pred n ih =>
      have h := hsucc (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, hσ, hkind, Bool.not_eq_true'] at ih
      rw [Int.even_sub_one, ← ih, Bool.not_eq_false]
  obtain ⟨L, hL⟩ : Even P := by
    have := (hkindx ((0 : ℤ) + P)).1 (by rw [hperiod]; exact (hkindx 0).2 (by simp))
    simpa using this
  have hP2 : ((2 * L : ℕ) : ℤ) = P := by omega
  -- the turn of a point is never on its cycle
  have haσ : ∀ y, σ (a (σ y)) = a y := fun y => by
    show g (a (a (g (a y)))) = a y
    rw [haa]
    exact hinv _
  have hflip : ∀ (n : ℕ) y, (σ ^ n) (a ((σ ^ n) y)) = a y := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      calc (σ ^ (n + 1)) (a ((σ ^ (n + 1)) y))
          = (σ ^ n) (σ (a (σ ((σ ^ n) y)))) := by
            conv_lhs => arg 2; arg 2; rw [pow_succ']
            rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
            rfl
        _ = a y := by rw [haσ, ih]
  have hoff : ∀ i j, (x i).1 = (x j).1 → x i = x j := fun i j h => by
    by_contra hne
    have hxa : x j = a (x i) := Prod.ext h.symm (by
      have h2 : (x i).2 ≠ (x j).2 := fun e => hne (Prod.ext h e)
      revert h2
      show (x i).2 ≠ (x j).2 → (x j).2 = !(x i).2
      cases (x i).2 <;> cases (x j).2 <;> simp)
    obtain ⟨m, hm⟩ : Even (j - i) := by
      rw [Int.even_sub, ← hkindx, ← hkindx, h]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∃ c : ℤ, m = n + P * c := by
      refine ⟨(m % P).toNat, m / P, ?_⟩
      have h0 := Int.emod_nonneg m (show (P : ℤ) ≠ 0 by omega)
      have := Int.emod_add_mul_ediv m P
      omega
    obtain ⟨c, hc⟩ := hn
    have hxj : x j = (σ ^ n) ((σ ^ n) (x i)) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← zpow_natCast, Nat.cast_add]
      show x j = (σ ^ ((n : ℤ) + n)) ((σ ^ i) x₀)
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      refine (heq _ _).2 ⟨2 * c, ?_⟩
      have hji : j = i + (m + m) := by omega
      rw [hji, hc]
      ring
    refine hane ((σ ^ n) (x i)) ((σ ^ n).injective ?_)
    rw [hflip, ← hxj, hxa]
  refine ⟨L, fun i => (x i).1, fun i => (x i).2, by omega, fun i => ?_, fun i j => ?_, ?_,
    hkindx, fun i => (hσ (x i)).symm.trans (hsucc i)⟩
  · rw [hP2]
    exact ⟨congrArg Prod.fst (hperiod i), congrArg Prod.snd (hperiod i)⟩
  · rw [hP2, ← heq]
    exact ⟨hoff i j, congrArg Prod.fst⟩
  · refine hconn (Set.range fun i => (x i).1) ⟨_, 0, rfl⟩ ?_
    rintro ⟨k, b⟩ ⟨i, rfl : (x i).1 = k⟩
    by_cases hb : b = (x i).2
    · refine ⟨i - 1, ?_⟩
      show (x (i - 1)).1 = _
      have h := hsucc (i - 1)
      rw [sub_add_cancel] at h
      rw [show ((x i).1, b) = σ (x (i - 1)) by rw [h, hb], hσ, hinv]
    · refine ⟨i + 1, ?_⟩
      show (x (i + 1)).1 = _
      rw [← hsucc, hσ, show b = !(x i).2 by cases b <;> cases h : (x i).2 <;> simp_all]

end LowDimensionalTopology.Chambers
