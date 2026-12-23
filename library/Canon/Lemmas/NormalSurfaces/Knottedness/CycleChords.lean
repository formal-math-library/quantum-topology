/-
Disjoint chords across the cycles of a permutation.
-/
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Data.Fintype.Card

/-!
# Disjoint chords

Chords between points of the cycles of a permutation, no two crossing, cut the discs bounded by
the cycles: following the cycles and jumping along the chords gives at least one cycle more for
every chord.

## Main results

* `NormalSurfaces.Knottedness.two_mul_card_cycles_le_of_chords`.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

variable {α : Type*}

/-- `r` comes strictly after `p` and before `q` along the cycle of `p`. -/
def CycleBetween (σ : Perm α) (p q r : α) : Prop :=
  ∃ k, 0 < k ∧ σ^[k] p = r ∧ ∀ j ≤ k, σ^[j] p ≠ q

/-- Without crossing chords, a chord joins two points of one cycle of the permutation followed
by the other chords. -/
theorem sameCycle_of_chords [Finite α] [DecidableEq α] {σ A : Perm α} (hA : ∀ x, A (A x) = x)
    {a b : α} (hab : a ≠ b) (hAa : A a = b) (hσ : σ.SameCycle a b)
    (hsep : ∀ x y, A x ≠ x → A y ≠ y → CycleBetween σ x (A x) y →
      CycleBetween σ x (A x) (A y)) :
    (swap a b * A * σ).SameCycle a b := by
  classical
  set f := swap a b * A * σ with hf
  have hAb : A b = a := hAa ▸ hA a
  have hA' : ∀ z, z ≠ a → z ≠ b → swap a b (A z) = A z := fun z h₁ h₂ =>
    swap_apply_of_ne_of_ne (fun e => h₂ (by rw [← hA z, e, hAa]))
      fun e => h₁ (by rw [← hA z, e, hAb])
  have hex : ∃ k, σ^[k] a = b := by
    obtain ⟨k, hk⟩ := hσ.exists_nat_pow_eq
    exact ⟨k, by rw [← Perm.coe_pow, hk]⟩
  set m := Nat.find hex with hm
  have hmb : σ^[m] a = b := Nat.find_spec hex
  have hlt : ∀ j < m, σ^[j] a ≠ b := fun j hj => Nat.find_min hex hj
  have hinj : ∀ i j, i ≤ m → j ≤ m → σ^[i] a = σ^[j] a → i = j := by
    have : ∀ i j, i < j → j ≤ m → σ^[i] a ≠ σ^[j] a := fun i j hij hj e => by
      refine hlt (m - j + i) (by omega) ?_
      rw [iterate_add_apply, e, ← iterate_add_apply, Nat.sub_add_cancel hj, hmb]
    intro i j hi hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (this i j h hj)
    · exact h
    · exact absurd e.symm (this j i h hi)
  have hne : ∀ i, 0 < i → i < m → σ^[i] a ≠ a ∧ σ^[i] a ≠ b := fun i hi him =>
    ⟨fun e => hi.ne' (hinj i 0 him.le (Nat.zero_le _) e), hlt i him⟩
  have hpartner : ∀ i, 0 < i → i < m → A (σ^[i] a) ≠ σ^[i] a →
      ∃ k, 0 < k ∧ k < m ∧ A (σ^[i] a) = σ^[k] a := fun i hi him hmoved => by
    have hm1 : A a ≠ a := fun e => hab (e.symm.trans hAa)
    obtain ⟨k, hk, hke, hkb⟩ := hsep a _ hm1 hmoved
      ⟨i, hi, rfl, fun j hj => hAa ▸ hlt j (by omega)⟩
    refine ⟨k, hk, ?_, hke.symm⟩
    by_contra hge
    exact hkb m (not_lt.1 hge) (hAa ▸ hmb)
  let Q : ℕ → Prop := fun i => ∀ p q, 0 < p → p ≤ i → i < q → q < m → A (σ^[p] a) ≠ σ^[q] a
  let T := (Finset.range m).filter fun i => Q i ∧ f.SameCycle a (σ^[i] a)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => hab (by rw [← hmb, e]; rfl)
  have hT : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm0,
    fun p q hp hp' => absurd hp (by omega), Perm.SameCycle.refl _ _⟩⟩
  set i := T.max' hT with hidef
  obtain ⟨hi, hQ, hcyc⟩ := Finset.mem_filter.1 (T.max'_mem hT)
  rw [← hidef] at hi hQ hcyc
  have him : i < m := Finset.mem_range.1 hi
  have hmax : ∀ j, i < j → j < m → Q j → ¬ f.SameCycle a (σ^[j] a) := fun j hij hjm hQj hc => by
    have := T.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_range.2 hjm, hQj, hc⟩)
    omega
  have hstep : f.SameCycle a (f (σ^[i] a)) := hcyc.trans ⟨1, by simp⟩
  have hfi : f (σ^[i] a) = swap a b (A (σ^[i + 1] a)) := by
    simp [hf, iterate_succ_apply']
  rcases (show i + 1 ≤ m from him).lt_or_eq with h | h
  · exfalso
    obtain ⟨hna, hnb⟩ := hne (i + 1) (by omega) h
    rw [hfi, hA' _ hna hnb] at hstep
    by_cases hfix : A (σ^[i + 1] a) = σ^[i + 1] a
    · refine hmax (i + 1) (by omega) h (fun p q hp hpi hiq hq e => ?_) (hfix ▸ hstep)
      rcases hpi.lt_or_eq with h' | h'
      · exact hQ p q hp (by omega) (by omega) hq e
      · rw [h', hfix] at e
        have := hinj _ _ h.le hq.le e
        omega
    obtain ⟨j, hj0, hjm, hj⟩ := hpartner (i + 1) (by omega) h hfix
    have hback : A (σ^[j] a) = σ^[i + 1] a := by rw [← hj, hA]
    rcases lt_trichotomy j (i + 1) with h' | h' | h'
    · exact hQ j (i + 1) hj0 (by omega) (by omega) h hback
    · exact hfix (by rw [hj, h'])
    refine hmax j (by omega) hjm (fun p q hp hpj hjq hq e => ?_) (hj ▸ hstep)
    have hpq : A (σ^[p] a) ≠ σ^[p] a := fun e' => by
      have := hinj _ _ (by omega) hq.le (e'.symm.trans e)
      omega
    rcases le_or_gt p i with h₁ | h₁
    · exact hQ p q hp h₁ (by omega) hq e
    rcases eq_or_ne p (i + 1) with rfl | h₂
    · have := hinj _ _ hjm.le hq.le (hj.symm.trans e)
      omega
    rcases hpj.lt_or_eq with h₃ | rfl
    · -- the chord from `i + 1` to `j` separates `p` from `q`
      obtain ⟨k, hk, hke, hkj⟩ := hsep (σ^[i + 1] a) (σ^[p] a) hfix hpq
        ⟨p - (i + 1), by omega, by rw [← iterate_add_apply]; congr; omega, fun t ht e' => by
          rw [hj, ← iterate_add_apply] at e'
          have := hinj _ _ (by omega) hjm.le e'
          omega⟩
      rw [hj] at hkj
      rw [e, ← iterate_add_apply] at hke
      rcases le_or_gt (j - (i + 1)) k with h₄ | h₄
      · exact hkj (j - (i + 1)) h₄ (by rw [← iterate_add_apply]; congr; omega)
      · have := hinj _ _ (by omega) hq.le hke
        omega
    · have := hinj _ _ h.le hq.le (hback.symm.trans e)
      omega
  · rwa [hfi, h, hmb, hAb, swap_apply_left] at hstep

/-- **Disjoint chords cut discs.** Jumping along disjoint chords of the cycles of a permutation
gives at least one more cycle for every chord. -/
theorem two_mul_card_cycles_le_of_chords [Finite α] {σ A : Perm α} (hA : ∀ x, A (A x) = x)
    (hσ : ∀ x, σ.SameCycle x (A x))
    (hsep : ∀ x y, A x ≠ x → A y ≠ y → CycleBetween σ x (A x) y →
      CycleBetween σ x (A x) (A y)) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid σ)) + Nat.card {x // A x ≠ x} ≤
      2 * Nat.card (Quotient (Perm.SameCycle.setoid (A * σ))) := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ (n : ℕ) (A : Perm α), (∀ x, A (A x) = x) → (∀ x, σ.SameCycle x (A x)) →
      (∀ x y, A x ≠ x → A y ≠ y → CycleBetween σ x (A x) y → CycleBetween σ x (A x) (A y)) →
      A.support.card = n →
      2 * Nat.card (Quotient (Perm.SameCycle.setoid σ)) + n ≤
        2 * Nat.card (Quotient (Perm.SameCycle.setoid (A * σ))) by
    refine le_of_eq_of_le ?_ (this _ A hA hσ hsep rfl)
    rw [Nat.card_eq_fintype_card (α := {x // A x ≠ x}), Fintype.card_subtype]
    rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hσ hsep hn
    rcases A.support.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · rw [Perm.support_eq_empty_iff] at h0
      subst h0
      simp at hn
      simp [← hn]
    rw [Perm.mem_support] at ha
    set b := A a with hb
    have hAb : A b = a := hA a
    set A' := swap a b * A with hA'
    have happ : ∀ z, A' z = if z = a ∨ z = b then z else A z := fun z => by
      simp only [hA', Perm.mul_apply]
      split_ifs with h
      · rcases h with rfl | rfl
        · exact swap_apply_right _ _
        · rw [hAb, swap_apply_left]
      · push Not at h
        exact swap_apply_of_ne_of_ne (fun e => h.2 (by rw [← hA z, e]))
          fun e => h.1 (by rw [← hA z, e, hAb])
    have hmoved : ∀ z, A' z ≠ z → z ≠ a ∧ z ≠ b ∧ A' z = A z := fun z hz => by
      rw [happ] at hz ⊢
      split_ifs at hz ⊢ with h
      · exact absurd rfl hz
      · push Not at h
        exact ⟨h.1, h.2, rfl⟩
    have hA'A' : ∀ z, A' (A' z) = z := fun z => by
      by_cases hz : A' z = z
      · rw [hz, hz]
      · obtain ⟨h₁, h₂, h₃⟩ := hmoved z hz
        rw [h₃, happ, if_neg (by
          rintro (e | e)
          · exact h₂ (by rw [← hA z, e])
          · exact h₁ (by rw [← hA z, e, hAb])), hA]
    have hsupp : A'.support = (A.support.erase a).erase b := by
      ext z
      simp only [Perm.mem_support, Finset.mem_erase, happ]
      split_ifs with h
      · rcases h with rfl | rfl <;> simp
      · push Not at h
        simp [h.1, h.2]
    have hcard : A'.support.card + 2 = n := by
      rw [hsupp, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Perm.mem_support.2 ha), hn]
      · have : 2 ≤ n := hn ▸ by
          refine le_trans ?_ (Finset.card_le_card (s := ({a, b} : Finset α)) ?_)
          · rw [Finset.card_pair ha.symm]
          · simp [Finset.insert_subset_iff, hAb, ha.symm, show A a ≠ a from ha]
        omega
      · simp [hAb, ha, ha.symm]
    have := ih _ (by omega) A' hA'A' (fun z => by
        by_cases hz : A' z = z
        · rw [hz]
        · rw [(hmoved z hz).2.2]; exact hσ z)
      (fun x y hx hy hxy => by
        obtain ⟨hxa, hxb, hx'⟩ := hmoved x hx
        obtain ⟨hya, hyb, hy'⟩ := hmoved y hy
        rw [hx'] at hxy ⊢
        rw [hy']
        exact hsep x y (hx' ▸ hx) (hy' ▸ hy) hxy) rfl
    have hsc : (A' * σ).SameCycle a b := sameCycle_of_chords hA ha.symm rfl (hσ a) hsep
    have hback : swap a b * (A' * σ) = A * σ := by
      rw [hA', ← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]
    have hsplit := Perm.card_cycles_swap_mul_of_sameCycle (A' * σ) hsc ha.symm
    rw [hback] at hsplit
    omega

end NormalSurfaces.Knottedness
