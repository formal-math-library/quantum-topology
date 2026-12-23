import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range

/-!
# Closed lists cut into bands

A closed list without repetition passes marked points `m 0, …, m (n - 1)`; its steps carry
numbers, steps at `m i` being numbered `i` or `i + 1`, and the number changes exactly at the marked
points. Then the list passes the marked points in order and is cut by them into bands.

## Main results

* `List.exists_bands`
-/

namespace List

variable {β : Type*} {n : ℕ} {m : ℕ → β} {band : β → β → ℕ}

/-- The first marked point of a list, with the numbers of the steps up to it. -/
private theorem exists_first_marked (L : List β)
    (hkeep : ∀ a b c, [a, b, c] <:+: L → (∀ i < n, b ≠ m i) → band b c = band a b) :
    ∀ (s : List β) (a : β), a :: s <:+: L → (∃ z ∈ s, ∃ i < n, z = m i) →
      ∀ B, (∀ b, [a, b] <+: a :: s → band a b = B) →
      ∃ q a' s', ∃ i < n, s = q ++ m i :: s' ∧ (∀ z ∈ q, ∀ j < n, z ≠ m j) ∧
        [a', m i] ++ s' <:+ a :: s ∧ band a' (m i) = B ∧
        IsChain (fun x y => band x y = B) (a :: q ++ [m i]) := by
  intro s
  induction s with
  | nil => simp
  | cons b s ih =>
    intro a hin hex B hB
    have hab : band a b = B := hB b ⟨s, rfl⟩
    by_cases hb : ∃ i < n, b = m i
    · obtain ⟨i, hi, rfl⟩ := hb
      exact ⟨[], a, s, i, hi, rfl, by simp, by simp, hab, isChain_pair.2 hab⟩
    push Not at hb
    have hex' : ∃ z ∈ s, ∃ i < n, z = m i := by
      obtain ⟨z, hz, i, hi, rfl⟩ := hex
      rcases mem_cons.1 hz with rfl | hz
      exacts [absurd rfl (hb i hi), ⟨_, hz, i, hi, rfl⟩]
    obtain ⟨q, a', s', i, hi, rfl, hq, hsuf, hlast, hch⟩ := ih b
      ((suffix_cons a _).isInfix.trans hin) hex' B fun c hc => by
        obtain ⟨u, hu⟩ := hc
        exact (hkeep a b c (IsInfix.trans ⟨[], u, by simp [← hu]⟩ hin) hb).trans hab
    exact ⟨b :: q, a', s', i, hi, rfl, by simpa using ⟨hb, hq⟩,
      hsuf.trans (suffix_cons a _), hlast, hch.cons_cons hab⟩

/-- A closed list, without repetition, whose step numbers change just at marked points and are
there `i` and `i + 1`, is cut by the marked points, met in order, into bands. -/
theorem exists_bands (hn : 2 ≤ n) {t : List β} (hnd : (m 0 :: t).Nodup)
    (hmem : ∀ i, 0 < i → i < n → m i ∈ t) (hinj : ∀ i < n, ∀ j < n, m i = m j → i = j)
    (hmark : ∀ a b, [a, b] <:+: m 0 :: t ++ [m 0] → ∀ i < n, (a = m i ∨ b = m i) →
      band a b = i ∨ band a b = (i + 1) % n)
    (hkeep : ∀ a b c, [a, b, c] <:+: m 0 :: t ++ [m 0] →
      (band b c = band a b ↔ ∀ i < n, b ≠ m i))
    (hfirst : ∀ b, [m 0, b] <+: m 0 :: t ++ [m 0] → band (m 0) b = 1)
    (hlast : ∀ a, [a, m 0] <:+ m 0 :: t ++ [m 0] → band a (m 0) = 0) :
    ∃ q : ℕ → List β, t ++ [m 0] = (range' 1 n).flatMap (fun k => q k ++ [m (k % n)]) ∧
      ∀ k, 1 ≤ k → k ≤ n → (∀ z ∈ q k, ∀ j < n, z ≠ m j) ∧
        IsChain (fun a b => band a b = k % n) (m ((k - 1) % n) :: q k ++ [m (k % n)]) := by
  classical
  set L := m 0 :: t ++ [m 0] with hL
  have hend : ∀ q s, q ++ m 0 :: s <:+ t ++ [m 0] → s = [] := by
    intro q s h
    rcases eq_nil_or_concat s with rfl | ⟨s', z, rfl⟩
    · rfl
    obtain ⟨p, hp⟩ := h
    have hp' : (p ++ q ++ m 0 :: s') ++ [z] = t ++ [m 0] := by
      rw [← hp]; simp
    have hm : m 0 ∈ t := by rw [← (append_inj' hp' rfl).1]; simp
    exact absurd hm (nodup_cons.1 hnd).1
  suffices key : ∀ d k s, n = k + d → 0 < d → s <:+ t ++ [m 0] → m k :: s <:+ L →
      (∀ i, k < i → i < n → m i ∈ s) → (∀ i, 0 < i → i ≤ k → m i ∉ s) → m 0 ∈ s →
      (∀ b, [m k, b] <+: m k :: s → band (m k) b = (k + 1) % n) →
      ∃ q : ℕ → List β, s = (range' (k + 1) d).flatMap (fun k => q k ++ [m (k % n)]) ∧
        ∀ j, k + 1 ≤ j → j ≤ n → (∀ z ∈ q j, ∀ i < n, z ≠ m i) ∧
          IsChain (fun a b => band a b = j % n) (m ((j - 1) % n) :: q j ++ [m (j % n)]) by
    obtain ⟨q, hq, hq'⟩ := key n 0 (t ++ [m 0]) (by omega) (by omega) suffix_rfl suffix_rfl
      (fun i h₁ h₂ => mem_append_left _ (hmem i h₁ h₂)) (fun i h₁ h₂ => by omega) (by simp)
      (fun b hb => by rw [hfirst b hb, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
    exact ⟨q, by simpa using hq, fun k h₁ h₂ => hq' k (by omega) h₂⟩
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro k s hnk _ hs hks hin hout hm0 hB
    have hk : k < n := by omega
    obtain ⟨q, a, s', i, hi, rfl, hq, hsuf, hband, hch⟩ := exists_first_marked (n := n) (m := m)
      (band := band) L (fun a b c h => (hkeep a b c h).2) s (m k) hks.isInfix
      ⟨m 0, hm0, 0, by omega, rfl⟩ _ hB
    have hai : [a, m i] <:+: L := ((infix_append [] [a, m i] s').trans
      (by simpa using hsuf.isInfix)).trans hks.isInfix
    have hiB := hmark a (m i) hai i hi (.inr rfl)
    rw [hband] at hiB
    have hik : i = (k + 1) % n := by
      by_contra hne
      have hki : i = k := by
        have h' := hiB.resolve_left (Ne.symm hne)
        have succ : ∀ j < n, (j + 1) % n = if j + 1 = n then 0 else j + 1 := fun j hj => by
          split_ifs with e
          · rw [e, Nat.mod_self]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [succ k hk, succ i hi] at h'
        split_ifs at h' <;> omega
      subst hki
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · -- coming back to the start at once
        obtain rfl := hend q s' hs
        have hsuf' : [a, m 0] <:+ L := (by simpa using hsuf : [a, m 0] <:+ _).trans hks
        rw [hlast a hsuf', Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hband
        omega
      · exact hout i hi0 le_rfl (by simp)
    rcases (show k + 1 = n ∨ k + 1 < n by omega) with h' | h'
    · have hi0 : i = 0 := by rw [hik, h', Nat.mod_self]
      subst hi0
      obtain rfl := hend q s' hs
      obtain rfl : d = 0 := by omega
      refine ⟨fun _ => q, by simp [h'], fun j h₁ h₂ => ?_⟩
      obtain rfl : j = k + 1 := by omega
      rw [Nat.add_sub_cancel, Nat.mod_eq_of_lt hk, h', Nat.mod_self]
      rw [h', Nat.mod_self] at hch
      exact ⟨hq, hch⟩
    · rw [Nat.mod_eq_of_lt h'] at hik hband hch
      subst hik
      have hne0 : m (k + 1) ≠ m 0 := fun e => by
        have := hinj _ h' 0 (by omega) e
        omega
      have hnds : (q ++ m (k + 1) :: s').Nodup := by
        obtain ⟨h0, ht⟩ := nodup_cons.1 hnd
        refine hs.sublist.nodup (nodup_append.2 ⟨ht, nodup_singleton _, fun z hz y hy e => h0 ?_⟩)
        rwa [← mem_singleton.1 hy, ← e]
      have hnq : m (k + 1) ∉ s' := (nodup_cons.1 (nodup_append.1 hnds).2.1).1
      have hm0' : m 0 ∈ s' := by
        rcases mem_append.1 hm0 with h | h
        · exact absurd rfl (hq _ h 0 (by omega))
        · exact (mem_cons.1 h).resolve_left (Ne.symm hne0)
      have hks' : m (k + 1) :: s' <:+ L := (suffix_cons a _).trans (hsuf.trans hks)
      obtain ⟨Q, hQ, hQ'⟩ := ih (k + 1) s' (by omega) (by omega)
        ((suffix_cons _ s').trans ((suffix_append q _).trans hs)) hks'
        (fun j h₁ h₂ => by
          rcases mem_append.1 (hin j (by omega) h₂) with h | h
          · exact absurd rfl (hq _ h j h₂)
          · exact (mem_cons.1 h).resolve_left fun e => by
              have := hinj _ h₂ _ h' e
              omega)
        (fun j h₁ h₂ => by
          rcases (show j ≤ k ∨ j = k + 1 by omega) with h | rfl
          · exact fun hj => hout j h₁ h (mem_append_right _ (mem_cons_of_mem _ hj))
          · exact hnq)
        hm0' fun b hb => by
          have hin3 : [a, m (k + 1), b] <:+: L := by
            obtain ⟨u, hu⟩ := hb
            refine (IsPrefix.isInfix ⟨u, ?_⟩).trans (hsuf.trans hks).isInfix
            simp only [cons_append, nil_append, cons.injEq, true_and] at hu ⊢
            exact hu
          have hab : [m (k + 1), b] <:+: L := hb.isInfix.trans hks'.isInfix
          refine (hmark _ b hab (k + 1) h' (.inl rfl)).resolve_left fun e => ?_
          exact (hkeep a _ b hin3).1 (e.trans hband.symm) (k + 1) h' rfl
      refine ⟨fun j => if j = k + 1 then q else Q j, ?_, fun j h₁ h₂ => ?_⟩
      · rw [range'_succ, flatMap_cons, hQ]
        simp only [if_true, Nat.mod_eq_of_lt h', append_assoc, singleton_append]
        congr 2
        refine flatMap_congr fun j hj => ?_
        rw [mem_range'_1] at hj
        simp [show j ≠ k + 1 by omega]
      · dsimp only
        rcases h₁.eq_or_lt with rfl | h₁
        · rw [if_pos rfl, Nat.add_sub_cancel, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h']
          exact ⟨hq, hch⟩
        · rw [if_neg (by omega)]
          exact hQ' j (by omega) h₂

end List
