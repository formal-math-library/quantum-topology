/-
The partners of an interior point of valence below four on a lightest surface.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.EulerCount
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GapOnce

/-!
# The partners of a point of low valence

On a lightest surface an interior point with partners in gaps and valence below four has two
partners, or three on three intervals of levels.  Their gaps are different from its own and from one
another, and of three one lies between the other two, seen from the point.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsMinimal.partners_cases`.
-/

namespace LowDimensionalTopology.Matching

open Finset

variable {n : ℕ} {R : Rim n}

/-- Of three points one separates the other two, seen from a fourth. -/
theorem Rim.exists_side_ne (R : Rim n) {x p q r : Point n} (hpx : p ≠ x) (hqx : q ≠ x)
    (hrx : r ≠ x) (hqp : q ≠ p) (hrp : r ≠ p) (hrq : r ≠ q) :
    R.side x p q ≠ R.side x p r ∨ R.side x q r ≠ R.side x q p ∨
      R.side x r p ≠ R.side x r q := by
  have h₁ := R.key_injective.ne hpx
  have h₂ := R.key_injective.ne hqx
  have h₃ := R.key_injective.ne hrx
  have h₄ := R.key_injective.ne hqp
  have h₅ := R.key_injective.ne hrp
  have h₆ := R.key_injective.ne hrq
  simp only [side]
  grind

namespace Sheet

variable [NeZero n] {S : Sheet R}

/-- **The partners of a point of low valence.** -/
theorem IsMinimal.partners_cases (hS : S.IsMinimal) {x : Fin n × ℤ} (hx : x ∈ S.pts)
    (hint : ∀ k, ∃ p, S.mate k (.inl x) = .inl p) (hv : S.valence x < 4) :
    (∃ y z : Fin n × ℤ, y.1 ≠ x.1 ∧ z.1 ≠ x.1 ∧ z.1 ≠ y.1 ∧
      (∀ k, S.mate k (.inl x) = .inl y ∨ S.mate k (.inl x) = .inl z) ∧
      (∃ k, S.mate k (.inl x) = .inl y) ∧ ∃ k, S.mate k (.inl x) = .inl z) ∨
    ∃ (k₁ : ZMod n) (t e : ℕ) (p q r : Fin n × ℤ), 0 < t ∧ t < e ∧ e < n ∧
      (∀ i < n, S.mate (k₁ + i) (.inl x) =
        if i < t then .inl p else if i < e then .inl q else .inl r) ∧
      p.1 ≠ x.1 ∧ q.1 ≠ x.1 ∧ r.1 ≠ x.1 ∧ q.1 ≠ p.1 ∧ r.1 ≠ p.1 ∧ r.1 ≠ q.1 ∧
      R.side (.inl x) (.inl p) (.inl q) ≠ R.side (.inl x) (.inl p) (.inl r) := by
  classical
  choose f hf using hint
  have hgap : ∀ k, (f k).1 ≠ x.1 := fun k e =>
    hS.mate_inl_ne (k := k) (g := x.1) (i := x.2) hx (f k).2
      (show S.mate k (.inl x) = _ by rw [hf, ← e])
  have hchange : ∀ k, S.IsBigon k (.inl x) ↔ f (k + 1) = f k := fun k => by
    simp [IsBigon, hf]
  have hdiff : ∀ k, f (k + 1) ≠ f k → (f (k + 1)).1 ≠ (f k).1 := fun k hne e => by
    have := hS.eq_of_mate_succ (k := k) hx (g := (f k).1) (i := (f k).2) (j := (f (k + 1)).2)
      (hf k) (by rw [hf, ← e])
    exact hne (Prod.ext e this.symm)
  set C := univ.filter fun k => ¬ S.IsBigon k (.inl x)
  have hC : ∀ k, k ∈ C ↔ f (k + 1) ≠ f k := fun k => by simp [C, hchange]
  obtain ⟨c, hc⟩ : C.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hall : ∀ j : ℕ, f (j : ZMod n) = f 0 := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have : f ((j : ZMod n) + 1) = f j := by_contra fun h => by
          simpa [hne] using (hC j).2 h
        rw [Nat.cast_succ, this, ih]
    have hall' : ∀ k, f k = f 0 := fun k => by rw [← ZMod.natCast_zmod_val k, hall]
    have hpx : f 0 ≠ x := fun e => hgap 0 (congrArg Prod.fst e)
    have hmem : ∀ k, (Sum.inl x : Point n) ∈ R.levelPts S.pts k := fun k =>
      (R.inl_mem_levelPts S.pts k).2 hx
    have hy : f 0 ∈ S.pts := (R.inl_mem_levelPts S.pts 0).1 (hf 0 ▸ S.mate_mem 0 _ (hmem 0))
    have hX : S.IsClosedPart {x, f 0} := by
      refine ⟨insert_subset hx (singleton_subset_iff.2 hy), fun k z hz => ?_⟩
      rcases mem_insert.1 hz with rfl | hz
      · exact ⟨f 0, by simp, by rw [hf, hall']⟩
      · obtain rfl := mem_singleton.1 hz
        exact ⟨x, by simp, by rw [← hall' k, ← hf, S.mate_mate k _ (hmem k)]⟩
    have hle : S.pts.card ≤ (S.pts \ {x, f 0}).card := hS.2 _ (isSpherical_erase hS.1 hX)
    rw [card_sdiff_of_subset hX.1, card_pair hpx.symm] at hle
    have := card_pos.2 ⟨x, hx⟩
    omega
  set k₁ := c + 1
  set g : ℕ → Fin n × ℤ := fun i => f (k₁ + i)
  have hgn : g n = g 0 := by simp [g]
  -- the places of the changes
  set O := C.image fun k => (k - k₁).val
  have hO : ∀ i < n, g (i + 1) ≠ g i → i ∈ O := fun i hi hne => mem_image.2
    ⟨k₁ + i, (hC _).2 (by simpa [g, add_assoc] using hne), by
      simp [ZMod.val_natCast_of_lt hi]⟩
  have hO' : ∀ i ∈ O, i < n ∧ g (i + 1) ≠ g i := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
    refine ⟨ZMod.val_lt _, ?_⟩
    simpa [g, ← add_assoc] using (hC k).1 hk
  have hlast : n - 1 ∈ O := hO _ (by have := NeZero.pos n; omega) (by
    rw [Nat.sub_add_cancel (NeZero.pos n), hgn]
    have : k₁ + ((n - 1 : ℕ) : ZMod n) = c := by
      rw [Nat.cast_sub (NeZero.pos n), ZMod.natCast_self, Nat.cast_one, zero_sub]
      exact add_neg_cancel_right c 1
    simpa [g, this, k₁] using (hC c).1 hc)
  have hcard : (O.erase (n - 1)).card ≤ 2 := by
    rw [card_erase_of_mem hlast]
    have h₁ : O.card ≤ C.card := card_image_le
    have h₂ : C.card < 4 := hv
    omega
  have hconst : ∀ a b, a ≤ b → b ≤ n → (∀ i ∈ O, i < a ∨ b ≤ i) → g b = g a := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ b hab ih =>
      intro hb hfree
      rw [← ih (by omega) fun i hi => (hfree i hi).imp_right fun h => by omega]
      by_contra hne
      rcases hfree b (hO b (by omega) hne) with h | h <;> omega
  have hrep : ∀ k, f k = g (k - k₁).val := fun k => by simp [g]
  rcases (by omega : (O.erase (n - 1)).card = 0 ∨ (O.erase (n - 1)).card = 1 ∨
    (O.erase (n - 1)).card = 2) with h | h | h
  · -- no further change: impossible
    exfalso
    refine (hO' _ hlast).2 ?_
    rw [Nat.sub_add_cancel (NeZero.pos n), hgn]
    refine (hconst 0 (n - 1) (by omega) (by omega) fun i hi => Or.inr ?_).symm
    by_contra hlt
    exact (card_eq_zero.1 h ▸ notMem_empty i) (mem_erase.2 ⟨by omega, hi⟩)
  · -- two partners
    obtain ⟨a, ha⟩ := card_eq_one.1 h
    have hmem : ∀ i ∈ O, i = a ∨ i = n - 1 := fun i hi => by
      by_cases e : i = n - 1
      · exact Or.inr e
      · exact Or.inl (mem_singleton.1 (ha ▸ mem_erase.2 ⟨e, hi⟩))
    obtain ⟨hane, haO⟩ := mem_erase.1 (ha ▸ mem_singleton_self a)
    obtain ⟨han, hag⟩ := hO' a haO
    refine Or.inl ⟨g 0, g (a + 1), hgap _, hgap _, ?_, fun k => ?_, ⟨k₁, ?_⟩, _, hf _⟩
    · rw [← hconst 0 a (by omega) (by omega) fun i hi => by
        rcases hmem i hi with rfl | rfl <;> omega]
      simp only [g, Nat.cast_succ, ← add_assoc] at hag ⊢
      exact hdiff _ hag
    · rw [hf, hrep k]
      have hk := ZMod.val_lt (k - k₁)
      by_cases hle : (k - k₁).val ≤ a
      · exact Or.inl (congrArg _ (hconst 0 _ (by omega) (by omega) fun i hi => by
          rcases hmem i hi with rfl | rfl <;> omega))
      · exact Or.inr (congrArg _ (hconst (a + 1) _ (by omega) (by omega) fun i hi => by
          rcases hmem i hi with rfl | rfl <;> omega))
    · simp [g, hf]
  · -- three partners
    right
    obtain ⟨a₀, b₀, hne₀, hab₀⟩ := card_eq_two.1 h
    obtain ⟨a, b, hlt, hab⟩ : ∃ a b, a < b ∧ O.erase (n - 1) = {a, b} := by
      rcases lt_or_gt_of_ne hne₀ with hl | hl
      exacts [⟨a₀, b₀, hl, hab₀⟩, ⟨b₀, a₀, hl, hab₀.trans (pair_comm _ _)⟩]
    have hmem : ∀ i ∈ O, i = a ∨ i = b ∨ i = n - 1 := fun i hi => by
      by_cases e : i = n - 1
      · exact Or.inr (Or.inr e)
      · have := hab ▸ mem_erase.2 ⟨e, hi⟩
        simp only [mem_insert, mem_singleton] at this
        omega
    obtain ⟨han, haO⟩ := mem_erase.1 (show a ∈ O.erase (n - 1) from hab ▸ by simp)
    obtain ⟨hbn, hbO⟩ := mem_erase.1 (show b ∈ O.erase (n - 1) from hab ▸ by simp)
    obtain ⟨ha', hag⟩ := hO' a haO
    obtain ⟨hb', hbg⟩ := hO' b hbO
    set p := g 0
    set q := g (a + 1)
    set r := g (b + 1)
    have hval : ∀ i < n, g i = if i < a + 1 then p else if i < b + 1 then q else r := fun i hi => by
      split_ifs with h₁ h₂
      · exact hconst 0 i (by omega) (by omega) fun j hj => by
          rcases hmem j hj with rfl | rfl | rfl <;> omega
      · exact hconst (a + 1) i (by omega) (by omega) fun j hj => by
          rcases hmem j hj with rfl | rfl | rfl <;> omega
      · exact hconst (b + 1) i (by omega) (by omega) fun j hj => by
          rcases hmem j hj with rfl | rfl | rfl <;> omega
    have step : ∀ i < n, g (i + 1) ≠ g i → (g (i + 1)).1 ≠ (g i).1 := fun i _ hne => by
      simp only [g, Nat.cast_succ, ← add_assoc] at hne ⊢
      exact hdiff _ hne
    have hpq : q.1 ≠ p.1 := by
      have := step a ha' hag
      rwa [hval a ha', if_pos (Nat.lt_succ_self a)] at this
    have hqr : r.1 ≠ q.1 := by
      have := step b hb' hbg
      rwa [hval b hb', if_neg (by omega), if_pos (Nat.lt_succ_self b)] at this
    have hrp : r.1 ≠ p.1 := by
      have hl := hO' _ hlast
      have := step _ hl.1 hl.2
      rw [Nat.sub_add_cancel (NeZero.pos n), hgn, hval _ hl.1, if_neg (by omega),
        if_neg (by omega)] at this
      exact this.symm
    have hmate : ∀ i < n, S.mate (k₁ + i) (.inl x) =
        if i < a + 1 then .inl p else if i < b + 1 then .inl q else .inl r := fun i hi => by
      rw [hf]
      show Sum.inl (g i) = _
      rw [hval i hi]
      split_ifs <;> rfl
    have hinl : ∀ {u v : Fin n × ℤ}, u.1 ≠ v.1 → (Sum.inl u : Point n) ≠ .inl v := fun h e =>
      h (congrArg Prod.fst (Sum.inl_injective e))
    -- turn so that the middle partner is the first
    rcases R.exists_side_ne (hinl (hgap (k₁ + (0 : ℕ))) : (Sum.inl p : Point n) ≠ .inl x)
      (hinl (hgap _) : (Sum.inl q : Point n) ≠ .inl x) (hinl (hgap _) : (Sum.inl r : Point n) ≠ _)
      (hinl hpq) (hinl hrp) (hinl hqr) with hs | hs | hs
    · exact ⟨k₁, a + 1, b + 1, p, q, r, by omega, by omega, by omega, hmate, hgap _, hgap _,
        hgap _, hpq, hrp, hqr, hs⟩
    · refine ⟨k₁ + (a + 1 : ℕ), b - a, n - (a + 1), q, r, p, by omega, by omega, by omega,
        fun i hi => ?_, hgap _, hgap _, hgap _, hqr, hpq.symm, hrp.symm, hs⟩
      by_cases hw : i + (a + 1) < n
      · rw [add_assoc, ← Nat.cast_add, add_comm (a + 1), hmate _ hw, if_neg (by omega)]
        split_ifs <;> first | rfl | omega
      · have e : k₁ + ((a + 1 : ℕ) : ZMod n) + i = k₁ + ((i + (a + 1) - n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, Nat.cast_add i]; ring
        rw [e, hmate _ (by omega), if_pos (by omega)]
        split_ifs <;> first | rfl | omega
    · refine ⟨k₁ + (b + 1 : ℕ), n - (b + 1), n - (b + 1) + (a + 1), r, p, q, by omega, by omega,
        by omega, fun i hi => ?_, hgap _, hgap _, hgap _, hrp.symm, hqr.symm, hpq, hs⟩
      by_cases hw : i + (b + 1) < n
      · rw [add_assoc, ← Nat.cast_add, add_comm (b + 1), hmate _ hw, if_neg (by omega),
          if_neg (by omega)]
        split_ifs <;> first | rfl | omega
      · have e : k₁ + ((b + 1 : ℕ) : ZMod n) + i = k₁ + ((i + (b + 1) - n : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, Nat.cast_add i]; ring
        rw [e, hmate _ (by omega)]
        split_ifs <;> first | rfl | omega

end Sheet

end LowDimensionalTopology.Matching
