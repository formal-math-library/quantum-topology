/-
The mirror group of a horizontal chamber.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Centraliser
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index

/-!
# Horizontal chambers

The group of a chamber is a mirror group over a torsion free group `G`.  Suppose that a mirror
inverts an even element `t ≠ 1` that every element centralises or inverts.  Then `t` lies in the
kernel of the retraction and every reflection inverts it, so there are exactly two reflections:
two mirrors with subgroup `G`, or one with a subgroup of index two.  Their product generates the
even part of the kernel, and an element of `G` commutes with it exactly over the subgroups.

## Main results

* `LowDimensionalTopology.MirrorGroup.eq_one_of_inverted`: the image of `t` in `G` is one.
* `LowDimensionalTopology.MirrorGroup.exists_two_letters`: there are exactly two reflections.
* `LowDimensionalTopology.MirrorGroup.card_mirrors`: the two kinds of families.
* `LowDimensionalTopology.MirrorGroup.mem_zpowers_of_two_letters`: the even kernel is cyclic.
* `LowDimensionalTopology.MirrorGroup.commute_incl_iff_of_two_letters`: who commutes with its generator.

This file contains auxiliary lemmas only.
-/

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- In a group without involutions the image of an inverted element is one. -/
theorem eq_one_of_inverted (hG : ∀ g : G, g * g = 1 → g = 1) {t : MirrorGroup H} {j : ι}
    (hj : mirror H j * t * mirror H j = t⁻¹) : toBase H t = 1 := by
  have h := congrArg (toBase H) hj
  rw [map_mul, map_mul, toBase_mirror, one_mul, mul_one, map_inv] at h
  exact hG _ (eq_inv_iff_mul_eq_one.1 h)

/-- An even element of the kernel that commutes with a mirror is trivial. -/
theorem eq_one_of_commute_mirror {t : MirrorGroup H} (h0 : toBase H t = 1)
    (hev : parity H t = 1) {j : ι} (hc : Commute t (mirror H j)) : t = 1 := by
  obtain ⟨g, -, rfl⟩ := commute_and_parity_iff.1 ⟨hc, hev⟩
  rw [toBase_incl] at h0
  rw [h0, map_one]

/-- Every reflection inverts an even element of the kernel that all elements centralise or
invert. -/
theorem reflection_conj_eq_inv {t : MirrorGroup H} (h0 : toBase H t = 1)
    (hev : parity H t = 1) (hne : t ≠ 1)
    (hnorm : ∀ x, x * t * x⁻¹ = t ∨ x * t * x⁻¹ = t⁻¹) (s : Letter H) :
    reflection H s * t * reflection H s = t⁻¹ := by
  have hs : (reflection H s)⁻¹ = reflection H s :=
    inv_eq_of_mul_eq_one_right (reflection_mul_self s)
  rcases hnorm (reflection H s) with h | h <;> rw [hs] at h
  · exfalso
    set c := incl H s.2.out
    have hc : Commute t (reflection H s) := by
      show t * reflection H s = reflection H s * t
      conv_lhs => rw [← h]
      rw [mul_assoc, reflection_mul_self, mul_one]
    -- move the reflection back onto its mirror
    have hc' : Commute (c⁻¹ * t * c) (mirror H s.1) := by
      have := hc.map (MulAut.conj c⁻¹)
      simpa [reflection, c, mul_assoc] using this
    refine hne (eq_one_of_commute_mirror h0 hev (j := s.1) ?_)
    rcases hnorm c⁻¹ with e | e <;> rw [inv_inv] at e <;> rw [e] at hc'
    · exact hc'
    · exact inv_inv t ▸ hc'.inv_left
  · exact h

/-- **An even element of the kernel inverted by every reflection leaves two reflections.** -/
theorem exists_two_letters {t : MirrorGroup H} (h0 : toBase H t = 1) (hev : parity H t = 1)
    (hne : t ≠ 1) (hinv : ∀ s, reflection H s * t * reflection H s = t⁻¹) :
    ∃ a b : Letter H, a ≠ b ∧ ∀ s, s = a ∨ s = b := by
  have hv := wordVal_word_of_toBase_eq_one h0
  have hl := isReducedWord_word t
  generalize word t = l at hv hl
  have hl0 : l ≠ [] := by
    rintro rfl
    exact hne hv.symm
  set a := l.head hl0
  set b := l.getLast hl0
  have key : ∀ s, s = a ∨ s = b := by
    intro s
    by_contra! hs
    have hl1 : IsReducedWord (s :: l) :=
      List.isChain_cons.2 ⟨fun y hy => by
        rw [List.head?_eq_some_head hl0] at hy
        cases hy
        exact hs.1, hl⟩
    have hred : IsReducedWord (s :: l ++ [s]) :=
      List.isChain_append.2 ⟨hl1, List.isChain_singleton s, fun x hx y hy => by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_cons hl0] at hx
        simp at hy
        cases hx
        subst hy
        exact fun e => hs.2 e.symm⟩
    have hrev : IsReducedWord l.reverse :=
      List.isChain_reverse.2 (hl.imp fun _ _ => Ne.symm)
    have e : wordVal H (s :: l ++ [s]) = wordVal H l.reverse := by
      rw [wordVal_reverse, wordVal_append, wordVal_cons, wordVal_cons, wordVal_nil, mul_one, hv,
        hinv]
    have h1 := word_wordVal_mul_incl hred (1 : G)
    rw [e, word_wordVal_mul_incl hrev] at h1
    have := congrArg List.length h1
    simp at this
    omega
  refine ⟨a, b, fun hab => ?_, key⟩
  -- with one letter the word is that letter, and it is odd
  have hall : ∀ s, s = a := fun s => (key s).elim id fun h => h.trans hab.symm
  cases l with
  | nil => exact hl0 rfl
  | cons u l =>
    cases l with
    | nil =>
      rw [← hv, wordVal_cons, wordVal_nil, mul_one, parity_reflection] at hev
      exact absurd hev (by decide)
    | cons v l => exact (List.isChain_cons_cons.1 hl).1 ((hall u).trans (hall v).symm)

variable {a b : Letter H}

/-- **Two reflections: two mirrors with the whole group or one with a subgroup of index two.** -/
theorem card_mirrors (hab : a ≠ b) (hall : ∀ s : Letter H, s = a ∨ s = b) :
    (∃ j, (∀ i, i = j) ∧ (H j).index = 2) ∨
      (∃ j k, j ≠ k ∧ (∀ i, i = j ∨ i = k) ∧ H j = ⊤ ∧ H k = ⊤) := by
  have hι : ∀ i, i = a.1 ∨ i = b.1 := fun i =>
    (hall (baseLetter H i)).imp (congrArg Sigma.fst) (congrArg Sigma.fst)
  obtain ⟨j, p⟩ := a
  obtain ⟨k, q⟩ := b
  by_cases h : j = k
  · subst h
    refine Or.inl ⟨j, fun i => (hι i).elim id id, ?_⟩
    rw [Subgroup.index_eq_card, Nat.card_eq_two_iff]
    refine ⟨p, q, fun e => hab (by rw [e]), Set.eq_univ_of_forall fun x => ?_⟩
    rcases hall ⟨j, x⟩ with e | e
    · exact Or.inl (eq_of_heq (Sigma.mk.inj e).2)
    · exact Or.inr (eq_of_heq (Sigma.mk.inj e).2)
  · refine Or.inr ⟨j, k, h, hι, eq_top_iff.2 fun g _ => ?_, eq_top_iff.2 fun g _ => ?_⟩
    · have : ∀ x : G ⧸ H j, x = p := fun x => (hall ⟨j, x⟩).elim
        (fun e => eq_of_heq (Sigma.mk.inj e).2) fun e => absurd (congrArg Sigma.fst e) h
      simpa using QuotientGroup.eq.1 ((this ((1 : G) : G ⧸ H j)).trans (this g).symm)
    · have : ∀ x : G ⧸ H k, x = q := fun x => (hall ⟨k, x⟩).elim
        (fun e => absurd (congrArg Sigma.fst e) (Ne.symm h))
        fun e => eq_of_heq (Sigma.mk.inj e).2
      simpa using QuotientGroup.eq.1 ((this ((1 : G) : G ⧸ H k)).trans (this g).symm)

/-- The first reflection inverts the product of the two. -/
theorem reflection_conj_zpow (n : ℤ) :
    reflection H a * (reflection H a * reflection H b) ^ n * reflection H a =
      (reflection H a * reflection H b) ^ (-n) := by
  have hr : ∀ s : Letter H, (reflection H s)⁻¹ = reflection H s := fun s =>
    inv_eq_of_mul_eq_one_right (reflection_mul_self s)
  calc _ = reflection H a * (reflection H a * reflection H b) ^ n * (reflection H a)⁻¹ := by
        rw [hr]
    _ = (reflection H a * (reflection H a * reflection H b) * (reflection H a)⁻¹) ^ n :=
        conj_zpow.symm
    _ = ((reflection H a * reflection H b)⁻¹) ^ n := by
        rw [mul_inv_rev, hr, hr, ← mul_assoc (reflection H a), reflection_mul_self, one_mul]
    _ = _ := inv_zpow' _ _

/-- A word in two letters is a power of their product, possibly times the first. -/
theorem wordVal_of_two_letters (hall : ∀ s : Letter H, s = a ∨ s = b) (l : List (Letter H)) :
    ∃ n : ℤ, wordVal H l = (reflection H a * reflection H b) ^ n ∨
      wordVal H l = (reflection H a * reflection H b) ^ n * reflection H a := by
  set A := reflection H a
  set B := reflection H b
  have hA : A * A = 1 := reflection_mul_self a
  have hflip : ∀ n : ℤ, A * (A * B) ^ n = (A * B) ^ (-n) * A := fun n => by
    rw [← reflection_conj_zpow, mul_assoc (A * (A * B) ^ n), hA, mul_one]
  have hB : B = A * (A * B) := by rw [← mul_assoc, hA, one_mul]
  have hBn : ∀ n : ℤ, B * (A * B) ^ n = (A * B) ^ (-(1 + n)) * A := fun n => by
    nth_rw 1 [hB]
    rw [mul_assoc, ← zpow_one_add, hflip]
  induction l with
  | nil => exact ⟨0, Or.inl (by simp)⟩
  | cons s l ih =>
    obtain ⟨n, hn | hn⟩ := ih <;> rcases hall s with rfl | rfl <;> rw [wordVal_cons, hn]
    · exact ⟨-n, Or.inr (hflip n)⟩
    · exact ⟨-(1 + n), Or.inr (hBn n)⟩
    · exact ⟨-n, Or.inl (by rw [← mul_assoc, hflip, mul_assoc, hA, mul_one])⟩
    · exact ⟨-(1 + n), Or.inl (by rw [← mul_assoc, hBn, mul_assoc, hA, mul_one])⟩

/-- **The even part of the kernel is generated by the product of the two reflections.** -/
theorem mem_zpowers_of_two_letters (hall : ∀ s : Letter H, s = a ∨ s = b) {x : MirrorGroup H}
    (h0 : toBase H x = 1) (hev : parity H x = 1) :
    x ∈ Subgroup.zpowers (reflection H a * reflection H b) := by
  obtain ⟨n, hn | hn⟩ := wordVal_of_two_letters hall (word x)
  · exact ⟨n, by rw [← wordVal_word_of_toBase_eq_one h0, hn]⟩
  · exfalso
    rw [wordVal_word_of_toBase_eq_one h0] at hn
    rw [hn, map_mul, map_zpow, map_mul, parity_reflection, parity_reflection,
      show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by decide,
      one_zpow, one_mul] at hev
    exact absurd hev (by decide)

/-- The product of two reflections has infinite order. -/
theorem reflection_mul_zpow_ne_one (hab : a ≠ b) {n : ℤ} (hn : n ≠ 0) :
    (reflection H a * reflection H b) ^ n ≠ 1 := by
  intro h
  have hpos : 0 < n.natAbs := Int.natAbs_pos.2 hn
  have hpow : (reflection H a * reflection H b) ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with e | e <;> rw [e] at h
    · rwa [zpow_natCast] at h
    · rwa [zpow_neg, inv_eq_one, zpow_natCast] at h
  have hred := isReducedWord_flatten_replicate (l := [b]) (List.isChain_cons_cons.2
    ⟨hab, List.isChain_singleton b⟩) (by simpa using hab.symm) n.natAbs
  have h1 := word_wordVal_mul_incl hred (1 : G)
  rw [wordVal_flatten_replicate, show wordVal H [a, b] = reflection H a * reflection H b by simp,
    hpow, map_one, mul_one, ← map_one (incl H), word_incl] at h1
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simp [hk, List.replicate_succ] at h1

/-- An element of `G` conjugates the product to itself or to its inverse. -/
theorem incl_conj_reflection_mul (g : G) :
    incl H g * (reflection H a * reflection H b) * (incl H g)⁻¹ =
      reflection H (smulLetter g a) * reflection H (smulLetter g b) := by
  calc incl H g * (reflection H a * reflection H b) * (incl H g)⁻¹
      = (incl H g * reflection H a) * (reflection H b * (incl H g)⁻¹) := by group
    _ = (reflection H (smulLetter g a) * incl H g) * (reflection H b * (incl H g)⁻¹) := by
        rw [incl_mul_reflection]
    _ = reflection H (smulLetter g a) * ((incl H g * reflection H b) * (incl H g)⁻¹) := by group
    _ = _ := by rw [incl_mul_reflection, mul_inv_cancel_right]

/-- **An element of `G` commutes with the product exactly over the subgroups of the mirrors.** -/
theorem commute_incl_iff_of_two_letters (hab : a ≠ b) (hall : ∀ s : Letter H, s = a ∨ s = b)
    (g : G) (i : ι) :
    Commute (incl H g) (reflection H a * reflection H b) ↔ g ∈ H i := by
  have hmem : g ∈ H i ↔ smulLetter g (baseLetter H i) = baseLetter H i := by
    refine ⟨smulLetter_baseLetter, fun h => ?_⟩
    have h' : ((g * 1 : G) : G ⧸ H i) = ((1 : G) : G ⧸ H i) := eq_of_heq (Sigma.mk.inj h).2
    simpa using QuotientGroup.eq.1 h'.symm
  -- the element fixes both letters or exchanges them
  have hinj := injective_smulLetter (H := H) g
  have hcase : (smulLetter g a = a ∧ smulLetter g b = b) ∨
      (smulLetter g a = b ∧ smulLetter g b = a) := by
    rcases hall (smulLetter g a) with ha | ha <;> rcases hall (smulLetter g b) with hb | hb
    · exact absurd (hinj (ha.trans hb.symm)) hab
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (hinj (ha.trans hb.symm)) hab
  rw [hmem, commute_iff_eq, ← mul_inv_eq_iff_eq_mul, incl_conj_reflection_mul]
  rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
  · refine iff_of_true rfl ?_
    rcases hall (baseLetter H i) with e | e <;> rw [e] <;> assumption
  · refine iff_of_false (fun e => ?_) ?_
    · refine reflection_mul_zpow_ne_one hab (n := 2) two_ne_zero ?_
      rw [zpow_two]
      nth_rw 1 [← e]
      rw [mul_assoc, ← mul_assoc (reflection H a), reflection_mul_self, one_mul,
        reflection_mul_self]
    · rcases hall (baseLetter H i) with e | e <;> rw [e] <;> intro h
      · exact hab (h.symm.trans ha)
      · exact hab (hb.symm.trans h)

end LowDimensionalTopology.MirrorGroup
