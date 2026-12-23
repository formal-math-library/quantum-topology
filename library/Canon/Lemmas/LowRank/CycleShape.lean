import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.End

/-!
# Powers of a permutation of four or five points that moves a given point

A permutation `π` of a set of five points that moves a point `o` has a power of one of four
shapes: a power that is transitive, a `3`-cycle through `o`, a product of two transpositions
one of which moves `o`, or a transposition that moves `o`.  On four points the first shape is
not needed.  The classification of the modular data of rank four and five without invertible
labels treats each shape of a Galois permutation separately.
-/

namespace ModularData

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A set with one point less than the whole type has at most one point outside. -/
theorem eq_of_notMem_of_card_add_one {s : Finset I} (hs : s.card + 1 = Fintype.card I) {z w : I}
    (hz : z ∉ s) (hw : w ∉ s) : z = w := by
  by_contra hne
  have h1 : (insert z (insert w s)).card = s.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne, hz]), Finset.card_insert_of_notMem hw]
  have h2 := Finset.card_le_univ (insert z (insert w s))
  omega

/-- A set with two points less than the whole type has at most two points outside. -/
theorem eq_or_eq_or_eq_of_notMem_of_card_add_two {s : Finset I}
    (hs : s.card + 2 = Fintype.card I) {z w v : I} (hz : z ∉ s) (hw : w ∉ s) (hv : v ∉ s) :
    z = w ∨ z = v ∨ w = v := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have hc : (insert z (insert w (insert v s))).card = s.card + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, hz]),
      Finset.card_insert_of_notMem (by simp [h3, hw]), Finset.card_insert_of_notMem hv]
  have h4 := Finset.card_le_univ (insert z (insert w (insert v s)))
  omega

/-- A set with three points less than the whole type has at most three points outside. -/
theorem exists_eq_of_notMem_of_card_add_three {s : Finset I}
    (hs : s.card + 3 = Fintype.card I) {z w v u : I} (hz : z ∉ s) (hw : w ∉ s) (hv : v ∉ s)
    (hu : u ∉ s) : z = w ∨ z = v ∨ z = u ∨ w = v ∨ w = u ∨ v = u := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hc : (insert z (insert w (insert v (insert u s)))).card = s.card + 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3, hz]),
      Finset.card_insert_of_notMem (by simp [h4, h5, hw]),
      Finset.card_insert_of_notMem (by simp [h6, hv]), Finset.card_insert_of_notMem hu]
  have h7 := Finset.card_le_univ (insert z (insert w (insert v (insert u s))))
  omega

omit [Fintype I] [DecidableEq I] in
/-- The square of a permutation applies it twice. -/
private theorem pow_two_apply (π : Equiv.Perm I) (z : I) : (π ^ 2) z = π (π z) := by
  simp [pow_succ]

omit [Fintype I] [DecidableEq I] in
/-- The cube of a permutation applies it three times. -/
private theorem pow_three_apply (π : Equiv.Perm I) (z : I) : (π ^ 3) z = π (π (π z)) := by
  simp [pow_succ]

omit [Fintype I] [DecidableEq I] in
/-- The fourth power of a permutation applies it four times. -/
private theorem pow_four_apply (π : Equiv.Perm I) (z : I) : (π ^ 4) z = π (π (π (π z))) := by
  simp [pow_succ]

/-- **The four shapes on five points.**  A permutation `π` of five points that moves the point
`o` has a power `π ^ k` that is transitive, or a `3`-cycle through `o`, or a product of two
transpositions of which one moves `o`, or the transposition of `o` and another point. -/
theorem exists_pow_shape_of_card_eq_five (hcard : Fintype.card I = 5) (π : Equiv.Perm I) {o : I}
    (h : π o ≠ o) :
    ∃ k : ℕ,
      (∀ x, ∃ j : ℕ, ((π ^ k) ^ j) o = x) ∨
      (∃ x y, x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ (π ^ k) o = x ∧ (π ^ k) x = y ∧ (π ^ k) y = o ∧
        ∀ z, z ≠ o → z ≠ x → z ≠ y → (π ^ k) z = z) ∨
      (∃ x a b, x ≠ o ∧ a ≠ o ∧ b ≠ o ∧ a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ (π ^ k) o = x ∧
        (π ^ k) x = o ∧ (π ^ k) a = b ∧ (π ^ k) b = a ∧
        ∀ z, z ≠ o → z ≠ x → z ≠ a → z ≠ b → (π ^ k) z = z) ∨
      ((π ^ k) o ≠ o ∧ ∀ y, y ≠ o → y ≠ (π ^ k) o → (π ^ k) y = y) := by
  have inj := π.injective
  set x1 := π o with hx1
  by_cases h2 : π x1 = o
  · -- the cycle of `o` has length two: the cube of `π`
    refine ⟨3, ?_⟩
    have e1 : (π ^ 3) o = x1 := by rw [pow_three_apply, ← hx1, h2]
    have e2 : (π ^ 3) x1 = o := by rw [pow_three_apply, h2, ← hx1, h2]
    have hs : ({o, x1} : Finset I).card + 3 = Fintype.card I := by
      rw [Finset.card_pair (Ne.symm h), hcard]
    have out : ∀ z, z ≠ o → z ≠ x1 → π z ≠ o ∧ π z ≠ x1 := fun z hz hz1 =>
      ⟨fun e => hz1 (inj (e.trans h2.symm)), fun e => hz (inj e)⟩
    have mem : ∀ z, z ≠ o → z ≠ x1 → z ∉ ({o, x1} : Finset I) := fun z hz hz1 => by
      simp [hz, hz1]
    by_cases hall : ∀ z, z ≠ o → z ≠ x1 → (π ^ 3) z = z
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [e1]; exact h, fun y hy hy1 =>
        hall y hy (by rwa [e1] at hy1)⟩))
    · push Not at hall
      obtain ⟨z, hz, hz1, hz3⟩ := hall
      have hpz : π z ≠ z := fun e => hz3 (by rw [pow_three_apply, e, e, e])
      obtain ⟨hb, hb1⟩ := out z hz hz1
      obtain ⟨hc, hc1⟩ := out (π z) hb hb1
      obtain ⟨hd, hd1⟩ := out (π (π z)) hc hc1
      have hp2 : π (π z) = z := by
        by_contra hne
        rcases exists_eq_of_notMem_of_card_add_three hs (mem z hz hz1) (mem _ hb hb1)
          (mem _ hc hc1) (mem _ hd hd1) with e | e | e | e | e | e
        · exact hpz e.symm
        · exact hne e.symm
        · exact hz3 (by rw [pow_three_apply]; exact e.symm)
        · exact hpz (inj e).symm
        · exact hne (inj e).symm
        · exact hpz (inj (inj e)).symm
      refine Or.inr (Or.inr (Or.inl ⟨x1, z, π z, h, hz, hb, hz1, hb1, Ne.symm hpz, e1, e2, ?_, ?_,
        ?_⟩))
      · rw [pow_three_apply, hp2]
      · rw [pow_three_apply, hp2, hp2]
      · intro w hw hw1 hwa hwb
        obtain ⟨he, he1⟩ := out w hw hw1
        have hfix : π w = w := by
          rcases exists_eq_of_notMem_of_card_add_three hs (mem w hw hw1) (mem z hz hz1)
            (mem _ hb hb1) (mem _ he he1) with e | e | e | e | e | e
          · exact absurd e hwa
          · exact absurd e hwb
          · exact e.symm
          · exact absurd e.symm hpz
          · exact absurd (inj (e.symm.trans hp2.symm)) hwb
          · exact absurd (inj e).symm hwa
        rw [pow_three_apply, hfix, hfix, hfix]
  · set x2 := π x1 with hx2
    have h21 : x2 ≠ x1 := fun e => h (inj e)
    by_cases h3 : π x2 = o
    · -- the cycle of `o` has length three: the fourth power of `π`
      refine ⟨4, Or.inr (Or.inl ⟨x1, x2, h, h2, Ne.symm h21, ?_, ?_, ?_, ?_⟩)⟩
      · rw [pow_four_apply, ← hx1, ← hx2, h3]
      · rw [pow_four_apply, ← hx2, h3, ← hx1]
      · rw [pow_four_apply, h3, ← hx1, ← hx2, h3]
      · intro z hz hz1 hz2
        have hs : ({o, x1, x2} : Finset I).card + 2 = Fintype.card I := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm h, Ne.symm h2]),
            Finset.card_pair (Ne.symm h21), hcard]
        have out : ∀ z, z ≠ o → z ≠ x1 → z ≠ x2 → π z ≠ o ∧ π z ≠ x1 ∧ π z ≠ x2 :=
          fun z hz hz1 hz2 => ⟨fun e => hz2 (inj (e.trans h3.symm)), fun e => hz (inj e),
            fun e => hz1 (inj e)⟩
        have mem : ∀ z, z ≠ o → z ≠ x1 → z ≠ x2 → z ∉ ({o, x1, x2} : Finset I) :=
          fun z hz hz1 hz2 => by simp [hz, hz1, hz2]
        obtain ⟨hb, hb1, hb2⟩ := out z hz hz1 hz2
        obtain ⟨hc, hc1, hc2⟩ := out (π z) hb hb1 hb2
        rw [pow_four_apply]
        rcases eq_or_eq_or_eq_of_notMem_of_card_add_two hs (mem z hz hz1 hz2) (mem _ hb hb1 hb2)
          (mem _ hc hc1 hc2) with e | e | e
        · rw [← e, ← e, ← e, ← e]
        · rw [← e, ← e]
        · have e' : π z = z := (inj e).symm
          rw [e', e', e', e']
    · set x3 := π x2 with hx3
      have h31 : x3 ≠ x1 := fun e => h2 (inj e)
      have h32 : x3 ≠ x2 := fun e => h21 (inj e)
      by_cases h4 : π x3 = o
      · -- the cycle of `o` has length four: the square of `π`
        refine ⟨2, Or.inr (Or.inr (Or.inl ⟨x2, x1, x3, h2, h, h3, Ne.symm h21, h32, Ne.symm h31,
          ?_, ?_, ?_, ?_, ?_⟩))⟩
        · rw [pow_two_apply]
        · rw [pow_two_apply, ← hx3, h4]
        · rw [pow_two_apply]
        · rw [pow_two_apply, h4]
        · intro z hz hz2 hz1 hz3
          have hs : ({o, x1, x2, x3} : Finset I).card + 1 = Fintype.card I := by
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm h, Ne.symm h2, Ne.symm h3]),
              Finset.card_insert_of_notMem (by simp [Ne.symm h21, Ne.symm h31]),
              Finset.card_pair (Ne.symm h32), hcard]
          have hpz : π z = z := by
            refine eq_of_notMem_of_card_add_one hs ?_ (by simp [hz, hz1, hz2, hz3])
            have a1 : π z ≠ o := fun e => hz3 (inj (e.trans h4.symm))
            have a2 : π z ≠ x1 := fun e => hz (inj e)
            have a3 : π z ≠ x2 := fun e => hz1 (inj e)
            have a4 : π z ≠ x3 := fun e => hz2 (inj e)
            simp [a1, a2, a3, a4]
          rw [pow_two_apply, hpz, hpz]
      · -- the cycle of `o` has length five: `π` is transitive
        set x4 := π x3 with hx4
        have h41 : x4 ≠ x1 := fun e => h3 (inj e)
        have h42 : x4 ≠ x2 := fun e => h31 (inj e)
        have h43 : x4 ≠ x3 := fun e => h32 (inj e)
        refine ⟨1, Or.inl fun x => ?_⟩
        have hs : ({o, x1, x2, x3, x4} : Finset I) = Finset.univ := by
          refine Finset.eq_univ_of_card _ ?_
          rw [Finset.card_insert_of_notMem
              (by simp [Ne.symm h, Ne.symm h2, Ne.symm h3, Ne.symm h4]),
            Finset.card_insert_of_notMem (by simp [Ne.symm h21, Ne.symm h31, Ne.symm h41]),
            Finset.card_insert_of_notMem (by simp [Ne.symm h32, Ne.symm h42]),
            Finset.card_pair (Ne.symm h43), hcard]
        have hx : x ∈ ({o, x1, x2, x3, x4} : Finset I) := hs ▸ Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [pow_one]
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp [hx1]⟩
        · exact ⟨2, by rw [pow_two_apply]⟩
        · exact ⟨3, by rw [pow_three_apply]⟩
        · exact ⟨4, by rw [pow_four_apply]⟩

/-- **The three shapes on four points.**  A permutation `π` of four points that moves the point
`o` has a power `π ^ k` that is a `3`-cycle through `o`, or a product of two transpositions of
which one moves `o`, or the transposition of `o` and another point. -/
theorem exists_pow_shape_of_card_eq_four (hcard : Fintype.card I = 4) (π : Equiv.Perm I) {o : I}
    (h : π o ≠ o) :
    ∃ k : ℕ,
      (∃ x y, x ≠ o ∧ y ≠ o ∧ x ≠ y ∧ (π ^ k) o = x ∧ (π ^ k) x = y ∧ (π ^ k) y = o ∧
        ∀ z, z ≠ o → z ≠ x → z ≠ y → (π ^ k) z = z) ∨
      (∃ x a b, x ≠ o ∧ a ≠ o ∧ b ≠ o ∧ a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ (π ^ k) o = x ∧
        (π ^ k) x = o ∧ (π ^ k) a = b ∧ (π ^ k) b = a) ∨
      ((π ^ k) o ≠ o ∧ ∀ y, y ≠ o → y ≠ (π ^ k) o → (π ^ k) y = y) := by
  have inj := π.injective
  set x1 := π o with hx1
  by_cases h2 : π x1 = o
  · -- the cycle of `o` has length two
    refine ⟨1, ?_⟩
    rw [pow_one]
    have hs : ({o, x1} : Finset I).card + 2 = Fintype.card I := by
      rw [Finset.card_pair (Ne.symm h), hcard]
    have out : ∀ z, z ≠ o → z ≠ x1 → π z ≠ o ∧ π z ≠ x1 := fun z hz hz1 =>
      ⟨fun e => hz1 (inj (e.trans h2.symm)), fun e => hz (inj e)⟩
    have mem : ∀ z, z ≠ o → z ≠ x1 → z ∉ ({o, x1} : Finset I) := fun z hz hz1 => by
      simp [hz, hz1]
    by_cases hall : ∀ z, z ≠ o → z ≠ x1 → π z = z
    · exact Or.inr (Or.inr ⟨h, hall⟩)
    · push Not at hall
      obtain ⟨z, hz, hz1, hpz⟩ := hall
      obtain ⟨hb, hb1⟩ := out z hz hz1
      obtain ⟨hc, hc1⟩ := out (π z) hb hb1
      refine Or.inr (Or.inl ⟨x1, z, π z, h, hz, hb, hz1, hb1, Ne.symm hpz, rfl, h2, rfl, ?_⟩)
      rcases eq_or_eq_or_eq_of_notMem_of_card_add_two hs (mem z hz hz1) (mem _ hb hb1)
        (mem _ hc hc1) with e | e | e
      · exact absurd e.symm hpz
      · exact e.symm
      · exact absurd (inj e).symm hpz
  · set x2 := π x1 with hx2
    have h21 : x2 ≠ x1 := fun e => h (inj e)
    by_cases h3 : π x2 = o
    · -- the cycle of `o` has length three
      refine ⟨1, Or.inl ⟨x1, x2, h, h2, Ne.symm h21, ?_, ?_, ?_, ?_⟩⟩
      · rw [pow_one]
      · rw [pow_one]
      · rw [pow_one, h3]
      · intro z hz hz1 hz2
        have hs : ({o, x1, x2} : Finset I).card + 1 = Fintype.card I := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm h, Ne.symm h2]),
            Finset.card_pair (Ne.symm h21), hcard]
        rw [pow_one]
        refine eq_of_notMem_of_card_add_one hs ?_ (by simp [hz, hz1, hz2])
        have a1 : π z ≠ o := fun e => hz2 (inj (e.trans h3.symm))
        have a2 : π z ≠ x1 := fun e => hz (inj e)
        have a3 : π z ≠ x2 := fun e => hz1 (inj e)
        simp [a1, a2, a3]
    · -- the cycle of `o` has length four: the square of `π`
      set x3 := π x2 with hx3
      have h31 : x3 ≠ x1 := fun e => h2 (inj e)
      have h32 : x3 ≠ x2 := fun e => h21 (inj e)
      have hs : ({o, x1, x2, x3} : Finset I) = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm h, Ne.symm h2, Ne.symm h3]),
          Finset.card_insert_of_notMem (by simp [Ne.symm h21, Ne.symm h31]),
          Finset.card_pair (Ne.symm h32), hcard]
      have h4 : π x3 = o := by
        have hx : π x3 ∈ ({o, x1, x2, x3} : Finset I) := hs ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with e | e | e | e
        · exact e
        · exact absurd (inj e) h3
        · exact absurd (inj e) h31
        · exact absurd (inj e) h32
      refine ⟨2, Or.inr (Or.inl ⟨x2, x1, x3, h2, h, h3, Ne.symm h21, h32, Ne.symm h31,
        ?_, ?_, ?_, ?_⟩)⟩
      · rw [pow_two_apply]
      · rw [pow_two_apply, ← hx3, h4]
      · rw [pow_two_apply]
      · rw [pow_two_apply, h4]

end ModularData
