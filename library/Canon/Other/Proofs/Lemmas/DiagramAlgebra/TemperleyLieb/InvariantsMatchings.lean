import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatchingCount
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsGraph

/-!
# Matchings without returns

Cut a row of points into consecutive blocks. The crossingless matchings of the row in which no arc
joins two points of one block are counted by the multiplicity of the trivial summand in the
product of the Chebyshev polynomials of the sizes of the blocks: the arcs between the last two
blocks are nested, and deleting them merges these blocks into one. So the states of a graph are
the colourings of its edges with such a matching at each vertex.
-/

noncomputable section

open Finset Function Polynomial Sum

namespace Canon.PlanarMatching

namespace IntervalPairing

variable {n : ℕ}

/-- The pairings of the points below `A + m` without an arc among the points from `A` on, or
between two points below `A` with the same label. -/
def NoReturn (A m : ℕ) (g : ℕ → ℕ) : Type :=
  {p : IntervalPairing 0 (A + m) // ∀ x < A + m,
    (x < A → p.toFun x < A → g (p.toFun x) ≠ g x) ∧ (A ≤ x → p.toFun x < A)}

instance (A m : ℕ) (g : ℕ → ℕ) : Finite (NoReturn A m g) := by
  have := (card_eq_catalan (A + m) 0).1
  rw [Nat.zero_add] at this
  exact Subtype.finite

/-- Two arcs that start in order and end after the second start are nested. -/
theorem lt_toFun_and_lt {a b : ℕ} (p : IntervalPairing a b) {x z : ℕ} (h₁ : x < z)
    (h₂ : z < p.toFun x) : x < p.toFun z ∧ p.toFun z < p.toFun x := by
  have := p.noncrossing x z
  have := p.noncrossing (p.toFun z) x
  have := p.apply_apply x
  have := p.apply_apply z
  have : p.toFun z ≠ x := fun h => by rw [h] at this; omega
  have : p.toFun z ≠ p.toFun x := fun h => by
    have := congrArg p.toFun h
    omega
  omega

/-- Only one pairing of no points. -/
theorem subsingleton_empty : Subsingleton (IntervalPairing 0 0) :=
  ⟨fun p q => ext' fun x => by rw [p.apply_outside x (by omega), q.apply_outside x (by omega)]⟩

/-- The pairing with `j` nested arcs inserted before the point `l`. -/
def insertNest (l j : ℕ) {N : ℕ} (hl : l ≤ n) (hN : n + 2 * j = N) (q : IntervalPairing 0 n) :
    IntervalPairing 0 N where
  toFun x :=
    if x < l then (if q.toFun x < l then q.toFun x else q.toFun x + 2 * j)
    else if x < l + 2 * j then 2 * l + 2 * j - 1 - x
    else if q.toFun (x - 2 * j) < l then q.toFun (x - 2 * j) else q.toFun (x - 2 * j) + 2 * j
  apply_outside x hx := by
    have := q.apply_outside (x - 2 * j)
    split_ifs <;> omega
  apply_mem x h₁ h₂ := by
    have := q.apply_mem x
    have := q.apply_mem (x - 2 * j)
    split_ifs <;> omega
  apply_apply x := by
    have := q.apply_apply x
    have := q.apply_apply (x - 2 * j)
    by_cases h₁ : x < l
    · by_cases h₂ : q.toFun x < l
      · simp only [if_pos h₁, if_pos h₂]
        split_ifs <;> omega
      · simp only [if_pos h₁, if_neg h₂, Nat.add_sub_cancel]
        split_ifs <;> omega
    · by_cases h₂ : x < l + 2 * j
      · simp only [if_neg h₁, if_pos h₂]
        split_ifs <;> omega
      · by_cases h₃ : q.toFun (x - 2 * j) < l
        · simp only [if_neg h₁, if_neg h₂, if_pos h₃]
          split_ifs <;> omega
        · simp only [if_neg h₁, if_neg h₂, if_neg h₃, Nat.add_sub_cancel]
          split_ifs <;> omega
  noncrossing x y := by
    have := q.noncrossing x y
    have := q.noncrossing (x - 2 * j) y
    have := q.noncrossing x (y - 2 * j)
    have := q.noncrossing (x - 2 * j) (y - 2 * j)
    split_ifs <;> omega

/-- The labels with one more block, from `A` on, labelled `d`. -/
def extendLabel (g : ℕ → ℕ) (A d : ℕ) (x : ℕ) : ℕ :=
  if x < A then g x else d

variable {A b c d : ℕ} {g : ℕ → ℕ}

/-- Arcs from the last block back into the block before it are nested around the cut. -/
theorem toFun_eq_of_le (p : NoReturn (A + b) c (extendLabel g A d)) (i : ℕ) (hi : i < c)
    (h : A ≤ p.1.toFun (A + b + i)) : i < b ∧ p.1.toFun (A + b + i) = A + b - 1 - i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hx := (p.2 (A + b + i) (by omega)).2 (by omega)
    set x := p.1.toFun (A + b + i) with hxdef
    have hpx : p.1.toFun x = A + b + i := p.1.apply_apply _
    have key : ∀ k < i, x < p.1.toFun (A + b + k) ∧ k < b ∧
        p.1.toFun (A + b + k) = A + b - 1 - k := by
      intro k hk
      have := lt_toFun_and_lt p.1 (show x < A + b + k by omega) (by omega)
      exact ⟨this.1, ih k hk (by omega) (by omega)⟩
    have hib : x ≤ A + b - 1 - i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · omega
      · have := key (i - 1) (by omega)
        omega
    have : i < b := by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · omega
      · have := key (i - 1) (by omega)
        omega
    refine ⟨this, ?_⟩
    by_contra hne
    set z := A + b - 1 - i with hz
    have hzx := lt_toFun_and_lt p.1 (show x < z by omega) (by omega)
    have hzz := p.1.apply_apply z
    by_cases hlt : p.1.toFun z < A + b
    · refine (p.2 z (by omega)).1 (by omega) hlt ?_
      simp only [extendLabel]
      rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨-, -, hk⟩ := key (p.1.toFun z - (A + b)) (by omega)
      rw [show A + b + (p.1.toFun z - (A + b)) = p.1.toFun z by omega, hzz] at hk
      omega

/-- Inserting arcs between the last two blocks makes no return. -/
theorem noReturn_insertNest (hd : ∀ x < A, g x ≠ d) {j : ℕ} (hb : j ≤ b)
    (q : NoReturn A (b + c - 2 * j) g) (hl : A + b - j ≤ A + (b + c - 2 * j))
    (hN : A + (b + c - 2 * j) + 2 * j = A + b + c) :
    ∀ x < A + b + c,
      (x < A + b → (insertNest (A + b - j) j hl hN q.1).toFun x < A + b →
        extendLabel g A d ((insertNest (A + b - j) j hl hN q.1).toFun x) ≠ extendLabel g A d x) ∧
      (A + b ≤ x → (insertNest (A + b - j) j hl hN q.1).toFun x < A + b) := by
  intro x hx
  simp only [insertNest, extendLabel]
  by_cases h₁ : x < A + b - j
  · have h := q.2 x (by omega)
    simp only [if_pos h₁]
    refine ⟨fun _ hp => ?_, fun h' => absurd h' (by omega)⟩
    by_cases h₂ : q.1.toFun x < A + b - j
    · simp only [if_pos h₂] at hp ⊢
      by_cases hxA : x < A
      · by_cases hqA : q.1.toFun x < A
        · simp only [if_pos hqA, if_pos hxA]
          exact h.1 hxA hqA
        · simp only [if_neg hqA, if_pos hxA]
          exact (hd x hxA).symm
      · have hqA := h.2 (Nat.le_of_not_lt hxA)
        simp only [if_pos hqA, if_neg hxA]
        exact hd _ hqA
    · simp only [if_neg h₂] at hp
      omega
  · by_cases h₂ : x < A + b - j + 2 * j
    · simp only [if_neg h₁, if_pos h₂]
      refine ⟨fun h' hp => ?_, fun h' => ?_⟩ <;> omega
    · simp only [if_neg h₁, if_neg h₂]
      have h := (q.2 (x - 2 * j) (by omega)).2 (by omega)
      simp only [if_pos (show q.1.toFun (x - 2 * j) < A + b - j by omega)]
      exact ⟨fun h' => absurd h' (by omega), fun _ => by omega⟩

/-- A matching of the merged row with `j` arcs inserted between the last two blocks. -/
def merge (hd : ∀ x < A, g x ≠ d) (z : Σ j : Fin (min b c + 1), NoReturn A (b + c - 2 * j) g) :
    NoReturn (A + b) c (extendLabel g A d) :=
  ⟨insertNest (A + b - z.1) z.1 (by have := z.1.isLt; omega) (by have := z.1.isLt; omega) z.2.1,
    noReturn_insertNest hd (by have := z.1.isLt; omega) z.2 _ _⟩

/-- The value of a merged matching. -/
theorem merge_toFun (hd : ∀ x < A, g x ≠ d)
    (z : Σ j : Fin (min b c + 1), NoReturn A (b + c - 2 * j) g) (x : ℕ) :
    (merge hd z).1.toFun x =
      (insertNest (N := A + b + c) (A + b - z.1) z.1 (by have := z.1.isLt; omega)
        (by have := z.1.isLt; omega) z.2.1).toFun x :=
  rfl

/-- Merging is bijective. -/
theorem bijective_merge (hd : ∀ x < A, g x ≠ d) :
    Bijective (merge (b := b) (c := c) hd) := by
  constructor
  · rintro ⟨i, q⟩ ⟨j, q'⟩ h
    have h' := fun x => congrArg (fun r : NoReturn (A + b) c _ => r.1.toFun x) h
    simp only [merge_toFun, insertNest] at h'
    have hi := i.isLt
    have hj := j.isLt
    have key : ∀ {i : Fin (min b c + 1)} (q : NoReturn A (b + c - 2 * i) g) (k : ℕ) (_ : k < c),
        A ≤ (merge hd ⟨i, q⟩).1.toFun (A + b + k) ↔ k < (i : ℕ) := by
      intro i q k hk
      have := i.isLt
      simp only [merge_toFun, insertNest]
      rw [if_neg (show ¬A + b + k < A + b - (i : ℕ) by omega)]
      by_cases hki : k < (i : ℕ)
      · rw [if_pos (show A + b + k < A + b - (i : ℕ) + 2 * i by omega)]
        omega
      · rw [if_neg (show ¬A + b + k < A + b - (i : ℕ) + 2 * i by omega)]
        have := (q.2 (A + b + k - 2 * (i : ℕ)) (by omega)).2 (by omega)
        split_ifs <;> omega
    obtain rfl : i = j := by
      refine Fin.ext ?_
      rcases lt_trichotomy (i : ℕ) j with hlt | heq | hlt
      · have := (key q' i (by omega)).2 hlt
        rw [← h] at this
        exact absurd ((key q i (by omega)).1 this) (lt_irrefl _)
      · exact heq
      · have := (key q j (by omega)).2 hlt
        rw [h] at this
        exact absurd ((key q' j (by omega)).1 this) (lt_irrefl _)
    refine congrArg _ (Subtype.ext (ext' fun x => ?_))
    have hx := h' x
    have hx' := h' (x + 2 * (i : ℕ))
    by_cases hxl : x < A + b - i
    · rw [if_pos hxl, if_pos hxl] at hx
      split_ifs at hx <;> omega
    · simp only [if_neg (show ¬x + 2 * (i : ℕ) < A + b - i by omega),
        if_neg (show ¬x + 2 * (i : ℕ) < A + b - i + 2 * i by omega), Nat.add_sub_cancel] at hx'
      split_ifs at hx' <;> omega
  · intro p
    have hex : ∃ i, ¬(i < c ∧ A ≤ p.1.toFun (A + b + i)) := ⟨c, by omega⟩
    set j := Nat.find hex with hjdef
    have hlow : ∀ i < j, i < b ∧ i < c ∧ p.1.toFun (A + b + i) = A + b - 1 - i := fun i hi => by
      obtain ⟨h₁, h₂⟩ := not_not.1 (Nat.find_min hex hi)
      obtain ⟨h₃, h₄⟩ := toFun_eq_of_le p i h₁ h₂
      exact ⟨h₃, h₁, h₄⟩
    have hjb : j ≤ b ∧ j ≤ c := by
      rcases Nat.eq_zero_or_pos j with hj | hj
      · omega
      · have := hlow (j - 1) (by omega)
        omega
    have hhigh : ∀ i, j ≤ i → i < c → p.1.toFun (A + b + i) < A := by
      intro i hji hic
      by_contra hA
      obtain ⟨hib, hpi⟩ := toFun_eq_of_le p i hic (by omega)
      have hnot : ¬(j < c ∧ A ≤ p.1.toFun (A + b + j)) := Nat.find_spec hex
      have hpj : p.1.toFun (A + b + j) < A := by
        by_contra h
        exact hnot ⟨by omega, by omega⟩
      have := p.1.noncrossing (p.1.toFun (A + b + j)) (A + b - 1 - i)
      have h₁ := p.1.apply_apply (A + b + j)
      have h₂ := p.1.apply_apply (A + b + i)
      rw [hpi] at h₂
      rw [h₁, h₂] at this
      have : i ≠ j := fun h => by subst h; omega
      omega
    -- the nest is invariant
    have hnest : ∀ x, A + b - j ≤ x → x < A + b + j →
        p.1.toFun x = 2 * (A + b) - 1 - x := by
      intro x h₁ h₂
      by_cases hx : x < A + b
      · have := (hlow (A + b - 1 - x) (by omega)).2.2
        have hpp := p.1.apply_apply (A + b + (A + b - 1 - x))
        rw [this, show A + b - 1 - (A + b - 1 - x) = x by omega] at hpp
        omega
      · have := (hlow (x - (A + b)) (by omega)).2.2
        rw [show A + b + (x - (A + b)) = x by omega] at this
        omega
    have hout : ∀ x < A + b + c, x < A + b - j ∨ A + b + j ≤ x →
        p.1.toFun x < A + b + c ∧ p.1.toFun x ≠ x ∧
          (p.1.toFun x < A + b - j ∨ A + b + j ≤ p.1.toFun x) := by
      intro x hx hxo
      have hm := p.1.apply_mem x (Nat.zero_le x) hx
      refine ⟨hm.2.1, hm.2.2, ?_⟩
      by_contra h
      have := hnest (p.1.toFun x) (by omega) (by omega)
      rw [p.1.apply_apply] at this
      omega
    have hmid : ∀ x, A ≤ x → x < A + b - j → p.1.toFun x < A := by
      intro x h₁ h₂
      have hm := hout x (by omega) (.inl h₂)
      by_contra h
      by_cases hlt : p.1.toFun x < A + b
      · refine (p.2 x (by omega)).1 (by omega) hlt ?_
        simp only [extendLabel]
        rw [if_neg (by omega), if_neg (by omega)]
      · have := hhigh (p.1.toFun x - (A + b)) (by omega) (by omega)
        rw [show A + b + (p.1.toFun x - (A + b)) = p.1.toFun x by omega, p.1.apply_apply] at this
        omega
    let N := A + (b + c - 2 * j)
    let f : ℕ → ℕ := fun x =>
      if N ≤ x then x else
        let y := p.1.toFun (if x < A + b - j then x else x + 2 * j)
        if y < A + b - j then y else y - 2 * j
    refine ⟨⟨⟨j, by omega⟩, ⟨⟨f, ?_, ?_, ?_, ?_⟩, ?_⟩⟩, Subtype.ext (ext' fun x => ?_)⟩
    · intro x hx
      simp only [f, N]
      simp only at hx
      rw [if_pos (show A + (b + c - 2 * j) ≤ x by omega)]
    · intro x _ hx
      simp only [f, N] at hx ⊢
      simp only [Nat.zero_le, true_and]
      rw [if_neg (show ¬A + (b + c - 2 * j) ≤ x by omega)]
      have := hout (if x < A + b - j then x else x + 2 * j) (by split_ifs <;> omega)
        (by split_ifs <;> omega)
      split_ifs at this ⊢ <;> omega
    · intro x
      simp only [f, N]
      by_cases hx : A + (b + c - 2 * j) ≤ x
      · rw [if_pos hx, if_pos hx]
      rw [if_neg hx]
      set u := if x < A + b - j then x else x + 2 * j with hu
      have hu' : u < A + b + c ∧ (u < A + b - j ∨ A + b + j ≤ u) := by
        rw [hu]; split_ifs <;> omega
      have := hout u hu'.1 hu'.2
      have hu'' : (if u < A + b - j then u else u - 2 * j) = x := by
        rw [hu]; split_ifs <;> omega
      set y := p.1.toFun u with hy
      have hyy : (if (if y < A + b - j then y else y - 2 * j) < A + b - j
          then (if y < A + b - j then y else y - 2 * j)
          else (if y < A + b - j then y else y - 2 * j) + 2 * j) = y := by
        split_ifs <;> omega
      rw [if_neg (show ¬A + (b + c - 2 * j) ≤ if y < A + b - j then y else y - 2 * j by
        split_ifs <;> omega), hyy, hy, p.1.apply_apply, hu'']
    · intro x y h
      simp only [f, N] at h
      have := p.1.noncrossing (if x < A + b - j then x else x + 2 * j)
        (if y < A + b - j then y else y + 2 * j)
      have := hout (if x < A + b - j then x else x + 2 * j)
      have := hout (if y < A + b - j then y else y + 2 * j)
      split_ifs at * <;> omega
    · intro x hx
      simp only [f, N]
      simp only at hx
      rw [if_neg (show ¬A + (b + c - 2 * j) ≤ x by omega)]
      constructor
      · intro hxA hpA
        rw [if_pos (show x < A + b - j by omega)] at hpA ⊢
        have hm := hout x (by omega) (.inl (by omega))
        by_cases hlt : p.1.toFun x < A + b - j
        · rw [if_pos hlt] at hpA ⊢
          have := (p.2 x (by omega)).1 (by omega) (by omega)
          simp only [extendLabel, if_pos hxA, if_pos hpA] at this
          exact this
        · rw [if_neg hlt] at hpA
          omega
      · intro hxA
        by_cases hxl : x < A + b - j
        · have := hmid x hxA hxl
          rw [if_pos hxl, if_pos (show p.1.toFun x < A + b - j by omega)]
          exact this
        · rw [if_neg hxl]
          have := hhigh (x + 2 * j - (A + b)) (by omega) (by omega)
          rw [show A + b + (x + 2 * j - (A + b)) = x + 2 * j by omega] at this
          rw [if_pos (show p.1.toFun (x + 2 * j) < A + b - j by omega)]
          exact this
    · simp only [merge_toFun, insertNest, f, N]
      by_cases hxo : A + b + c ≤ x
      · rw [p.1.apply_outside x (.inr hxo), if_neg (show ¬x < A + b - j by omega),
          if_neg (show ¬x < A + b - j + 2 * j by omega),
          if_pos (show A + (b + c - 2 * j) ≤ x - 2 * j by omega)]
        split_ifs <;> omega
      by_cases hxl : x < A + b - j
      · have := hout x (by omega) (.inl hxl)
        rw [if_pos hxl, if_neg (show ¬A + (b + c - 2 * j) ≤ x by omega), if_pos hxl]
        split_ifs <;> omega
      by_cases hxn : x < A + b - j + 2 * j
      · rw [if_neg hxl, if_pos hxn, hnest x (by omega) (by omega)]
        omega
      · have := hout x (by omega) (.inr (by omega))
        rw [if_neg hxl, if_neg hxn, if_neg (show ¬A + (b + c - 2 * j) ≤ x - 2 * j by omega),
          if_neg (show ¬x - 2 * j < A + b - j by omega),
          show x - 2 * j + 2 * j = x by omega]
        split_ifs <;> omega

/-- The matchings of no blocks and `c` more points. -/
theorem card_noReturn_zero (c : ℕ) (g : ℕ → ℕ) :
    Nat.card (NoReturn 0 c g) = if c = 0 then 1 else 0 := by
  split_ifs with hc
  · subst hc
    have : Subsingleton (NoReturn 0 0 g) :=
      ⟨fun p q => Subtype.ext (subsingleton_empty.elim p.1 q.1)⟩
    have : Nonempty (NoReturn 0 0 g) :=
      ⟨⟨⟨id, fun _ _ => rfl, fun x _ h => by omega, fun _ => rfl,
        fun x y => by simp only [id]; omega⟩, fun x h => by omega⟩⟩
    exact Nat.card_of_subsingleton (Classical.arbitrary _)
  · have : IsEmpty (NoReturn 0 c g) :=
      ⟨fun p => Nat.not_lt_zero _ ((p.2 0 (by omega)).2 le_rfl)⟩
    simp

/-- Relabelling the blocks alike gives as many matchings. -/
theorem card_noReturn_congr {g' : ℕ → ℕ} (A m : ℕ) (h : ∀ x < A, g x = g' x) :
    Nat.card (NoReturn A m g) = Nat.card (NoReturn A m g') :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun p => forall₂_congr fun x _ =>
    and_congr_left' ⟨fun H hx hp => by rw [← h x hx, ← h _ hp]; exact H hx hp,
      fun H hx hp => by rw [h x hx, h _ hp]; exact H hx hp⟩

/-- The recursion over the last block. -/
theorem card_noReturn_add (hd : ∀ x < A, g x ≠ d) :
    Nat.card (NoReturn (A + b) c (extendLabel g A d)) =
      ∑ j : Fin (min b c + 1), Nat.card (NoReturn A (b + c - 2 * j) g) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (bijective_merge hd)), Nat.card_sigma]

end IntervalPairing

end Canon.PlanarMatching

namespace Canon.TL

open PlanarMatching IntervalPairing

variable {d : ℕ}

/-- The block of a point, as a natural number. -/
def blockLabel (a : Fin d → ℕ) (x : ℕ) : ℕ :=
  if h : x < ∑ i, a i then (finSigmaFinEquiv.symm ⟨x, h⟩).1 else d

/-- The labels of the blocks are less than their number. -/
theorem blockLabel_lt (a : Fin d → ℕ) {x : ℕ} (hx : x < ∑ i, a i) : blockLabel a x < d := by
  rw [blockLabel, dif_pos hx]
  exact Fin.isLt _

/-- The point with given block and place has the label of the block. -/
theorem blockLabel_finSigmaFinEquiv (a : Fin d → ℕ) (z : Σ i, Fin (a i)) :
    blockLabel a (finSigmaFinEquiv z : ℕ) = z.1 := by
  rw [blockLabel, dif_pos (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

/-- The labels of the blocks but the last are those of the shorter row. -/
theorem blockLabel_succ (a : Fin (d + 1) → ℕ) {x : ℕ} (hx : x < ∑ i, a i) :
    blockLabel a x =
      extendLabel (blockLabel fun i => a i.castSucc) (∑ i : Fin d, a i.castSucc) d x := by
  obtain ⟨⟨i, t⟩, ht⟩ := finSigmaFinEquiv.surjective (⟨x, hx⟩ : Fin (∑ i, a i))
  obtain rfl : (finSigmaFinEquiv ⟨i, t⟩ : ℕ) = x := congrArg Fin.val ht
  rw [blockLabel_finSigmaFinEquiv, extendLabel]
  induction i using Fin.lastCases with
  | last =>
    rw [if_neg ?_, Fin.val_last]
    rw [finSigmaFinEquiv_apply]
    exact not_lt.2 (Nat.le_add_right _ _)
  | cast i =>
    have he : (finSigmaFinEquiv ⟨i.castSucc, t⟩ : ℕ) =
        (finSigmaFinEquiv (n := fun i => a i.castSucc) ⟨i, t⟩ : ℕ) := by
      rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
      rfl
    rw [he, if_pos (Fin.isLt _), blockLabel_finSigmaFinEquiv, Fin.val_castSucc]

/-- Matchings without returns of blocks and `c` further points are counted by the coefficient of
`S c` in the product of the Chebyshev polynomials of the blocks. -/
theorem card_noReturn_eq_multiplicity : ∀ (d : ℕ) (a : Fin d → ℕ) (c : ℕ),
    (Nat.card (NoReturn (∑ i, a i) c (blockLabel a)) : ℤ) =
      multiplicity c (∏ i, Chebyshev.S ℤ (a i : ℤ))
  | 0, a, c => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, card_noReturn_zero,
      show (1 : ℤ[X]) = Chebyshev.S ℤ ((0 : ℕ) : ℤ) by simp, multiplicity_chebyshevS]
    simp [eq_comm]
  | d + 1, a, c => by
    rw [Fin.prod_univ_castSucc, card_noReturn_congr (g := blockLabel a) _ _
      fun x hx => blockLabel_succ a hx, Fin.sum_univ_castSucc,
      card_noReturn_add fun x hx => (blockLabel_lt _ hx).ne, Nat.cast_sum]
    simp only [card_noReturn_eq_multiplicity d]
    rw [← multiplicity_zero_mul_chebyshevS _ c, mul_assoc, chebyshevS_mul_nat, mul_sum, map_sum,
      sum_range]
    simp only [multiplicity_zero_mul_chebyshevS]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have := j.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega

/-- A crossingless matching of blocks of the given sizes in a row has no return if none of its
arcs joins two points of one block. -/
def IsNoReturn (a : Fin d → ℕ) (D : PlanarMatching 0 (∑ i, a i)) : Prop :=
  ∀ x y, D.partner (inr x) = inr y → (finSigmaFinEquiv.symm x).1 ≠ (finSigmaFinEquiv.symm y).1

/-- The matchings without returns of blocks of the given sizes. -/
abbrev NoReturnMatching (a : Fin d → ℕ) : Type :=
  {D : PlanarMatching 0 (∑ i, a i) // IsNoReturn a D}

open Classical in
instance (a : Fin d → ℕ) : Fintype (NoReturnMatching a) :=
  inferInstance

/-- The other end of an arc at a point of a row. -/
def rowPartner {n : ℕ} (D : PlanarMatching 0 n) (x : ℕ) : ℕ :=
  if h : x < n then Sum.elim (fun i : Fin 0 => i.elim0) (fun y : Fin n => (y : ℕ))
    (D.partner (inr ⟨x, h⟩)) else x

/-- The number of matchings without returns is the multiplicity of the trivial summand. -/
theorem card_noReturnMatching (a : Fin d → ℕ) :
    (Fintype.card (NoReturnMatching a) : ℤ) = multiplicity 0 (∏ i, Chebyshev.S ℤ (a i : ℤ)) := by
  rw [← card_noReturn_eq_multiplicity, ← Nat.card_eq_fintype_card]
  congr 1
  set n := ∑ i, a i with hn
  have hinr : ∀ z : Fin 0 ⊕ Fin n, ∃ y, z = inr y := fun z => by
    rcases z with i | y
    exacts [i.elim0, ⟨y, rfl⟩]
  have hp : ∀ (D : PlanarMatching 0 n) (x : Fin n), ∃ y : Fin n,
      D.partner (inr x) = inr y ∧ rowPartner D x = y := fun D x => by
    obtain ⟨y, hy⟩ := hinr (D.partner (inr x))
    exact ⟨y, hy, by rw [rowPartner, dif_pos x.isLt, Fin.eta, hy]; rfl⟩
  have hlabel : ∀ x : Fin n, blockLabel a x = (finSigmaFinEquiv.symm x).1 := fun x => by
    rw [blockLabel, dif_pos x.isLt]
  refine Nat.card_eq_of_bijective (fun D => (⟨{
      toFun := rowPartner D.1
      apply_outside := fun x hx => dif_neg (by omega)
      apply_mem := fun x _ h => by
        obtain ⟨y, hy, hy'⟩ := hp D.1 ⟨x, by omega⟩
        refine ⟨Nat.zero_le _, by simp only at hy'; omega, fun hxy => D.1.partner_ne (inr ⟨x, _⟩)
          (hy.trans (congrArg inr (Fin.ext (hy'.symm.trans hxy))))⟩
      apply_apply := fun x => by
        by_cases h : x < n
        · obtain ⟨y, hy, hy'⟩ := hp D.1 ⟨x, h⟩
          obtain ⟨z, hz, hz'⟩ := hp D.1 y
          have : z = ⟨x, h⟩ := inr_injective (hz.symm.trans (by rw [← hy, partner_partner]))
          simp only at hy'
          rw [hy', hz', this]
        · rw [show rowPartner D.1 x = x from dif_neg h]
          exact dif_neg h
      noncrossing := fun x y h => by
        by_cases hy : y < n
        · by_cases hx : x < n
          · obtain ⟨u, hu, hu'⟩ := hp D.1 ⟨x, hx⟩
            obtain ⟨v, hv, hv'⟩ := hp D.1 ⟨y, hy⟩
            simp only at hu' hv'
            have := D.1.noncrossing (inr v) (inr u)
            rw [← hv, ← hu, partner_partner, partner_partner, hv, hu] at this
            simp only [boundaryPosition_inr] at this
            omega
          · rw [rowPartner, dif_neg hx] at h
            omega
        · rw [show rowPartner D.1 y = y from dif_neg hy] at h
          by_cases hx : x < n
          · obtain ⟨u, hu, hu'⟩ := hp D.1 ⟨x, hx⟩
            simp only at hu'
            omega
          · rw [rowPartner, dif_neg hx] at h
            omega }, fun x hx => ⟨fun hx hp' => ?_, fun h => absurd hx (by omega)⟩⟩ :
      NoReturn n 0 (blockLabel a))) ⟨?_, ?_⟩
  · obtain ⟨y, hy, hy'⟩ := hp D.1 ⟨x, hx⟩
    simp only at hy' hp' ⊢
    rw [hy', hlabel, show x = ((⟨x, hx⟩ : Fin n) : ℕ) from rfl, hlabel]
    exact fun h => D.2 _ _ hy (Fin.ext h).symm
  · intro D D' h
    refine Subtype.ext (PlanarMatching.ext (funext fun z => ?_))
    obtain ⟨x, rfl⟩ := hinr z
    obtain ⟨y, hy, hy'⟩ := hp D.1 x
    obtain ⟨y', hy₂, hy₂'⟩ := hp D'.1 x
    have := congrArg (fun r : NoReturn n 0 _ => r.1.toFun x) h
    simp only [hy', hy₂'] at this
    rw [hy, hy₂, Fin.ext this]
  · rintro ⟨q, hq⟩
    have hqn : ∀ x : Fin n, q.toFun x < n := fun x => by
      have := q.apply_mem x (Nat.zero_le _) (by omega)
      omega
    let r : Fin 0 ⊕ Fin n → Fin 0 ⊕ Fin n :=
      Sum.elim (fun i => i.elim0) fun x => inr ⟨q.toFun x, hqn x⟩
    refine ⟨⟨⟨r, ?_, ?_, ?_⟩, ?_⟩, Subtype.ext (ext' fun x => ?_)⟩
    · intro z
      obtain ⟨x, rfl⟩ := hinr z
      simp [r, q.apply_apply]
    · intro z hz
      obtain ⟨x, rfl⟩ := hinr z
      exact (q.apply_mem x (Nat.zero_le _) (by omega)).2.2 (Fin.val_eq_of_eq (inr_injective hz))
    · intro z w
      obtain ⟨x, rfl⟩ := hinr z
      obtain ⟨y, rfl⟩ := hinr w
      have := q.noncrossing (q.toFun y) (q.toFun x)
      rw [q.apply_apply, q.apply_apply] at this
      simp only [r, Sum.elim_inr, boundaryPosition_inr]
      have := hqn x
      have := hqn y
      omega
    · intro x y h hb
      have hxy : q.toFun x = y := Fin.val_eq_of_eq (inr_injective h)
      refine (hq x (by omega)).1 x.isLt (by omega) ?_
      rw [hxy, hlabel, hlabel, hb]
    · by_cases hx : x < n
      · change rowPartner _ x = q.toFun x
        rw [rowPartner, dif_pos hx]
        rfl
      · change rowPartner _ x = q.toFun x
        rw [rowPartner, dif_neg hx]
        exact (q.apply_outside x (.inr (by omega))).symm

/-- The states of a graph: colours of the edges up to `N` and, at every vertex, a matching without
returns of the strands at its ends, taken in the given order. -/
abbrev GraphState {V E : Type*} (endPoint : E × Bool → V) {deg : V → ℕ}
    (ports : ∀ v, Fin (deg v) ≃ {x : E × Bool // endPoint x = v}) (N : ℕ) : Type _ :=
  Σ c : E → Fin (N + 1), ∀ v, NoReturnMatching fun i => (c (ports v i).1.1 : ℕ)

/-- The states are counted by `stateCount`, whatever the order of the ends at the vertices. -/
theorem card_graphState {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (endPoint : E × Bool → V) {deg : V → ℕ}
    (ports : ∀ v, Fin (deg v) ≃ {x : E × Bool // endPoint x = v}) (N : ℕ) :
    (Fintype.card (GraphState endPoint ports N) : ℤ) = stateCount endPoint N := by
  rw [Fintype.card_sigma, stateCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.card_pi, Nat.cast_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [card_noReturnMatching, vertexProduct]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_subtype _ (fun x => by simp : ∀ x, x ∈ univ.filter _ ↔ endPoint x = v)]
  exact Fintype.prod_equiv (ports v) _ _ fun i => rfl

end Canon.TL
