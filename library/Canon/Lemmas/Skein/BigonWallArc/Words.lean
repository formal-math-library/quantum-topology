/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonLeftWord

/-!
# The words of a tangle of the bigon with one more arc at a wall

Let a parametrised tangle of the thickened strip get one more arc `φ` both of whose ends lie on
one wall, the end `t = 1` below the end `t = 0`, with no end of the old arcs on this wall
between the two.  Then the word of the states on this wall gets the states of the two new ends
at one place, and the word on the other wall does not change.  If moreover the old ends on this
wall are in order, their points of the wall split at this place into those below and those
above the new ends.

## Main statements

* `Skein.exists_eq_insert_of_pairwise`: an increasing list with two more elements which are
  consecutive for the order is the list with the two elements inserted at one place.
* `Skein.Bigon.exists_words_snoc`: the two words and the points of the wall with one more arc,
  for either wall.
* `Skein.Bigon.exists_rightWord_snoc`, `Skein.Bigon.exists_leftWord_snoc`: the right wall and
  the left wall.
-/

open scoped Manifold
open Set

namespace Skein

/-! ### Lists -/

/-- **Two elements inserted into an increasing list.**  Let `f` increase strictly along the list
`l` and `f'` along the list `l'`, let the elements of `l'` be the images under `g` of those of
`l` and two more, `v` and `u` with `f' v < f' u`, let `g` carry `f` to `f'`, and let no value of
`f` on `l` lie between `f' v` and `f' u`.  Then `l'` is the image of `l` with `v`, `u` inserted
at one place, before which the values of `f` are below `f' v` and after which they are above
`f' u`. -/
theorem exists_eq_insert_of_pairwise {α β : Type*} {f : α → ℝ} {f' : β → ℝ} {g : α → β}
    {l : List α} {l' : List β} {v u : β} (hl : l.Pairwise fun x y => f x < f y)
    (hl' : l'.Pairwise fun x y => f' x < f' y) (hg : ∀ x ∈ l, f' (g x) = f x)
    (hmem : ∀ y, y ∈ l' ↔ y = v ∨ y = u ∨ ∃ x ∈ l, g x = y) (hvu : f' v < f' u)
    (hno : ∀ x ∈ l, f x < f' v ∨ f' u < f x) :
    ∃ k, l' = (l.take k).map g ++ v :: u :: (l.drop k).map g ∧
      (∀ x ∈ l.take k, f x < f' v) ∧ ∀ x ∈ l.drop k, f' u < f x := by
  obtain ⟨k, h₀, h₁⟩ : ∃ k, (∀ x ∈ l.take k, f x < f' v) ∧ ∀ x ∈ l.drop k, f' u < f x := by
    clear hmem hg hl'
    induction l with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons x l ih =>
      rw [List.pairwise_cons] at hl
      rcases hno x List.mem_cons_self with hx | hx
      · obtain ⟨k, h₀, h₁⟩ := ih hl.2 fun y hy => hno y (List.mem_cons_of_mem x hy)
        refine ⟨k + 1, fun y hy => ?_, by simpa using h₁⟩
        rw [List.take_succ_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx
        · exact h₀ y hy
      · refine ⟨0, by simp, fun y hy => ?_⟩
        rw [List.drop_zero, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hx
        · exact hx.trans (hl.1 y hy)
  refine ⟨k, ?_, h₀, h₁⟩
  have : Std.Irrefl fun x y : β => f' x < f' y := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun x y : β => f' x < f' y := ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  have ht : ∀ x ∈ l.take k, x ∈ l := fun x hx => List.mem_of_mem_take hx
  have hd : ∀ x ∈ l.drop k, x ∈ l := fun x hx => List.mem_of_mem_drop hx
  refine hl'.eq_of_mem_iff ?_ fun y => ?_
  · refine List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, List.pairwise_cons.2
      ⟨?_, List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 ?_⟩⟩, ?_⟩
    · refine (hl.sublist (List.take_sublist k l)).imp_of_mem fun {x y} hx hy h => ?_
      rwa [hg x (ht x hx), hg y (ht y hy)]
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hvu
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        rw [hg x (hd x hx)]
        exact hvu.trans (h₁ x hx)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [hg x (hd x hx)]
      exact h₁ x hx
    · refine (hl.sublist (List.drop_sublist k l)).imp_of_mem fun {x y} hx hy h => ?_
      rwa [hg x (hd x hx), hg y (hd y hy)]
    · intro x' hx' y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      rw [hg x (ht x hx)]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h₀ x hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (h₀ x hx).trans hvu
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        rw [hg z (hd z hz)]
        exact (h₀ x hx).trans (hvu.trans (h₁ z hz))
  · rw [hmem]
    simp only [List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hx' : x ∈ l.take k ++ l.drop k := by rwa [List.take_append_drop]
        rcases List.mem_append.1 hx' with hx' | hx'
        · exact Or.inl ⟨x, hx', rfl⟩
        · exact Or.inr (Or.inr (Or.inr ⟨x, hx', rfl⟩))
    · rintro (⟨x, hx, rfl⟩ | rfl | rfl | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, ht x hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨x, hd x hx, rfl⟩)

namespace Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### One more arc at a wall -/

/-- **One more arc with both ends on the wall `x = e`.**  Let `l`, `l'` be the lists of the ends
on the wall `x = e` of the arcs `a` and of the arcs `a` with one more arc `φ`, in increasing
order of height, and `l₀`, `l₀'` the lists of their ends on another wall `x = e'`.  Let both ends
of `φ` lie on the wall `x = e`, the end `t = 1` below the end `t = 0`, every end of `a` on this
wall below the lower or above the upper end of `φ`, and let the ends of `a` on this wall be in
order.  Then the word of the states along `l'` is the word along `l` with the states of the two
ends of `φ` at one place, the word along `l₀'` is the word along `l₀`, and the points of the
wall of the ends of `l`, which are in order, are split at this place into those below and
those above the ends of `φ`. -/
theorem exists_words_snoc {e e' : ℝ} (hee' : e ≠ e') {l l₀ : List (Fin m × Bool)}
    {l' l₀' : List (Fin (m + 1) × Bool)}
    (hl : ∀ x, x ∈ l ↔ ((a x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hl' : ∀ x, x ∈ l' ↔ (((Fin.snoc a φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      x.1 (endParam x.2, 0)).1.1 : ℝ) = e)
    (hl₀ : ∀ x, x ∈ l₀ ↔ ((a x.1 (endParam x.2, 0)).1.1 : ℝ) = e')
    (hl₀' : ∀ x, x ∈ l₀' ↔ (((Fin.snoc a φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      x.1 (endParam x.2, 0)).1.1 : ℝ) = e')
    (hp : l.Pairwise fun x y => endHeight a x < endHeight a y)
    (hp' : l'.Pairwise fun x y => endHeight (Fin.snoc a φ) x < endHeight (Fin.snoc a φ) y)
    (hp₀ : l₀.Pairwise fun x y => endHeight a x < endHeight a y)
    (hp₀' : l₀'.Pairwise fun x y => endHeight (Fin.snoc a φ) x < endHeight (Fin.snoc a φ) y)
    (hord : IsWallOrdered a e) (hφ0 : ((φ (0, 0)).1.1 : ℝ) = e)
    (hφ1 : ((φ (1, 0)).1.1 : ℝ) = e) (hh : (φ (1, 0)).2 < (φ (0, 0)).2)
    (hgap : ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = e →
      (a j (endParam b, 0)).2 < (φ (1, 0)).2 ∨ (φ (0, 0)).2 < (a j (endParam b, 0)).2)
    (σ : Fin m → Bool → ℤˣ) (τ : Bool → ℤˣ) :
    ∃ (p q : List ℤˣ) (E₀ E₁ : List (ℝ × ℝ)), (l.map fun x => σ x.1 x.2) = p ++ q ∧
      (l'.map fun x => (Fin.snoc σ τ : Fin (m + 1) → Bool → ℤˣ) x.1 x.2) =
        p ++ τ true :: τ false :: q ∧
      (l₀'.map fun x => (Fin.snoc σ τ : Fin (m + 1) → Bool → ℤˣ) x.1 x.2) =
        l₀.map (fun x => σ x.1 x.2) ∧
      l.map (endPt a) = E₀ ++ E₁ ∧ E₀.length = p.length ∧ E₁.length = q.length ∧
      IsOrdered (E₀ ++ E₁) ∧ (∀ x ∈ E₀, x.2 < (φ (1, 0)).2) ∧
      ∀ x ∈ E₁, (φ (0, 0)).2 < x.2 := by
  have hcast : ∀ x : Fin m × Bool, ((x.1.castSucc, x.2) ∈ l' ↔ x ∈ l) ∧
      ((x.1.castSucc, x.2) ∈ l₀' ↔ x ∈ l₀) ∧
      endHeight (Fin.snoc a φ) (x.1.castSucc, x.2) = endHeight a x := by
    intro x
    have h : (Fin.snoc a φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) x.1.castSucc
        (endParam x.2, 0) = a x.1 (endParam x.2, 0) := by rw [Fin.snoc_castSucc]
    refine ⟨?_, ?_, congrArg Prod.snd h⟩
    · rw [hl', hl]
      exact iff_of_eq (congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ) = e) h)
    · rw [hl₀', hl₀]
      exact iff_of_eq (congrArg (fun z : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (z.1.1 : ℝ) = e') h)
  have hlast : ∀ b : Bool, (Fin.snoc a φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (Fin.last m) (endParam b, 0) = φ (endParam b, 0) := fun b => by rw [Fin.snoc_last]
  have hmem_last : ∀ b : Bool, (Fin.last m, b) ∈ l' ∧ (Fin.last m, b) ∉ l₀' := by
    intro b
    have h1 : (((Fin.snoc a φ : Fin (m + 1) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (Fin.last m)
        (endParam b, 0)).1.1 : ℝ) = e := by
      rw [hlast]
      cases b
      exacts [hφ0, hφ1]
    exact ⟨(hl' (Fin.last m, b)).2 h1, fun h2 => hee' (h1.symm.trans ((hl₀' (Fin.last m, b)).1 h2))⟩
  have hv : endHeight (Fin.snoc a φ) (Fin.last m, true) = (φ (1, 0)).2 :=
    congrArg Prod.snd (hlast true)
  have hu : endHeight (Fin.snoc a φ) (Fin.last m, false) = (φ (0, 0)).2 :=
    congrArg Prod.snd (hlast false)
  have hex : ∀ (L : List (Fin m × Bool)) (i : Fin m) (b : Bool),
      (∃ x ∈ L, ((x.1.castSucc, x.2) : Fin (m + 1) × Bool) = (i.castSucc, b)) ↔ (i, b) ∈ L := by
    refine fun L i b => ⟨?_, fun h => ⟨(i, b), h, rfl⟩⟩
    rintro ⟨x, hx, hxe⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxe
    exact (Prod.ext (Fin.castSucc_injective _ h1) h2 : x = (i, b)) ▸ hx
  have hne : ∀ (L : List (Fin m × Bool)) (b : Bool),
      ¬ ∃ x ∈ L, ((x.1.castSucc, x.2) : Fin (m + 1) × Bool) = (Fin.last m, b) := by
    rintro L b ⟨x, -, hx⟩
    exact Fin.castSucc_ne_last x.1 (Prod.mk.inj hx).1
  -- the ends on the other wall
  have h₀' : l₀' = l₀.map fun x => (x.1.castSucc, x.2) := by
    have : Std.Irrefl fun x y : Fin (m + 1) × Bool =>
        endHeight (Fin.snoc a φ) x < endHeight (Fin.snoc a φ) y := ⟨fun _ => lt_irrefl _⟩
    have : Std.Antisymm fun x y : Fin (m + 1) × Bool =>
        endHeight (Fin.snoc a φ) x < endHeight (Fin.snoc a φ) y :=
      ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
    refine hp₀'.eq_of_mem_iff (List.pairwise_map.2 (hp₀.imp fun {x y} h => ?_)) ?_
    · exact (hcast x).2.2.trans_lt (h.trans_eq (hcast y).2.2.symm)
    · rintro ⟨j, b⟩
      rw [List.mem_map]
      induction j using Fin.lastCases with
      | last => exact iff_of_false (hmem_last b).2 (hne l₀ b)
      | cast i => exact (hcast (i, b)).2.1.trans (hex l₀ i b).symm
  -- the ends on this wall
  have hmem : ∀ y, y ∈ l' ↔ y = (Fin.last m, true) ∨ y = (Fin.last m, false) ∨
      ∃ x ∈ l, ((x.1.castSucc, x.2) : Fin (m + 1) × Bool) = y := by
    rintro ⟨j, b⟩
    induction j using Fin.lastCases with
    | last =>
      refine iff_of_true (hmem_last b).1 ?_
      cases b
      exacts [Or.inr (Or.inl rfl), Or.inl rfl]
    | cast i =>
      refine (hcast (i, b)).1.trans ((hex l i b).symm.trans ⟨fun h => Or.inr (Or.inr h), ?_⟩)
      rintro (h | h | h)
      · exact absurd (Prod.mk.inj h).1 (Fin.castSucc_ne_last i)
      · exact absurd (Prod.mk.inj h).1 (Fin.castSucc_ne_last i)
      · exact h
  obtain ⟨k, hk, hb, ha⟩ := exists_eq_insert_of_pairwise hp hp' (fun x _ => (hcast x).2.2) hmem
    (hv.trans_lt (hh.trans_eq hu.symm)) fun x hx => by
      rw [hv, hu]
      exact hgap x.1 x.2 ((hl x).1 hx)
  have hσ : ∀ x : Fin m × Bool,
      (Fin.snoc σ τ : Fin (m + 1) → Bool → ℤˣ) x.1.castSucc x.2 = σ x.1 x.2 := fun x => by
    rw [Fin.snoc_castSucc]
  have hτ : ∀ b : Bool, (Fin.snoc σ τ : Fin (m + 1) → Bool → ℤˣ) (Fin.last m) b = τ b :=
    fun b => by rw [Fin.snoc_last]
  refine ⟨(l.take k).map fun x => σ x.1 x.2, (l.drop k).map fun x => σ x.1 x.2,
    (l.take k).map (endPt a), (l.drop k).map (endPt a), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.map_append, List.take_append_drop]
  · rw [hk, List.map_append, List.map_cons, List.map_cons, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => hσ x)
      (congrArg₂ List.cons (hτ true)
        (congrArg₂ List.cons (hτ false) (List.map_congr_left fun x _ => hσ x)))
  · rw [h₀', List.map_map]
    exact List.map_congr_left fun x _ => hσ x
  · rw [← List.map_append, List.take_append_drop]
  · rw [List.length_map, List.length_map]
  · rw [List.length_map, List.length_map]
  · rw [← List.map_append, List.take_append_drop, IsOrdered, List.pairwise_map]
    exact hp.imp_of_mem fun {x y} hx hy h =>
      ⟨hord x.1 y.1 x.2 y.2 ((hl x).1 hx) ((hl y).1 hy) h, h⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hb y hy).trans_eq hv
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hu.symm.trans_lt (ha y hy)

/-- **One more arc at the right wall.**  One more arc `φ` with both ends on the right wall,
the end `t = 1` the lower one, such that every right end of the arcs `a` is below the lower or
above the upper end of `φ`: the right word gets the states of the two ends at one place, the
left word is the same, and the points of the wall of the right ends of `a`, which are in
order, are split at this place into those below and those above the ends of `φ`. -/
theorem exists_rightWord_snoc
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hc' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (Fin.snoc a φ))
    (hord : IsWallOrdered a 1)
    (hφ0 : ((φ (0, 0)).1.1 : ℝ) = 1) (hφ1 : ((φ (1, 0)).1.1 : ℝ) = 1)
    (hh : (φ (1, 0)).2 < (φ (0, 0)).2)
    (hgap : ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = 1 →
      (a j (endParam b, 0)).2 < (φ (1, 0)).2 ∨ (φ (0, 0)).2 < (a j (endParam b, 0)).2)
    (σ : Fin m → Bool → ℤˣ) (τ : Bool → ℤˣ) :
    ∃ (p q : List ℤˣ) (E₀ E₁ : List (ℝ × ℝ)), rightWord a σ = p ++ q ∧
      rightWord (Fin.snoc a φ) (Fin.snoc σ τ) = p ++ τ true :: τ false :: q ∧
      leftWord (Fin.snoc a φ) (Fin.snoc σ τ) = leftWord a σ ∧
      (rightEnds a).map (endPt a) = E₀ ++ E₁ ∧ E₀.length = p.length ∧ E₁.length = q.length ∧
      IsOrdered (E₀ ++ E₁) ∧ (∀ x ∈ E₀, x.2 < (φ (1, 0)).2) ∧
      ∀ x ∈ E₁, (φ (0, 0)).2 < x.2 :=
  exists_words_snoc one_ne_zero (fun _ => mem_rightEnds) (fun _ => mem_rightEnds)
    (fun _ => mem_leftEnds) (fun _ => mem_leftEnds) (pairwise_rightEnds hc)
    (pairwise_rightEnds hc') (pairwise_leftEnds hc) (pairwise_leftEnds hc') hord hφ0 hφ1 hh hgap
    σ τ

/-- **One more arc at the left wall.**  One more arc `φ` with both ends on the left wall, the
end `t = 1` the lower one, such that every left end of the arcs `a` is below the lower or above
the upper end of `φ`: the left word gets the states of the two ends at one place, the right
word is the same, and the points of the wall of the left ends of `a`, which are in order, are
split at this place into those below and those above the ends of `φ`. -/
theorem exists_leftWord_snoc
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hc' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (Fin.snoc a φ))
    (hord : IsWallOrdered a 0)
    (hφ0 : ((φ (0, 0)).1.1 : ℝ) = 0) (hφ1 : ((φ (1, 0)).1.1 : ℝ) = 0)
    (hh : (φ (1, 0)).2 < (φ (0, 0)).2)
    (hgap : ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = 0 →
      (a j (endParam b, 0)).2 < (φ (1, 0)).2 ∨ (φ (0, 0)).2 < (a j (endParam b, 0)).2)
    (σ : Fin m → Bool → ℤˣ) (τ : Bool → ℤˣ) :
    ∃ (p q : List ℤˣ) (E₀ E₁ : List (ℝ × ℝ)), leftWord a σ = p ++ q ∧
      leftWord (Fin.snoc a φ) (Fin.snoc σ τ) = p ++ τ true :: τ false :: q ∧
      rightWord (Fin.snoc a φ) (Fin.snoc σ τ) = rightWord a σ ∧
      (leftEnds a).map (endPt a) = E₀ ++ E₁ ∧ E₀.length = p.length ∧ E₁.length = q.length ∧
      IsOrdered (E₀ ++ E₁) ∧ (∀ x ∈ E₀, x.2 < (φ (1, 0)).2) ∧
      ∀ x ∈ E₁, (φ (0, 0)).2 < x.2 :=
  exists_words_snoc zero_ne_one (fun _ => mem_leftEnds) (fun _ => mem_leftEnds)
    (fun _ => mem_rightEnds) (fun _ => mem_rightEnds) (pairwise_leftEnds hc)
    (pairwise_leftEnds hc') (pairwise_rightEnds hc) (pairwise_rightEnds hc') hord hφ0 hφ1 hh hgap
    σ τ

end Bigon

end Skein
