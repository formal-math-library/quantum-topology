import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# The two ends of an alternately coloured chain

Two involutions pair the points of a finite set, one all of them and the other all but two. A
colour mod 2 that changes along both pairings differs at the two points.

## Main results

* `Canon.Flyping.add_eq_one_of_alternating`
-/

namespace Canon.Flyping

open Finset Function

/-- A set paired off by an involution that changes a colour has each colour on one half. -/
private theorem two_mul_card_eq {X : Type*} [DecidableEq X] {O : Finset X} {μ : X → X}
    {c : X → ZMod 2} (hμ : Involutive μ) (hmem : ∀ x ∈ O, μ x ∈ O)
    (hc : ∀ x ∈ O, c (μ x) = c x + 1) : 2 * (O.filter (c · = 1)).card = O.card := by
  have key : ∀ a : ZMod 2, a = 1 → ¬ a + 1 = 1 := by decide
  have key' : ∀ a : ZMod 2, ¬ a = 1 → a + 1 = 1 := by decide
  have h : (O.filter (c · = 1)).card = (O.filter fun x => ¬ c x = 1).card :=
    card_bij' (fun x _ => μ x) (fun x _ => μ x)
      (fun x hx => mem_filter.2 ⟨hmem x (mem_filter.1 hx).1,
        hc x (mem_filter.1 hx).1 ▸ key _ (mem_filter.1 hx).2⟩)
      (fun x hx => mem_filter.2 ⟨hmem x (mem_filter.1 hx).1,
        hc x (mem_filter.1 hx).1 ▸ key' _ (mem_filter.1 hx).2⟩)
      (fun x _ => hμ x) fun x _ => hμ x
  rw [← card_filter_add_card_filter_not (s := O) (c · = 1), ← h, two_mul]

/-- **Alternate ends.** The two points that the second involution leaves out differ in colour. -/
theorem add_eq_one_of_alternating {X : Type*} [DecidableEq X] {O : Finset X} {μ ρ : X → X}
    {e e' : X} {c : X → ZMod 2} (hμ : Involutive μ) (hρ : Involutive ρ)
    (hμO : ∀ x ∈ O, μ x ∈ O) (hρO : ∀ x ∈ O, ρ x ∈ O) (he : e ∈ O) (he' : e' ∈ O) (hne : e ≠ e')
    (hρe : ρ e = e) (hρe' : ρ e' = e') (hcμ : ∀ x ∈ O, c (μ x) = c x + 1)
    (hcρ : ∀ x ∈ O, x ≠ e → x ≠ e' → c (ρ x) = c x + 1) : c e + c e' = 1 := by
  have hne' : e' ∈ O.erase e := mem_erase.2 ⟨hne.symm, he'⟩
  have h₁ := two_mul_card_eq hμ hμO hcμ
  have h₂ := two_mul_card_eq (O := (O.erase e).erase e') (c := c) hρ (fun x hx => by
      simp only [mem_erase] at hx ⊢
      exact ⟨fun h => hx.1 (by rw [← hρ x, h, hρe']), fun h => hx.2.1 (by rw [← hρ x, h, hρe]),
        hρO x hx.2.2⟩)
    fun x hx => by
      simp only [mem_erase] at hx
      exact hcρ x hx.2.2 hx.2.1 hx.1
  have hcard : ((O.erase e).erase e').card + 2 = O.card := by
    rw [← card_erase_add_one he, ← card_erase_add_one hne']
  have hsum : (O.filter (c · = 1)).card = ((O.erase e).erase e' |>.filter (c · = 1)).card +
      (if c e = 1 then 1 else 0) + if c e' = 1 then 1 else 0 := by
    rw [card_filter, card_filter, ← add_sum_erase _ _ he, ← add_sum_erase _ _ hne']
    omega
  revert hsum
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (c e) with h | h <;>
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (c e') with h' | h' <;>
      simp [h, h'] <;> omega

end Canon.Flyping
