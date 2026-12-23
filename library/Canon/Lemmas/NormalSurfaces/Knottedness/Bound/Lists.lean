/-
Permutations of the points that reverse their order on the darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Mathlib.Order.Preorder.Finite

/-!
# Permutations that reverse the order of points

A permutation of the points that carries them along an involution of the darts keeps their numbers
on the darts. If it reverses their order on every dart that moves, and fixes the others, it is the
reversal: an order of a finite set can be reversed in one way only.

## Main results

* `PatternedComplex.count_eq_of_fst`: the numbers are kept.
* `PatternedComplex.eq_reversePoint_of_antitone`: the permutation is the reversal.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- Carrying points along an involution of the darts keeps their numbers when it is done by a
permutation of the points. -/
theorem count_eq_of_fst {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d) (g : Perm (Point count))
    (hg : ∀ p, (g p).1 = f p.1) (d : Fin C.size) : count (f d) = count d := by
  have key : ∀ d, count d ≤ count (f d) := fun d => by
    refine (Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective
      (fun i => Fin.cast (congrArg count (hg ⟨d, i⟩)) (g ⟨d, i⟩).2) ?_).trans
      (Fintype.card_fin _).le)
    intro i j h
    have : g ⟨d, i⟩ = g ⟨d, j⟩ := by
      refine Point.ext_val ((hg ⟨d, i⟩).trans (hg ⟨d, j⟩).symm) ?_
      simpa using congrArg Fin.val h
    exact eq_of_heq (Sigma.ext_iff.1 (g.injective this)).2
  refine le_antisymm ?_ (key d)
  have := key (f d)
  rwa [hf] at this

/-- **A permutation that carries the points along an involution of the darts and reverses their
order is the reversal.** -/
theorem eq_reversePoint_of_antitone {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, count (f d) = count d) (g : Perm (Point count)) (hg : ∀ p, (g p).1 = f p.1)
    (hfix : ∀ p : Point count, f p.1 = p.1 → g p = p)
    (hanti : ∀ p q : Point count, f p.1 ≠ p.1 → p.1 = q.1 → p.2.1 < q.2.1 →
      (g q).2.1 < (g p).2.1)
    (p : Point count) : g p = reversePoint f hf hc p := by
  by_cases hp : f p.1 = p.1
  · rw [hfix p hp, reversePoint_apply_of_eq hp]
  obtain ⟨d, i⟩ := p
  have hlt : ∀ j : Fin (count d), count d - 1 - (g ⟨d, j⟩).2.1 < count d := fun j => by
    have := j.2
    omega
  have hmono : StrictMono fun j : Fin (count d) =>
      (⟨count d - 1 - (g ⟨d, j⟩).2.1, hlt j⟩ : Fin (count d)) := by
    intro a b hab
    have h1 := hanti ⟨d, a⟩ ⟨d, b⟩ hp rfl hab
    have h2 : (g ⟨d, a⟩).2.1 < count d := by
      have := (g ⟨d, a⟩).2.2
      rwa [← hc d, ← hg ⟨d, a⟩]
    show count d - 1 - _ < count d - 1 - _
    omega
  have hid := congrArg Fin.val (congrFun hmono.eq_id i)
  simp only [id] at hid
  refine Point.ext_val ((hg _).trans (fst_reversePoint f hf hc _).symm) ?_
  rw [val_reversePoint hf hc hp]
  have h2 : (g ⟨d, i⟩).2.1 < count d := by
    have := (g ⟨d, i⟩).2.2
    rwa [← hc d, ← hg ⟨d, i⟩]
  show (g ⟨d, i⟩).2.1 = count d - 1 - i.1
  omega

end NormalSurfaces.Knottedness.PatternedComplex
